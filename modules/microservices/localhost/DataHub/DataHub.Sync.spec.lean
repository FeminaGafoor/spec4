import «DataHub.spec»

namespace DataHub

open Classical

/-
<?why>let another machine of the same corpora read the same data without losing a record
<?what>one lead hub writes and follower hubs copy its records and files and keep following it
<?how>a hub started with a peer is a read only follower that long polls the lead through that peer
kind microservice one per corpora per machine
boundary localhost HTTP through lhregistry and the peer is a local router address that reaches the other machine
-/

/- Pure code -/

abbrev PeerAddress := String

structure SyncConfig where
  peer : Option PeerAddress
  firstRetryDelayMs : {value : Msec // value = 1000}
  maxRetryDelayMs : {value : Msec // value = 60000}
  maxFollowWaitMs : {value : Msec // value = 10000}

structure DataHubContractConfig where
  recordsPath : {value : UrlPath // value = "/records"}
  filesPath : {value : UrlPath // value = "/files"}
  statePath : {value : UrlPath // value = "/state"}
  corporaHeader : {value : HeaderName // value = "X-Sapi4-Corpora"}
  maxPageRecords : {value : Length // 0 < value}
  registryContract : LhRegistry.LhRegistryContractConfig

inductive SequenceQuery where
  | absent
  | number (sequence : Sequence)
  | invalid

structure HubRequest where
  method : HttpMethod
  path : UrlPath
  corporaHeaderValues : List CorporaId
  afterQuery : SequenceQuery
  waitMs : Option Msec
  contentLength : Option ByteCount
  body : Option FileBytes

structure HubResponse where
  status : StatusCode
  record : Option Record
  checkRecord : Option Record
  page : RecordLog
  file : Option FileBytes
  state : Option HubState

inductive HubRole where
  | lead
  | follower

/-<proposition>a corpora id follows the lhregistry label rule so its route can register-/
def ValidCorporaId (config : DataHubConfig) (corporaId : CorporaId) : Prop :=
  LhRegistry.ValidLabel config.registry corporaId

/-<proposition>a hub without a peer leads and a hub with a peer follows-/
def RoleFromPeer (sync : SyncConfig) (role : HubRole) : Prop :=
  let peerGiven : Prop := sync.peer.isSome
  if peerGiven then role = .follower else role = .lead

/-<proposition>a lead is ready at once and a follower syncs then is ready or diverged-/
def SyncStateMoves (role : HubRole) (stateBefore stateAfter : HubState) : Prop :=
  let leadStarts : Prop := role = .lead ∧ stateBefore = .empty ∧ stateAfter = .ready
  let followerStarts : Prop := role = .follower ∧ stateBefore = .empty ∧ stateAfter = .syncing
  let followerCaughtUp : Prop := role = .follower ∧ stateBefore = .syncing ∧ stateAfter = .ready
  let followerSplit : Prop := role = .follower ∧ stateBefore ≠ .empty ∧ stateAfter = .diverged
  let stays : Prop := stateAfter = stateBefore
  leadStarts ∨ followerStarts ∨ followerCaughtUp ∨ followerSplit ∨ stays

/-<proposition>a write never changes the hub state-/
def WritesKeepState (written : Bool) (stateBefore stateAfter : HubState) : Prop :=
  written → stateAfter = stateBefore

/-<proposition>a follower refuses every write and changes nothing-/
def FollowerReadOnly (role : HubRole) (writing : Bool) (storesBefore storesAfter : HubStores)
    (result : Except HubError Unit) : Prop :=
  let refused : Prop := result = .error .readOnly ∧ storesAfter = storesBefore
  role = .follower ∧ writing → refused

/-<proposition>reads are answered from local data in every state and never refused for sync-/
def ReadsNeverWaitForSync (reading : Bool) (result : Except HubError Unit) : Prop :=
  let readError (error : HubError) : Prop :=
    error = .badKey ∨ error = .wrongCorpora ∨ error = .notFound ∨ error = .gone
  reading → ∀ error, result = .error error → readError error

/-<proposition>the lead answers a follow call once a record after it exists when the follower is ahead or when the capped wait ends-/
def FollowAnswer (sync : SyncConfig) (pageLimit : Length) (leadLog : RecordLog) (after : Sequence)
    (askedWaitMs waitedMs : Msec) (answered : Bool) (checkRecord : Option Record) (page : RecordLog) : Prop :=
  let hasNewRecord : Prop := after < leadLog.length
  let followerAhead : Prop := leadLog.length < after
  let waitLimitMs : Msec := min askedWaitMs sync.maxFollowWaitMs.val
  let waitOver : Prop := waitLimitMs ≤ waitedMs
  let checkSent : Prop := checkRecord = if after = 0 then none else leadLog[after - 1]?
  let pageSent : Prop := page = (leadLog.drop after).take pageLimit
  (answered ↔ hasNewRecord ∨ followerAhead ∨ waitOver) ∧ (answered → checkSent ∧ pageSent)

/-<proposition>a follower glues a page only when the logs match and otherwise flags diverged and glues nothing-/
def FollowStep (config : DataHubConfig) (hashOf : HashFunction) (pageLimit : Length) (peerCorpora : CorporaId)
    (checkRecord : Option Record) (newRecords : RecordLog) (storesBefore storesAfter : HubStores)
    (stateBefore stateAfter : HubState) : Prop :=
  let localLog : RecordLog := storesBefore.records
  /-<!security-check>no other corpora data can arrive through sync-/
  let samePeerCorpora : Prop := peerCorpora = config.corporaId
  let prefixMatches : Prop := checkRecord = localLog.getLast?
  let newSequences : List Sequence := newRecords.map (fun record => record.sequence)
  let sequencesInRow : Prop := newSequences = List.range' (localLog.length + 1) newRecords.length
  let keysValid : Prop := ∀ record ∈ newRecords, ValidKey config record.key
  let pageFits : Prop := samePeerCorpora ∧ prefixMatches ∧ sequencesInRow ∧ keysValid
  let nextState : HubState := if newRecords.length < pageLimit then .ready else stateBefore
  let recordsGlued : Prop := storesAfter.records = localLog ++ newRecords
  let filesFollow : Prop := FilesMatchRecords hashOf storesAfter.records storesAfter.files
  let followed : Prop := recordsGlued ∧ filesFollow ∧ stateAfter = nextState
  let flagged : Prop := storesAfter = storesBefore ∧ stateAfter = .diverged
  if stateBefore = .diverged ∨ ¬ pageFits then flagged else followed

/-<proposition>a follower keeps following after ready until it diverges-/
def KeepsFollowing (role : HubRole) (state : HubState) (followPending : Bool) : Prop :=
  role = .follower ∧ state ≠ .diverged → followPending

/-<proposition>the hub registers its own route and hub port only after it listens-/
def RegistersAfterListening (config : DataHubConfig) (registeredCorpora : CorporaId)
    (registeredService : ServiceName) (registeredPort : Port) (listening registered : Bool) : Prop :=
  let sameRoute : Prop := registeredCorpora = config.corporaId ∧ registeredService = config.serviceName.val
  registered → listening ∧ sameRoute ∧ registeredPort = config.hubPort

/-<proposition>a bad corpora id or refused registration exits nonzero and a down peer is retried with doubling capped delays-/
def StartFailures (config : DataHubConfig) (sync : SyncConfig) (registered exitedNonzero peerReached retryPending : Bool)
    (retryDelaysMs : List Msec) : Prop :=
  let maxDelayMs : Msec := sync.maxRetryDelayMs.val
  let corporaStops : Prop := ¬ ValidCorporaId config config.corporaId → exitedNonzero = true
  let registrationStops : Prop := registered = false → exitedNonzero = true
  let peerDownKeepsServing : Prop := peerReached = false → exitedNonzero = false ∧ retryPending = true
  let peerBackStopsRetry : Prop := peerReached = true → retryPending = false
  let firstDelayFixed : Prop :=
    ∀ firstDelayMs, retryDelaysMs.head? = some firstDelayMs → firstDelayMs = sync.firstRetryDelayMs.val
  let delaysDouble : Prop := ∀ pair ∈ retryDelaysMs.zip retryDelaysMs.tail, pair.2 = min (2 * pair.1) maxDelayMs
  corporaStops ∧ registrationStops ∧ peerDownKeepsServing ∧ peerBackStopsRetry ∧ firstDelayFixed ∧ delaysDouble

/- IO -/

structure DataHubSyncIO where
  awaitRecordAfter : Sequence → Msec → IO Unit
  appendSynced : RecordLog → IO Unit
  putSyncedFile : RecordKey → FileBytes → IO Unit
  registerRoute : CorporaId → ServiceName → Port → IO Bool
  pullPage : PeerAddress → CorporaId → Sequence → Msec → IO (Option (Option Record × RecordLog))
  pullFile : PeerAddress → CorporaId → RecordKey → IO (Option FileBytes)

end DataHub
