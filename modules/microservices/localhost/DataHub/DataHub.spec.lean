import Std
import «LhRegistry.spec»

namespace DataHub

open Classical

/-
<?why>keep each corpora data apart from every other corpora
<?what>append only records and latest files for one corpora synced between machines
<?how>one loopback process per corpora registers at lhregistry and fills from a peer before serving
kind microservice one per corpora per machine
boundary localhost HTTP through lhregistry
-/

/- Pure code -/

abbrev Port := UInt16

abbrev Label := String

abbrev CorporaId := Label

abbrev ServiceName := Label

abbrev RecordKey := Label

abbrev FileName := Label

abbrev IpAddress := String

abbrev PeerAddress := String

abbrev FolderPath := String

abbrev HeaderName := String

abbrev UrlPath := String

abbrev HttpMethod := String

abbrev StatusCode := Nat

abbrev Length := Nat

abbrev ByteCount := Nat

abbrev Sequence := Nat

abbrev Msec := Nat

abbrev RecordBody := String

abbrev FileBytes := ByteArray

structure DataHubConfig where
  corporaId : CorporaId
  serviceName : {value : ServiceName // value = "datahub"}
  dataFolder : FolderPath
  hubPort : Port
  registryPort : Port
  loopbackAddress : {value : IpAddress // value = "127.0.0.1"}
  maxLabelLength : {value : Length // value = 63}
  maxFileBytes : {value : ByteCount // value = 10485760}
  syncPeer : Option PeerAddress
  maxRetryDelayMs : {value : Msec // 0 < value}
  firstRetryDelayMs : {value : Msec // 0 < value ∧ value ≤ maxRetryDelayMs.val}

structure DataHubContractConfig where
  recordsPath : {value : UrlPath // value = "/records"}
  filesPath : {value : UrlPath // value = "/files"}
  statePath : {value : UrlPath // value = "/state"}
  corporaHeader : {value : HeaderName // value = "X-Sapi4-Corpora"}
  maxPageRecords : {value : Length // 0 < value}
  registry : LhRegistry.LhRegistryConfig
  registryContract : LhRegistry.LhRegistryContractConfig

inductive RecordKind where
  | put
  | tombstone

structure Record where
  sequence : Sequence
  key : RecordKey
  kind : RecordKind
  body : RecordBody
  fileName : Option FileName

abbrev RecordLog := List Record

abbrev FileStore := FileName → Option FileBytes

inductive HubState where
  | empty
  | syncing
  | ready

structure HubStores where
  records : RecordLog
  files : FileStore
  state : HubState

inductive HubError where
  | badKey
  | wrongCorpora
  | notFound
  | tooLarge
  | notReady

structure HubRequest where
  method : HttpMethod
  path : UrlPath
  requestCorpora : Option CorporaId
  afterQuery : Option Sequence
  body : Option FileBytes

structure HubResponse where
  status : StatusCode
  record : Option Record
  page : RecordLog
  file : Option FileBytes
  state : Option HubState

/-<proposition>a label is lowercase letters digits and inner hyphens within the length limit-/
def ValidLabel (config : DataHubConfig) (label : Label) : Prop :=
  let lengthAllowed : Prop := 0 < label.length ∧ label.length ≤ config.maxLabelLength.val
  let charactersAllowed : Prop := ∀ character ∈ label.toList, character.isLower ∨ character.isDigit ∨ character = '-'
  let hyphensInside : Prop := label.front ≠ '-' ∧ label.back ≠ '-'
  lengthAllowed ∧ charactersAllowed ∧ hyphensInside

/-<proposition>a new record is appended with the next sequence-/
def RecordsAppendOnly (logBefore logAfter : RecordLog) (newRecord : Record) : Prop :=
  let nextSequence : Sequence := logBefore.length + 1
  let sequenceNext : Prop := newRecord.sequence = nextSequence
  let appendedAtEnd : Prop := logAfter = logBefore ++ [newRecord]
  sequenceNext ∧ appendedAtEnd

/-<proposition>a read returns the last record for its key unless missing or a tombstone-/
def LatestRecordWins (log : RecordLog) (key : RecordKey) (result : Except HubError Record) : Prop :=
  let recordsForKey : RecordLog := log.filter (fun record => record.key == key)
  match recordsForKey.getLast? with
  | none => result = .error .notFound
  | some latestRecord =>
    if latestRecord.kind = .tombstone then result = .error .notFound
    else result = .ok latestRecord

/-<proposition>a valid record write appends one put record else nothing changes-/
def RecordWrite (config : DataHubConfig) (logBefore logAfter : RecordLog)
    (newRecord : Record) (accepted : Bool) : Prop :=
  let appended : Prop := newRecord.kind = .put ∧ RecordsAppendOnly logBefore logAfter newRecord ∧ accepted
  let unchanged : Prop := logAfter = logBefore ∧ ¬ accepted
  if ValidLabel config newRecord.key then appended else unchanged

/-<proposition>a file and its record share one key and are written together or not at all-/
def FileWriteWithRecord (config : DataHubConfig) (storesBefore storesAfter : HubStores)
    (newRecord : Record) (fileBytes : FileBytes) (accepted : Bool) : Prop :=
  let fileName : FileName := newRecord.key
  let sizeAllowed : Prop := fileBytes.size ≤ config.maxFileBytes.val
  let recordPointsToFile : Prop := newRecord.kind = .put ∧ newRecord.fileName = some fileName ∧ newRecord.body = ""
  let recordAppended : Prop := RecordsAppendOnly storesBefore.records storesAfter.records newRecord
  let fileStored : Prop := storesAfter.files fileName = some fileBytes
  let otherFilesKept : Prop :=
    ∀ otherName, otherName ≠ fileName → storesAfter.files otherName = storesBefore.files otherName
  let bothWritten : Prop := recordPointsToFile ∧ recordAppended ∧ fileStored ∧ otherFilesKept ∧ accepted
  let unchanged : Prop := storesAfter = storesBefore ∧ ¬ accepted
  if sizeAllowed ∧ ValidLabel config fileName then bothWritten else unchanged

/-<proposition>deleting a live key appends a tombstone and erases its file-/
def DeleteWritesTombstone (storesBefore storesAfter : HubStores) (latestRecord : Except HubError Record)
    (tombstone : Record) (accepted : Bool) : Prop :=
  let tombstoneAppended : Prop := RecordsAppendOnly storesBefore.records storesAfter.records tombstone
  let fileErased : Prop := ∀ fileName, tombstone.fileName = some fileName → storesAfter.files fileName = none
  let unchanged : Prop := storesAfter = storesBefore ∧ ¬ accepted
  match latestRecord with
  | .ok liveRecord =>
    let tombstoneShape : Prop :=
      tombstone.key = liveRecord.key ∧ tombstone.kind = .tombstone ∧ tombstone.fileName = liveRecord.fileName ∧
        tombstone.body = ""
    tombstoneShape ∧ tombstoneAppended ∧ fileErased ∧ accepted
  | .error _ => unchanged

/-<proposition>state goes empty syncing ready and skips syncing only without a peer-/
def SyncStateMoves (config : DataHubConfig) (stateBefore stateAfter : HubState) : Prop :=
  let peerGiven : Prop := config.syncPeer.isSome
  let startsSync : Prop := stateBefore = .empty ∧ stateAfter = .syncing ∧ peerGiven
  let finishesSync : Prop := stateBefore = .syncing ∧ stateAfter = .ready
  let readyWithoutPeer : Prop := stateBefore = .empty ∧ stateAfter = .ready ∧ ¬ peerGiven
  let stays : Prop := stateAfter = stateBefore
  startsSync ∨ finishesSync ∨ readyWithoutPeer ∨ stays

/-<proposition>sync resumes after local records and ends equal to the peer-/
def SyncCatchesUp (config : DataHubConfig) (peerCorpora : CorporaId)
    (peerStores storesBeforeSync storesAfterSync : HubStores) : Prop :=
  /-<!security-check>no other corpora data can arrive through sync-/
  let samePeerCorpora : Prop := peerCorpora = config.corporaId
  let resumedFromPrefix : Prop := ∃ missingRecords, peerStores.records = storesBeforeSync.records ++ missingRecords
  let sameRecords : Prop := storesAfterSync.records = peerStores.records
  let sameFiles : Prop := storesAfterSync.files = peerStores.files
  let nowReady : Prop := storesAfterSync.state = .ready
  samePeerCorpora ∧ resumedFromPrefix ∧ (nowReady → sameRecords ∧ sameFiles)

/-<proposition>calls answer not ready until the hub is ready-/
def ServesOnlyWhenReady (state : HubState) (result : Except HubError Unit) : Prop :=
  state ≠ .ready → result = .error .notReady

/-<proposition>the hub serves only on loopback at its hub port-/
def LoopbackOnly (config : DataHubConfig) (boundAddress : IpAddress) (boundPort : Port) (started : Bool) : Prop :=
  /-<!security-check>listens only on loopback so other machines cannot reach the hub-/
  let listensLocally : Prop := boundAddress = config.loopbackAddress.val
  started → listensLocally ∧ boundPort = config.hubPort

/-<proposition>requests for another corpora are refused unchanged-/
def OwnCorporaOnly (config : DataHubConfig) (requestCorpora : Option CorporaId)
    (storesBefore storesAfter : HubStores) (result : Except HubError Unit) : Prop :=
  /-<!security-check>another corpora cannot read or change this one-/
  let ownCorpora : Prop := requestCorpora = some config.corporaId
  let refused : Prop := result = .error .wrongCorpora ∧ storesAfter = storesBefore
  ¬ ownCorpora → refused

/-<proposition>the hub registers its own route and hub port only after it listens-/
def RegistersAfterListening (config : DataHubConfig) (registeredCorpora : CorporaId)
    (registeredService : ServiceName) (registeredPort : Port) (listening registered : Bool) : Prop :=
  let sameRoute : Prop := registeredCorpora = config.corporaId ∧ registeredService = config.serviceName.val
  registered → listening ∧ sameRoute ∧ registeredPort = config.hubPort

/-<proposition>a refused registration exits nonzero and a down peer keeps syncing with doubling capped retries until ready-/
def StartFailures (config : DataHubConfig) (registered exitedNonzero peerReached retryPending : Bool)
    (state : HubState) (retryDelaysMs : List Msec) : Prop :=
  let maxDelayMs : Msec := config.maxRetryDelayMs.val
  let registrationStops : Prop := registered = false → exitedNonzero = true
  let peerKeepsSyncing : Prop := peerReached = false → state = .syncing ∧ exitedNonzero = false ∧ retryPending = true
  let firstDelayFixed : Prop := ∀ firstDelayMs, retryDelaysMs.head? = some firstDelayMs → firstDelayMs = config.firstRetryDelayMs.val
  let delaysDouble : Prop := ∀ pair ∈ retryDelaysMs.zip retryDelaysMs.tail, pair.2 = min (2 * pair.1) maxDelayMs
  let retriesStopWhenReady : Prop := state = .ready → retryPending = false
  registrationStops ∧ peerKeepsSyncing ∧ firstDelayFixed ∧ delaysDouble ∧ retriesStopWhenReady

/-<proposition>each hub error has one http status-/
def ErrorStatus (error : HubError) (status : StatusCode) : Prop :=
  match error with
  | .badKey => status = 400
  | .wrongCorpora => status = 403
  | .notFound => status = 404
  | .tooLarge => status = 413
  | .notReady => status = 503

/- IO -/

structure DataHubIO where
  latestRecord : RecordKey → IO (Option Record)
  recordsAfter : Sequence → Length → IO RecordLog
  recordCount : IO Sequence
  readFile : FileName → IO (Option FileBytes)
  appendRecord : (Sequence → Record) → IO Record
  writeFileWithRecord : FileBytes → (Sequence → Record) → IO Record
  eraseFileWithTombstone : (Sequence → Record) → IO Record
  appendSynced : RecordLog → IO Unit
  putSyncedFile : FileName → FileBytes → IO Unit
  bindLoopback : IpAddress → Port → IO Bool
  registerRoute : CorporaId → ServiceName → Port → IO Bool
  pullPage : PeerAddress → CorporaId → Sequence → IO (Option RecordLog)
  pullFile : PeerAddress → CorporaId → FileName → IO (Option FileBytes)

end DataHub
