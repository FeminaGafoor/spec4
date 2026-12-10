import Std

namespace DataHub

open Classical

/-
<?why>each corpora keeps its records and files apart from every other corpora
<?what>append only record log plus latest file store for one corpora with sync between machines
<?how>one process per corpora listens on loopback registers at lhregistry and fills from a peer before serving
kind microservice one per corpora per machine
boundary loopback http through lhregistry only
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

abbrev HeaderName := String

abbrev StatusCode := Nat

abbrev Length := Nat

abbrev ByteCount := Nat

abbrev Sequence := Nat

abbrev RecordBody := String

abbrev FileBytes := ByteArray

structure DataHubConfig where
  corporaId : CorporaId
  serviceName : {value : ServiceName // value = "datahub"}
  minPort : {value : Port // value = 1024}
  loopbackAddress : {value : IpAddress // value = "127.0.0.1"}
  maxLabelLength : {value : Length // value = 63}
  maxFileBytes : {value : ByteCount // value = 10485760}
  corporaHeader : {value : HeaderName // value = "X-Sapi4-Corpora"}
  syncPeer : Option PeerAddress

inductive RecordKind where
  | put
  | tombstone
deriving DecidableEq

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
deriving DecidableEq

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
deriving DecidableEq

/-<proposition>a label is lowercase letters digits and inner hyphens within the length limit-/
def ValidLabel (config : DataHubConfig) (label : Label) : Prop :=
  let lengthAllowed : Prop := 0 < label.length ∧ label.length ≤ config.maxLabelLength.val
  let charactersAllowed : Prop := ∀ character ∈ label.toList, character.isLower ∨ character.isDigit ∨ character = '-'
  let hyphensInside : Prop := label.front ≠ '-' ∧ label.back ≠ '-'
  lengthAllowed ∧ charactersAllowed ∧ hyphensInside

/-<proposition>a new record goes at the end with the next sequence and earlier records stay unchanged-/
def RecordsAppendOnly (logBefore logAfter : RecordLog) (newRecord : Record) : Prop :=
  let nextSequence : Sequence := logBefore.length + 1
  let sequenceNext : Prop := newRecord.sequence = nextSequence
  let appendedAtEnd : Prop := logAfter = logBefore ++ [newRecord]
  sequenceNext ∧ appendedAtEnd

/-<proposition>a read returns the last record for its key and a tombstone or missing key is not found-/
def LatestRecordWins (log : RecordLog) (key : RecordKey) (result : Except HubError Record) : Prop :=
  let recordsForKey : RecordLog := log.filter (fun record => record.key == key)
  match recordsForKey.getLast? with
  | none => result = .error .notFound
  | some latestRecord =>
    if latestRecord.kind = .tombstone then result = .error .notFound
    else result = .ok latestRecord

/-<proposition>a valid record write appends one put record otherwise nothing changes-/
def RecordWrite (config : DataHubConfig) (logBefore logAfter : RecordLog)
    (newRecord : Record) (accepted : Bool) : Prop :=
  let keyValid : Prop := ValidLabel config newRecord.key
  let isPut : Prop := newRecord.kind = .put
  let appended : Prop := RecordsAppendOnly logBefore logAfter newRecord ∧ accepted
  let unchanged : Prop := logAfter = logBefore ∧ ¬ accepted
  if keyValid ∧ isPut then appended else unchanged

/-<proposition>a file write stores the file and appends its record together or changes nothing-/
def FileWriteWithRecord (config : DataHubConfig) (storesBefore storesAfter : HubStores)
    (newRecord : Record) (fileName : FileName) (fileBytes : FileBytes) (accepted : Bool) : Prop :=
  let sizeAllowed : Prop := fileBytes.size ≤ config.maxFileBytes.val
  let namesValid : Prop := ValidLabel config newRecord.key ∧ ValidLabel config fileName
  let recordPointsToFile : Prop := newRecord.kind = .put ∧ newRecord.fileName = some fileName
  let recordAppended : Prop := RecordsAppendOnly storesBefore.records storesAfter.records newRecord
  let fileStored : Prop := storesAfter.files fileName = some fileBytes
  let otherFilesKept : Prop :=
    ∀ otherName, otherName ≠ fileName → storesAfter.files otherName = storesBefore.files otherName
  let bothWritten : Prop := recordPointsToFile ∧ recordAppended ∧ fileStored ∧ otherFilesKept ∧ accepted
  let unchanged : Prop := storesAfter = storesBefore ∧ ¬ accepted
  if sizeAllowed ∧ namesValid then bothWritten else unchanged

/-<proposition>deleting a live key appends a tombstone and erases its file otherwise nothing changes-/
def DeleteWritesTombstone (storesBefore storesAfter : HubStores) (key : RecordKey)
    (tombstone : Record) (accepted : Bool) : Prop :=
  let keyLive : Prop := ∃ record, LatestRecordWins storesBefore.records key (.ok record)
  let tombstoneShape : Prop := tombstone.key = key ∧ tombstone.kind = .tombstone
  let tombstoneAppended : Prop := RecordsAppendOnly storesBefore.records storesAfter.records tombstone
  let fileErased : Prop :=
    ∀ record fileName, LatestRecordWins storesBefore.records key (.ok record) →
      record.fileName = some fileName → storesAfter.files fileName = none
  let deleted : Prop := tombstoneShape ∧ tombstoneAppended ∧ fileErased ∧ accepted
  let unchanged : Prop := storesAfter = storesBefore ∧ ¬ accepted
  if keyLive then deleted else unchanged

/-<proposition>the hub moves from empty to syncing to ready and skips syncing only without a peer-/
def SyncStateMoves (config : DataHubConfig) (stateBefore stateAfter : HubState) : Prop :=
  let peerGiven : Prop := config.syncPeer.isSome
  let startsSync : Prop := stateBefore = .empty ∧ stateAfter = .syncing ∧ peerGiven
  let finishesSync : Prop := stateBefore = .syncing ∧ stateAfter = .ready
  let readyWithoutPeer : Prop := stateBefore = .empty ∧ stateAfter = .ready ∧ ¬ peerGiven
  let stays : Prop := stateAfter = stateBefore
  startsSync ∨ finishesSync ∨ readyWithoutPeer ∨ stays

/-<proposition>sync resumes after local records and ends with the same records and files as the peer-/
def SyncCatchesUp (config : DataHubConfig) (peerCorpora : CorporaId)
    (peerStores storesBeforeSync storesAfterSync : HubStores) : Prop :=
  /-<!security-check>sync pulls only from a peer of the same corpora so no other corpora data arrives-/
  let samePeerCorpora : Prop := peerCorpora = config.corporaId
  let resumedFromPrefix : Prop := ∃ missingRecords, peerStores.records = storesBeforeSync.records ++ missingRecords
  let sameRecords : Prop := storesAfterSync.records = peerStores.records
  let sameFiles : Prop := ∀ fileName, storesAfterSync.files fileName = peerStores.files fileName
  let nowReady : Prop := storesAfterSync.state = .ready
  samePeerCorpora ∧ resumedFromPrefix ∧ (nowReady → sameRecords ∧ sameFiles)

/-<proposition>reads writes and deletes answer not ready until the hub is ready-/
def ServesOnlyWhenReady (state : HubState) (result : Except HubError Unit) : Prop :=
  state ≠ .ready → result = .error .notReady

/-<proposition>the hub serves only on loopback at an allowed port-/
def LoopbackOnly (config : DataHubConfig) (boundAddress : IpAddress) (boundPort : Port)
    (started : Bool) : Prop :=
  /-<!security-check>listens only on loopback so other machines cannot reach the hub-/
  let listensLocally : Prop := boundAddress = config.loopbackAddress.val
  let portAllowed : Prop := config.minPort.val ≤ boundPort
  started → listensLocally ∧ portAllowed

/-<proposition>requests routed for another corpora are refused before any store changes-/
def OwnCorporaOnly (config : DataHubConfig) (requestCorpora : Option CorporaId)
    (storesBefore storesAfter : HubStores) (result : Except HubError Unit) : Prop :=
  /-<!security-check>a request for another corpora cannot read or change this corpora-/
  let ownCorpora : Prop := requestCorpora = some config.corporaId
  let refused : Prop := result = .error .wrongCorpora ∧ storesAfter = storesBefore
  ¬ ownCorpora → refused

/-<proposition>the hub registers its own corpora service and bound port only after it listens-/
def RegistersAfterListening (config : DataHubConfig) (registeredCorpora : CorporaId)
    (registeredService : ServiceName) (registeredPort boundPort : Port) (listening registered : Bool) : Prop :=
  let sameRoute : Prop := registeredCorpora = config.corporaId ∧ registeredService = config.serviceName.val
  let samePort : Prop := registeredPort = boundPort
  registered → listening ∧ sameRoute ∧ samePort

/-<proposition>each hub error answers with its http status code-/
def ErrorStatus (error : HubError) (status : StatusCode) : Prop :=
  match error with
  | .badKey => status = 400
  | .wrongCorpora => status = 403
  | .notFound => status = 404
  | .tooLarge => status = 413
  | .notReady => status = 503

/- IO -/

structure DataHubStoresIO where
  loadStores : IO HubStores
  appendRecord : Record → IO Unit
  writeFileWithRecord : FileName → FileBytes → Record → IO Unit
  eraseFileWithTombstone : FileName → Record → IO Unit

structure DataHubNetworkIO where
  bindLoopback : IpAddress → Port → IO Bool
  registerRoute : CorporaId → ServiceName → Port → IO Bool
  pullFromPeer : PeerAddress → Sequence → IO HubStores

end DataHub
