import Std
import «LhRegistry.spec»

namespace DataHub

open Classical

/-
<?why>keep each corpora data apart from every other corpora
<?what>append only records and latest files for one corpora on one machine
<?how>one loopback process per corpora keeps text records in append4 and file bytes as plain files
kind microservice one per corpora per machine
boundary localhost HTTP through lhregistry and local programs are trusted
-/

/- Pure code -/

abbrev Port := UInt16

abbrev Label := String

abbrev CorporaId := Label

abbrev ServiceName := Label

abbrev RecordKey := Label

abbrev FileHash := String

abbrev IpAddress := String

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

abbrev HashFunction := FileBytes → FileHash

structure DataHubConfig where
  corporaId : CorporaId
  serviceName : {value : ServiceName // value = "datahub"}
  dataFolder : FolderPath
  hubPort : Port
  registryPort : Port
  loopbackAddress : {value : IpAddress // value = "127.0.0.1"}
  maxKeyLength : {value : Length // value = 63}
  maxRecordBodyBytes : {value : ByteCount // value = 1048576}
  maxFileBytes : {value : ByteCount // value = 10485760}
  registry : LhRegistry.LhRegistryConfig

inductive RecordKind where
  | put
  | tombstone

structure Record where
  sequence : Sequence
  key : RecordKey
  kind : RecordKind
  body : RecordBody
  fileHash : Option FileHash

abbrev RecordLog := List Record

abbrev FileStore := RecordKey → Option FileBytes

structure HubStores where
  records : RecordLog
  files : FileStore

inductive HubState where
  | empty
  | syncing
  | ready
  | diverged

inductive HubError where
  | badKey
  | wrongCorpora
  | notFound
  | readOnly
  | gone
  | tooLarge

/-<proposition>a record key is lowercase letters digits and inner hyphens within the key length limit-/
def ValidKey (config : DataHubConfig) (key : RecordKey) : Prop :=
  let lengthAllowed : Prop := 0 < key.length ∧ key.length ≤ config.maxKeyLength.val
  let charactersAllowed : Prop := ∀ character ∈ key.toList, character.isLower ∨ character.isDigit ∨ character = '-'
  let hyphensInside : Prop := key.front ≠ '-' ∧ key.back ≠ '-'
  lengthAllowed ∧ charactersAllowed ∧ hyphensInside

/-<proposition>a new record is appended with the next sequence-/
def RecordsAppendOnly (logBefore logAfter : RecordLog) (newRecord : Record) : Prop :=
  let nextSequence : Sequence := logBefore.length + 1
  let sequenceNext : Prop := newRecord.sequence = nextSequence
  let appendedAtEnd : Prop := logAfter = logBefore ++ [newRecord]
  sequenceNext ∧ appendedAtEnd

/-<proposition>the file store holds exactly the files of live records with matching hashes and nothing else-/
def FilesMatchRecords (hashOf : HashFunction) (log : RecordLog) (files : FileStore) : Prop :=
  let latestFor (key : RecordKey) : Option Record := (log.filter (fun record => record.key == key)).getLast?
  let liveHash (key : RecordKey) : Option FileHash :=
    match latestFor key with
    | none => none
    | some latest =>
      match latest.kind with
      | .tombstone => none
      | .put => latest.fileHash
  let fileKept (key : RecordKey) (hash : FileHash) : Prop :=
    ∃ bytes, files key = some bytes ∧ hashOf bytes = hash
  ∀ key, match liveHash key with
    | some hash => fileKept key hash
    | none => files key = none

/-<proposition>a record read returns the latest record of a key and tells never written from deleted-/
def RecordRead (config : DataHubConfig) (log : RecordLog) (key : RecordKey) (result : Except HubError Record) : Prop :=
  let latestForKey : Option Record := (log.filter (fun record => record.key == key)).getLast?
  if ¬ ValidKey config key then result = .error .badKey
  else match latestForKey with
    | none => result = .error .notFound
    | some latest =>
      match latest.kind with
      | .tombstone => result = .error .gone
      | .put => result = .ok latest

/-<proposition>a file read returns the bytes of a live file record and tells never written from deleted-/
def FileRead (config : DataHubConfig) (stores : HubStores) (key : RecordKey) (result : Except HubError FileBytes) : Prop :=
  let latestForKey : Option Record := (stores.records.filter (fun record => record.key == key)).getLast?
  let fileServed : Prop := ∀ bytes, stores.files key = some bytes → result = .ok bytes
  if ¬ ValidKey config key then result = .error .badKey
  else match latestForKey with
    | none => result = .error .notFound
    | some latest =>
      match latest.kind, latest.fileHash with
      | .tombstone, _ => result = .error .gone
      | .put, none => result = .error .notFound
      | .put, some _ => fileServed

/-<proposition>a valid text write appends one put record and erases the earlier file of its key-/
def RecordWrite (config : DataHubConfig) (hashOf : HashFunction) (storesBefore storesAfter : HubStores)
    (newRecord : Record) (result : Except HubError Unit) : Prop :=
  let keyValid : Prop := ValidKey config newRecord.key
  let bodySmall : Prop := newRecord.body.utf8ByteSize ≤ config.maxRecordBodyBytes.val
  let textOnly : Prop := newRecord.kind = .put ∧ newRecord.fileHash = none
  let appended : Prop := RecordsAppendOnly storesBefore.records storesAfter.records newRecord
  let fileOfKeyErased : Prop := storesAfter.files newRecord.key = none
  let filesFollow : Prop := FilesMatchRecords hashOf storesAfter.records storesAfter.files
  let written : Prop := textOnly ∧ appended ∧ fileOfKeyErased ∧ filesFollow ∧ result = .ok ()
  let refused (error : HubError) : Prop := storesAfter = storesBefore ∧ result = .error error
  if ¬ keyValid then refused .badKey
  else if ¬ bodySmall then refused .tooLarge
  else written

/-<proposition>a file and its record share one key and are written together or not at all-/
def FileWriteWithRecord (config : DataHubConfig) (hashOf : HashFunction) (storesBefore storesAfter : HubStores)
    (newRecord : Record) (fileBytes : FileBytes) (result : Except HubError Unit) : Prop :=
  let key : RecordKey := newRecord.key
  let keyValid : Prop := ValidKey config key
  let sizeAllowed : Prop := fileBytes.size ≤ config.maxFileBytes.val
  let recordPointsToFile : Prop := newRecord.kind = .put ∧ newRecord.fileHash = some (hashOf fileBytes) ∧ newRecord.body = ""
  let appended : Prop := RecordsAppendOnly storesBefore.records storesAfter.records newRecord
  let fileStored : Prop := storesAfter.files key = some fileBytes
  let filesFollow : Prop := FilesMatchRecords hashOf storesAfter.records storesAfter.files
  let written : Prop := recordPointsToFile ∧ appended ∧ fileStored ∧ filesFollow ∧ result = .ok ()
  let refused (error : HubError) : Prop := storesAfter = storesBefore ∧ result = .error error
  if ¬ keyValid then refused .badKey
  else if ¬ sizeAllowed then refused .tooLarge
  else written

/-<proposition>deleting a live key appends a tombstone and really erases only its file-/
def DeleteWritesTombstone (config : DataHubConfig) (hashOf : HashFunction) (storesBefore storesAfter : HubStores)
    (key : RecordKey) (tombstone : Record) (result : Except HubError Unit) : Prop :=
  let tombstoneShape : Prop :=
    tombstone.key = key ∧ tombstone.kind = .tombstone ∧ tombstone.fileHash = none ∧ tombstone.body = ""
  let appended : Prop := RecordsAppendOnly storesBefore.records storesAfter.records tombstone
  let fileErased : Prop := storesAfter.files key = none
  let otherFilesKept : Prop := ∀ otherKey, otherKey ≠ key → storesAfter.files otherKey = storesBefore.files otherKey
  let filesFollow : Prop := FilesMatchRecords hashOf storesAfter.records storesAfter.files
  let deleted : Prop := tombstoneShape ∧ appended ∧ fileErased ∧ otherFilesKept ∧ filesFollow ∧ result = .ok ()
  let latestForKey : Option Record := (storesBefore.records.filter (fun record => record.key == key)).getLast?
  let refused (error : HubError) : Prop := storesAfter = storesBefore ∧ result = .error error
  if ¬ ValidKey config key then refused .badKey
  else match latestForKey with
    | none => refused .notFound
    | some latest =>
      match latest.kind with
      | .tombstone => refused .gone
      | .put => deleted

/-<proposition>the hub serves only on loopback at its hub port-/
def LoopbackOnly (config : DataHubConfig) (boundAddress : IpAddress) (boundPort : Port) (started : Bool) : Prop :=
  /-<!security-check>listens only on loopback so other machines cannot reach the hub-/
  let listensLocally : Prop := boundAddress = config.loopbackAddress.val
  started → listensLocally ∧ boundPort = config.hubPort

/-<proposition>a request without exactly one corpora header of this corpora is refused unchanged-/
def OwnCorporaOnly (config : DataHubConfig) (headerValues : List CorporaId)
    (storesBefore storesAfter : HubStores) (result : Except HubError Unit) : Prop :=
  /-<!security-check>the header stops mistakes between corpora not attacks since local programs are trusted-/
  let exactlyOwn : Prop := headerValues = [config.corporaId]
  let refused : Prop := result = .error .wrongCorpora ∧ storesAfter = storesBefore
  ¬ exactlyOwn → refused

/-<proposition>each hub error has one http status-/
def ErrorStatus (error : HubError) (status : StatusCode) : Prop :=
  match error with
  | .badKey => status = 400
  | .wrongCorpora => status = 403
  | .notFound => status = 404
  | .readOnly => status = 409
  | .gone => status = 410
  | .tooLarge => status = 413

/- IO -/

structure DataHubIO where
  latestRecord : RecordKey → IO (Option Record)
  recordsAfter : Sequence → Length → IO RecordLog
  recordCount : IO Sequence
  readFile : RecordKey → IO (Option FileBytes)
  appendRecord : (Sequence → Record) → IO Record
  writeFileWithRecord : FileBytes → (Sequence → Record) → IO Record
  eraseFileWithTombstone : (Sequence → Record) → IO Record
  bindLoopback : IpAddress → Port → IO Bool

end DataHub
