import «DataHub.Sync.spec»

namespace DataHub

open Classical

/-
<?why>the corpora service relies on one fixed record and file api for each corpora
<?what>localhost http contract for writing reading and deleting records and files of one corpora hub
<?how>calls reach c7.datahub.sapi4.localhost through lhregistry which adds the corpora header
kind microservice one per corpora per machine
boundary localhost HTTP · key in path · corpora in header X-Sapi4-Corpora · raw bytes in body with Content-Length
a json record is {"sequence","key","kind":"put"|"tombstone","body","fileHash"} · fileHash is the lowercase hex sha256 of the file bytes or null · errors have an empty body
a deleted record keeps its text in the records history and only its file bytes are erased
-/

/- Pure code -/

/-<contract>DELETE /records/notes -> call at key notes with method DELETE-/
def CallAtKey (basePath : UrlPath) (method : HttpMethod) (key : RecordKey) (request : HubRequest) : Prop :=
  request.method = method ∧ request.path = basePath ++ "/" ++ key

/-<contract>GET /records/notes with X-Sapi4-Corpora c7 at hub c7 -> admitted-/
def Admitted (config : DataHubConfig) (request : HubRequest) : Prop :=
  request.corporaHeaderValues = [config.corporaId]

/-<contract>GET /records/notes with X-Sapi4-Corpora c8 at hub c7 -> 403 store unchanged-/
/-<contract>GET /records/notes with two X-Sapi4-Corpora c7 headers -> 403-/
/-<contract>GET /records/notes with X-Sapi4-Corpora C7 or no corpora header -> 403-/
def CallGuard (config : DataHubConfig) (storesBefore storesAfter : HubStores) (request : HubRequest)
    (result : Except HubError Unit) (response : HubResponse) : Prop :=
  let corporaChecked : Prop := OwnCorporaOnly config request.corporaHeaderValues storesBefore storesAfter result
  let statusMatches : Prop := ∀ error, result = .error error → ErrorStatus error response.status
  corporaChecked ∧ statusMatches

/-<contract>PUT /records/notes body "hi" with 3 records -> 200 {"sequence":4,"key":"notes","kind":"put","body":"hi","fileHash":null}-/
/-<contract>PUT /records/report body "x" when file report exists -> 200 and file report erased-/
/-<contract>PUT /records/Notes body "hi" -> 400 store unchanged-/
/-<contract>PUT /records/notes body bytes ff fe -> 400 store unchanged-/
/-<contract>PUT /records/notes body 1048577 bytes valid or not as utf-8 -> 413 store unchanged before decoding-/
def PutRecordCall (config : DataHubConfig) (hashOf : HashFunction) (contractConfig : DataHubContractConfig)
    (role : HubRole) (key : RecordKey) (newRecord : Record) (storesBefore storesAfter : HubStores)
    (request : HubRequest) (result : Except HubError Unit) (response : HubResponse) : Prop :=
  let isCall : Prop := CallAtKey contractConfig.recordsPath.val "PUT" key request
  let bodyText : Option RecordBody := String.fromUTF8? (request.body.getD ByteArray.empty)
  let decoded : Prop := ∃ text, bodyText = some text
  let bodySize : ByteCount := (request.body.getD ByteArray.empty).size
  let sizeFirst : Prop := ValidKey config key ∧ config.maxRecordBodyBytes.val < bodySize
  let refusedLarge : Prop := storesAfter = storesBefore ∧ response.status = 413
  let textWritten : Prop :=
    ∀ text, bodyText = some text → newRecord.body = text ∧ RecordWrite config hashOf storesBefore storesAfter newRecord result
  let invalidText : Prop := storesAfter = storesBefore ∧ response.status = 400
  let answered : Prop :=
    match result with
    | .ok () => response.status = 200 ∧ response.record = some newRecord
    | .error error => ErrorStatus error response.status
  let handled : Prop := if sizeFirst then refusedLarge else if decoded then textWritten ∧ answered else invalidText
  isCall ∧ Admitted config request ∧ role = .lead → newRecord.key = key ∧ handled

/-<contract>GET /records/notes -> 200 the same json as the put above-/
/-<contract>GET /records/unknown -> 404-/
/-<contract>GET /records/notes after DELETE /records/notes -> 410-/
/-<contract>GET /records/Notes or /records/..%2Fx -> 400-/
def GetRecordCall (config : DataHubConfig) (contractConfig : DataHubContractConfig) (key : RecordKey)
    (stores : HubStores) (request : HubRequest) (result : Except HubError Record) (response : HubResponse) : Prop :=
  let isCall : Prop := CallAtKey contractConfig.recordsPath.val "GET" key request
  let read : Prop := RecordRead config stores.records key result
  let answered : Prop :=
    match result with
    | .ok record => response.status = 200 ∧ response.record = some record
    | .error error => ErrorStatus error response.status
  isCall ∧ Admitted config request → read ∧ answered

/-<contract>DELETE /records/report with 5 records -> 200 {"sequence":6,"key":"report","kind":"tombstone","body":"","fileHash":null} and file report erased-/
/-<contract>DELETE /records/report twice -> second 410 store unchanged-/
/-<contract>DELETE /records/unknown -> 404 store unchanged-/
/-<contract>DELETE /records/Report -> 400 store unchanged-/
def DeleteRecordCall (config : DataHubConfig) (hashOf : HashFunction) (contractConfig : DataHubContractConfig)
    (role : HubRole) (key : RecordKey) (tombstone : Record) (storesBefore storesAfter : HubStores)
    (request : HubRequest) (result : Except HubError Unit) (response : HubResponse) : Prop :=
  let isCall : Prop := CallAtKey contractConfig.recordsPath.val "DELETE" key request
  let deleted : Prop := DeleteWritesTombstone config hashOf storesBefore storesAfter key tombstone result
  let answered : Prop :=
    match result with
    | .ok () => response.status = 200 ∧ response.record = some tombstone
    | .error error => ErrorStatus error response.status
  isCall ∧ Admitted config request ∧ role = .lead → deleted ∧ answered

/-<contract>PUT /files/report body 3 MB pdf with 4 records -> 200 {"sequence":5,"key":"report","kind":"put","body":"","fileHash":_}-/
/-<contract>PUT /files/report Content-Length 10485760 -> 200-/
/-<contract>PUT /files/report Content-Length 10485761 -> 413 before the body is read store unchanged-/
/-<contract>PUT /files/report chunked body over 10485760 bytes -> 413 after reading 10485761 bytes store unchanged-/
/-<contract>PUT /files/Report body 1 KB -> 400 store unchanged-/
def PutFileCall (config : DataHubConfig) (hashOf : HashFunction) (contractConfig : DataHubContractConfig)
    (role : HubRole) (key : RecordKey) (newRecord : Record) (fileBytes : FileBytes) (bytesRead : ByteCount)
    (storesBefore storesAfter : HubStores) (request : HubRequest) (result : Except HubError Unit)
    (response : HubResponse) : Prop :=
  let isCall : Prop := CallAtKey contractConfig.filesPath.val "PUT" key request
  let limit : ByteCount := config.maxFileBytes.val
  let declaredTooLarge : Prop := ∃ length, request.contentLength = some length ∧ limit < length
  let refusedEarly : Prop := bytesRead = 0 ∧ storesAfter = storesBefore ∧ result = .error .tooLarge
  let readingCapped : Prop := bytesRead ≤ limit + 1
  let fileInBody : Prop := request.body = some fileBytes ∧ newRecord.key = key
  let written : Prop := FileWriteWithRecord config hashOf storesBefore storesAfter newRecord fileBytes result
  let answered : Prop :=
    match result with
    | .ok () => response.status = 200 ∧ response.record = some newRecord
    | .error error => ErrorStatus error response.status
  let handled : Prop := if declaredTooLarge then refusedEarly else readingCapped ∧ fileInBody ∧ written
  isCall ∧ Admitted config request ∧ role = .lead → handled ∧ answered

/-<contract>GET /files/report -> 200 latest bytes of report-/
/-<contract>GET /files/notes for a text only record -> 404-/
/-<contract>GET /files/report after DELETE /records/report -> 410-/
def GetFileCall (config : DataHubConfig) (contractConfig : DataHubContractConfig) (key : RecordKey)
    (stores : HubStores) (request : HubRequest) (result : Except HubError FileBytes) (response : HubResponse) : Prop :=
  let isCall : Prop := CallAtKey contractConfig.filesPath.val "GET" key request
  let read : Prop := FileRead config stores key result
  let answered : Prop :=
    match result with
    | .ok fileBytes => response.status = 200 ∧ response.file = some fileBytes
    | .error error => ErrorStatus error response.status
  isCall ∧ Admitted config request → read ∧ answered

/-<contract>DELETE /files/report -> 405 store unchanged since files are deleted with DELETE /records/report-/
/-<contract>POST /records/notes -> 404 store unchanged-/
def OtherCall (config : DataHubConfig) (contractConfig : DataHubContractConfig)
    (storesBefore storesAfter : HubStores) (request : HubRequest) (response : HubResponse) : Prop :=
  let atKey (basePath : UrlPath) : Prop := ∃ key, request.path = basePath ++ "/" ++ key
  let recordCall : Prop := atKey contractConfig.recordsPath.val ∧ request.method ∈ ["PUT", "GET", "DELETE"]
  let fileCall : Prop := atKey contractConfig.filesPath.val ∧ request.method ∈ ["PUT", "GET"]
  let fileDelete : Prop := atKey contractConfig.filesPath.val ∧ request.method = "DELETE"
  let readPath : Prop := request.path = contractConfig.recordsPath.val ∨ request.path = contractConfig.statePath.val
  let readCall : Prop := request.method = "GET" ∧ readPath
  let knownCall : Prop := recordCall ∨ fileCall ∨ readCall
  let status : Prop := if fileDelete then response.status = 405 else response.status = 404
  Admitted config request ∧ (fileDelete ∨ ¬ knownCall) → storesAfter = storesBefore ∧ status

/- IO -/

end DataHub
