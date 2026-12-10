import «DataHub.spec»
import «LhRegistry.contract»

namespace DataHub

open Classical

/-
<?why>the corpora service and peer hubs rely on one fixed record file sync and state api
<?what>localhost http contract for records files sync pages and state of one corpora hub
<?how>calls reach c7.datahub.sapi4.localhost through lhregistry which adds the corpora header
kind microservice one per corpora per machine
boundary terminal command datahub CORPORA DATA_FOLDER HUB_PORT REGISTRY_PORT [PEER] · localhost HTTP · key in path · after in query · corpora in header X-Sapi4-Corpora · raw bytes in body
replies are one json record a json array of records a state object or raw file bytes · errors have an empty body
-/

/- Pure code -/

/-<contract>datahub c7 /tmp/hub-a 51400 8080 -> listens on 127.0.0.1:51400 then PUT /registrations/c7/datahub {"port":51400} at 8080-/
/-<contract>datahub c7 /tmp/hub-b 51401 8080 127.0.0.1:51400 -> syncs from the hub at 127.0.0.1:51400 then ready-/
/-<contract>datahub C7 /tmp/hub-a 51400 8080 -> exits nonzero without listening-/
def StartArguments (config : DataHubConfig) (arguments : List String) (started : Bool) : Prop :=
  let requiredArguments : List String :=
    [config.corporaId, config.dataFolder, toString config.hubPort.toNat, toString config.registryPort.toNat]
  let argumentsGiven : Prop := arguments = requiredArguments ++ config.syncPeer.toList
  argumentsGiven → (started = true ↔ ValidLabel config config.corporaId)

/-<contract>hub c7 at 51400 -> PUT registry.sapi4.localhost/registrations/c7/datahub {"port":51400} at REGISTRY_PORT-/
def RegistrationCall (config : DataHubConfig) (contractConfig : DataHubContractConfig)
    (request : LhRegistry.RegistryRequest) : Prop :=
  let routeKey : LhRegistry.RouteKey := { corporaId := config.corporaId, serviceName := config.serviceName.val }
  let atRegistry : Prop :=
    LhRegistry.RegistryEndpoint contractConfig.registry contractConfig.registryContract routeKey request
  atRegistry ∧ request.method = "PUT" ∧ request.bodyPort = some config.hubPort

/-<contract>DELETE /records/notes -> call at key notes with method DELETE-/
def CallAtKey (basePath : UrlPath) (method : HttpMethod) (key : RecordKey) (request : HubRequest) : Prop :=
  request.method = method ∧ request.path = basePath ++ "/" ++ key

/-<contract>GET /records/notes with X-Sapi4-Corpora c8 at hub c7 -> 403 store unchanged-/
/-<contract>PUT /records/notes while syncing -> 503 store unchanged-/
def CallGuard (config : DataHubConfig) (contractConfig : DataHubContractConfig)
    (storesBefore storesAfter : HubStores) (request : HubRequest) (result : Except HubError Unit)
    (response : HubResponse) : Prop :=
  let stateCall : Prop := request.method = "GET" ∧ request.path = contractConfig.statePath.val
  let ownCorpora : Prop := request.requestCorpora = some config.corporaId
  let corporaChecked : Prop := OwnCorporaOnly config request.requestCorpora storesBefore storesAfter result
  let readyChecked : Prop := ownCorpora ∧ ¬ stateCall → ServesOnlyWhenReady storesBefore.state result
  let notReadyUnchanged : Prop := result = .error .notReady → storesAfter = storesBefore
  let statusMatches : Prop := ∀ error, result = .error error → ErrorStatus error response.status
  corporaChecked ∧ readyChecked ∧ notReadyUnchanged ∧ statusMatches

/-<contract>GET /records/notes with X-Sapi4-Corpora c7 at ready hub c7 -> admitted-/
def Admitted (config : DataHubConfig) (stores : HubStores) (request : HubRequest) : Prop :=
  request.requestCorpora = some config.corporaId ∧ stores.state = .ready

/-<contract>PUT /records/notes body "hi" with 3 records -> 200 {"sequence":4,"key":"notes","kind":"put","body":"hi","fileName":null}-/
/-<contract>PUT /records/Notes body "hi" -> 400 store unchanged-/
/-<contract>PUT /records/report body "x" when file report exists -> 200 and file report erased-/
def PutRecordCall (config : DataHubConfig) (contractConfig : DataHubContractConfig) (key : RecordKey)
    (newRecord : Record) (storesBefore storesAfter : HubStores) (request : HubRequest) (accepted : Bool)
    (response : HubResponse) : Prop :=
  let isCall : Prop := CallAtKey contractConfig.recordsPath.val "PUT" key request
  let recordForKey : Prop := newRecord.key = key ∧ newRecord.fileName = none
  let bodyText : Option RecordBody := String.fromUTF8? (request.body.getD ByteArray.empty)
  let written : Prop :=
    bodyText.isSome → bodyText = some newRecord.body ∧ RecordWrite config storesBefore.records storesAfter.records newRecord accepted
  let otherFilesKept : Prop :=
    ∀ otherName, otherName ≠ key → storesAfter.files otherName = storesBefore.files otherName
  let filesAfterWrite : Prop :=
    if accepted then storesAfter.files key = none ∧ otherFilesKept else storesAfter.files = storesBefore.files
  let status : Prop :=
    if accepted then response.status = 200 ∧ response.record = some newRecord
    else ErrorStatus .badKey response.status
  isCall ∧ Admitted config storesBefore request →
    recordForKey ∧ written ∧ filesAfterWrite ∧ status

/-<contract>GET /records/notes -> 200 the same json as the put above-/
/-<contract>GET /records/notes after DELETE /records/notes -> 404-/
/-<contract>GET /records/unknown -> 404-/
def GetRecordCall (config : DataHubConfig) (contractConfig : DataHubContractConfig) (key : RecordKey)
    (stores : HubStores) (request : HubRequest) (result : Except HubError Record) (response : HubResponse) : Prop :=
  let isCall : Prop := CallAtKey contractConfig.recordsPath.val "GET" key request
  let latest : Prop := LatestRecordWins stores.records key result
  let answered : Prop :=
    match result with
    | .ok record => response.status = 200 ∧ response.record = some record
    | .error error => ErrorStatus error response.status
  isCall ∧ Admitted config stores request → latest ∧ answered

/-<contract>DELETE /records/report with 5 records -> 200 {"sequence":6,"key":"report","kind":"tombstone","body":"","fileName":"report"} and file report erased-/
/-<contract>DELETE /records/report twice -> second 404 store unchanged-/
def DeleteRecordCall (config : DataHubConfig) (contractConfig : DataHubContractConfig) (key : RecordKey)
    (storesBefore storesAfter : HubStores) (request : HubRequest) (latestRecord : Except HubError Record)
    (tombstone : Record) (accepted : Bool) (response : HubResponse) : Prop :=
  let isCall : Prop := CallAtKey contractConfig.recordsPath.val "DELETE" key request
  let latest : Prop := LatestRecordWins storesBefore.records key latestRecord
  let deleted : Prop := DeleteWritesTombstone storesBefore storesAfter latestRecord tombstone accepted
  let status : Prop := if accepted then response.status = 200 else ErrorStatus .notFound response.status
  isCall ∧ Admitted config storesBefore request → latest ∧ deleted ∧ status

/-<contract>PUT /files/report body 3 MB pdf with 4 records -> 200 {"sequence":5,"key":"report","kind":"put","body":"","fileName":"report"}-/
/-<contract>PUT /files/report body 11 MB -> 413 store unchanged-/
/-<contract>PUT /files/Report body 1 KB -> 400 store unchanged-/
def PutFileCall (config : DataHubConfig) (contractConfig : DataHubContractConfig) (key : RecordKey)
    (newRecord : Record) (fileBytes : FileBytes) (storesBefore storesAfter : HubStores) (request : HubRequest)
    (accepted : Bool) (response : HubResponse) : Prop :=
  let isCall : Prop := CallAtKey contractConfig.filesPath.val "PUT" key request
  let fileInBody : Prop := request.body = some fileBytes ∧ newRecord.key = key
  let written : Prop := FileWriteWithRecord config storesBefore storesAfter newRecord fileBytes accepted
  let tooLarge : Prop := config.maxFileBytes.val < fileBytes.size
  let status : Prop :=
    if accepted then response.status = 200 ∧ response.record = some newRecord
    else if tooLarge then ErrorStatus .tooLarge response.status
    else ErrorStatus .badKey response.status
  isCall ∧ Admitted config storesBefore request → fileInBody ∧ written ∧ status

/-<contract>GET /files/report -> 200 latest bytes of report-/
/-<contract>GET /files/report after DELETE /records/report -> 404-/
def GetFileCall (config : DataHubConfig) (contractConfig : DataHubContractConfig) (key : RecordKey)
    (stores : HubStores) (request : HubRequest) (response : HubResponse) : Prop :=
  let isCall : Prop := CallAtKey contractConfig.filesPath.val "GET" key request
  let answered : Prop :=
    match stores.files key with
    | some fileBytes => response.status = 200 ∧ response.file = some fileBytes
    | none => ErrorStatus .notFound response.status
  isCall ∧ Admitted config stores request → answered

/-<contract>GET /records?after=2 with 5 records and page limit 100 -> 200 [{"sequence":3,...},{"sequence":4,...},{"sequence":5,...}]-/
/-<contract>GET /records?after=0 with 250 records and page limit 100 -> 200 page records 1 to 100-/
/-<contract>GET /records?after=5 with 5 records -> 200 []-/
/-<contract>GET /records?after=10 with 5 records -> 200 []-/
def SyncPageCall (config : DataHubConfig) (contractConfig : DataHubContractConfig) (afterSequence : Sequence)
    (stores : HubStores) (request : HubRequest) (response : HubResponse) : Prop :=
  let isCall : Prop :=
    request.method = "GET" ∧ request.path = contractConfig.recordsPath.val ∧ request.afterQuery = some afterSequence
  let pageInOrder : Prop :=
    ∃ earlierRecords laterRecords, stores.records = earlierRecords ++ response.page ++ laterRecords ∧
      earlierRecords.length = min afterSequence stores.records.length
  let pageSize : Length := min contractConfig.maxPageRecords.val (stores.records.length - afterSequence)
  let pageFull : Prop := response.page.length = pageSize
  isCall ∧ Admitted config stores request → response.status = 200 ∧ pageInOrder ∧ pageFull

/-<contract>GET /state while syncing -> 200 {"state":"syncing"}-/
/-<contract>GET /state with X-Sapi4-Corpora c8 at hub c7 -> 403-/
def StateCall (config : DataHubConfig) (contractConfig : DataHubContractConfig) (stores : HubStores)
    (request : HubRequest) (response : HubResponse) : Prop :=
  let isCall : Prop := request.method = "GET" ∧ request.path = contractConfig.statePath.val
  let ownCorpora : Prop := request.requestCorpora = some config.corporaId
  isCall ∧ ownCorpora → response.status = 200 ∧ response.state = some stores.state

/-<contract>POST /records/notes -> 404 store unchanged-/
/-<contract>GET /records?after=abc -> 404 store unchanged-/
def OtherCall (config : DataHubConfig) (contractConfig : DataHubContractConfig)
    (storesBefore storesAfter : HubStores) (request : HubRequest) (response : HubResponse) : Prop :=
  let atKey (basePath : UrlPath) : Prop := ∃ key, request.path = basePath ++ "/" ++ key
  let recordCall : Prop := atKey contractConfig.recordsPath.val ∧ request.method ∈ ["PUT", "GET", "DELETE"]
  let fileCall : Prop := atKey contractConfig.filesPath.val ∧ request.method ∈ ["PUT", "GET"]
  let pageCall : Prop := request.path = contractConfig.recordsPath.val ∧ request.afterQuery.isSome
  let readCall : Prop := request.method = "GET" ∧ (pageCall ∨ request.path = contractConfig.statePath.val)
  let knownCall : Prop := recordCall ∨ fileCall ∨ readCall
  ¬ knownCall ∧ Admitted config storesBefore request →
    ErrorStatus .notFound response.status ∧ storesAfter = storesBefore

/- IO -/

end DataHub
