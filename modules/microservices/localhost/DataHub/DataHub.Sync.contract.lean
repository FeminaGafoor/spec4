import «DataHub.contract»
import «LhRegistry.contract»

namespace DataHub

open Classical

/-
<?why>the router and follower hubs rely on one fixed start follow and state api
<?what>terminal command and localhost http contract for starting following and reading the state of one corpora hub
<?how>the router starts a lead without a peer or a follower with its own local address as peer
kind microservice one per corpora per machine
boundary terminal command datahub CORPORA DATA_FOLDER HUB_PORT REGISTRY_PORT [PEER] · localhost HTTP · after and wait in query · corpora in header X-Sapi4-Corpora
a follow reply is {"check":record|null,"records":[record,...]} · a state reply is {"state":"empty"|"syncing"|"ready"|"diverged"} · errors have an empty body
-/

/- Pure code -/

/-<contract>datahub c7 /tmp/hub-a 51400 8080 -> lead listens on 127.0.0.1:51400 then PUT /registrations/c7/datahub {"port":51400} at 8080-/
/-<contract>datahub c7 /tmp/hub-b 51401 8080 127.0.0.1:52000 -> follower follows the lead through 127.0.0.1:52000-/
/-<contract>datahub C7 /tmp/hub-a 51400 8080 -> exits nonzero without listening-/
/-<contract>datahub c7 /tmp/hub-a 70000 8080 -> exits nonzero without listening-/
/-<contract>datahub c7 /tmp/hub-a -> exits nonzero without listening-/
def StartArguments (config : DataHubConfig) (sync : SyncConfig) (arguments : List String)
    (portsParsed started : Bool) : Prop :=
  let requiredArguments : List String :=
    [config.corporaId, config.dataFolder, toString config.hubPort.toNat, toString config.registryPort.toNat]
  let argumentsMatch : Prop := arguments = requiredArguments ++ sync.peer.toList
  let countAllowed : Prop := arguments.length = 4 ∨ arguments.length = 5
  let startAllowed : Prop := countAllowed ∧ portsParsed = true ∧ ValidCorporaId config config.corporaId
  (started = true ↔ startAllowed) ∧ (started = true → argumentsMatch)

/-<contract>hub c7 at 51400 -> PUT registry.sapi4.localhost/registrations/c7/datahub {"port":51400} at REGISTRY_PORT-/
def RegistrationCall (config : DataHubConfig) (contractConfig : DataHubContractConfig)
    (request : LhRegistry.RegistryRequest) : Prop :=
  let routeKey : LhRegistry.RouteKey := { corporaId := config.corporaId, serviceName := config.serviceName.val }
  let atRegistry : Prop := LhRegistry.RegistryEndpoint config.registry contractConfig.registryContract routeKey request
  atRegistry ∧ request.method = "PUT" ∧ request.bodyPort = some config.hubPort

/-<contract>GET /records?after=2&wait=10000 at a lead with 5 records -> 200 at once {"check":{"sequence":2,...},"records":[{"sequence":3,...},{"sequence":4,...},{"sequence":5,...}]}-/
/-<contract>GET /records?after=5&wait=10000 at a lead with 5 records -> held until record 6 is written then 200 {"check":{"sequence":5,...},"records":[{"sequence":6,...}]}-/
/-<contract>GET /records?after=5&wait=10000 with no new record -> 200 after 10000 ms {"check":{"sequence":5,...},"records":[]}-/
/-<contract>GET /records?after=0 with 250 records and page limit 100 -> 200 at once {"check":null,"records":[{"sequence":1,...},...,{"sequence":100,...}]}-/
/-<contract>GET /records?after=10 with 5 records -> 200 at once {"check":null,"records":[]}-/
/-<contract>GET /records?after=2&wait=abc -> answered at once as if wait were 0-/
/-<contract>GET /records?after=abc -> 400-/
/-<contract>GET /records -> 404-/
def FollowCall (config : DataHubConfig) (sync : SyncConfig) (contractConfig : DataHubContractConfig)
    (stores : HubStores) (request : HubRequest) (waitedMs : Msec) (answered : Bool) (response : HubResponse) : Prop :=
  let isCall : Prop := request.method = "GET" ∧ request.path = contractConfig.recordsPath.val
  let askedWaitMs : Msec := request.waitMs.getD 0
  let pageLimit : Length := contractConfig.maxPageRecords.val
  let followed (after : Sequence) : Prop :=
    FollowAnswer sync pageLimit stores.records after askedWaitMs waitedMs answered response.checkRecord response.page
  let replied : Prop :=
    match request.afterQuery with
    | .number after => followed after ∧ (answered = true → response.status = 200)
    | .invalid => response.status = 400
    | .absent => response.status = 404
  isCall ∧ Admitted config request → replied

/-<contract>PUT /records/notes or PUT /files/report at a follower -> 409 store unchanged-/
/-<contract>DELETE /records/notes at a follower -> 409 store unchanged-/
/-<contract>GET /records/notes at a follower while syncing -> 200 from its local records-/
def FollowerWriteCall (config : DataHubConfig) (contractConfig : DataHubContractConfig) (role : HubRole)
    (storesBefore storesAfter : HubStores) (request : HubRequest) (result : Except HubError Unit)
    (response : HubResponse) : Prop :=
  let atKey (basePath : UrlPath) : Prop := ∃ key, request.path = basePath ++ "/" ++ key
  let putCall : Prop := request.method = "PUT" ∧ (atKey contractConfig.recordsPath.val ∨ atKey contractConfig.filesPath.val)
  let deleteCall : Prop := request.method = "DELETE" ∧ atKey contractConfig.recordsPath.val
  let refused : Prop := FollowerReadOnly role true storesBefore storesAfter result
  let statusMatches : Prop := ∀ error, result = .error error → ErrorStatus error response.status
  (putCall ∨ deleteCall) ∧ Admitted config request → refused ∧ statusMatches

/-<contract>GET /state at a follower while syncing -> 200 {"state":"syncing"}-/
/-<contract>GET /state after the logs stopped matching -> 200 {"state":"diverged"}-/
/-<contract>GET /state with X-Sapi4-Corpora c8 at hub c7 -> 403-/
def StateCall (config : DataHubConfig) (contractConfig : DataHubContractConfig) (state : HubState)
    (request : HubRequest) (response : HubResponse) : Prop :=
  let isCall : Prop := request.method = "GET" ∧ request.path = contractConfig.statePath.val
  isCall ∧ Admitted config request → response.status = 200 ∧ response.state = some state

/- IO -/

end DataHub
