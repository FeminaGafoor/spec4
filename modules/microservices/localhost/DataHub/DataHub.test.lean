import «DataHub.contract»
import TestEnv

namespace DataHub

/-
<?why>prove one corpora hub keeps its spec and contract through real localhost calls
<?what>composite user falls and edge scenarios over the localhost HTTP contract with toml fixtures
<?how>each scenario starts a registry mock and real hubs runs ordered actions and decides each expectation on the observations
kind microservice tests at localhost HTTP
boundary loopback only with fixtures in fixtures/DataHub and shared helpers in test-env/
run lake exe datahub-verify PATH_TO_DATAHUB_EXE from the spec4 root
-/

/- Pure code -/

abbrev CaseId := String

abbrev HubName := String

abbrev StateName := String

abbrev JsonText := String

abbrev ExePath := String

abbrev FixtureFileName := String

abbrev FailureReason := String

inductive Requirement where
  | validLabel
  | recordsAppendOnly
  | latestRecordWins
  | recordWrite
  | fileWriteWithRecord
  | deleteWritesTombstone
  | syncStateMoves
  | syncCatchesUp
  | servesOnlyWhenReady
  | loopbackOnly
  | ownCorporaOnly
  | registersAfterListening
  | errorStatus
  | startArguments
  | callGuard
  | putRecordCall
  | getRecordCall
  | deleteRecordCall
  | putFileCall
  | getFileCall
  | syncPageCall
  | stateCall
  | registrationCall
  | otherCall
  | startFailures

structure HubStart where
  hub : HubName
  corpora : CorporaId
  port : Port
  peerPort : Option Port

structure HubCall where
  method : HttpMethod
  path : UrlPath
  corpora : Option CorporaId
  text : Option String
  size : Option ByteCount

inductive TestAction where
  | startHub (start : HubStart)
  | stopHub (hub : HubName)
  | call (hub : HubName) (request : HubCall)
  | waitState (hub : HubName) (state : StateName)
  | waitReadyAfterRetry (hub : HubName)
  | stopRegistry
  | readRegistrations
  | connectFromNetwork (hub : HubName)

structure ReplyExpectation where
  status : StatusCode
  json : Option JsonText
  size : Option ByteCount

inductive Expectation where
  | done
  | refused
  | exited
  | registrations (paths : List UrlPath)
  | replied (reply : ReplyExpectation)

inductive Observation where
  | done
  | refused
  | exited
  | registrations (paths : List UrlPath)
  | replied (status : StatusCode) (json : JsonText) (size : ByteCount) (filled : Bool)

def canonicalJson (text : JsonText) : JsonText :=
  match Lean.Json.parse text with
  | .ok json => json.compress
  | .error _ => text

/-<proposition>an observation meets its expectation and a reply matches status json and filled size when given-/
def Meets (observation : Observation) (expectation : Expectation) : Prop :=
  match observation, expectation with
  | .done, .done => True
  | .refused, .refused => True
  | .exited, .exited => True
  | .registrations paths, .registrations expectedPaths => paths = expectedPaths
  | .replied status json size filled, .replied reply =>
    let statusMet : Prop := status = reply.status
    let jsonMet : Prop := reply.json.isNone = true ∨ json = canonicalJson (reply.json.getD "")
    let sizeMet : Prop := reply.size.isNone = true ∨ (size = reply.size.getD 0 ∧ filled = true)
    statusMet ∧ jsonMet ∧ sizeMet
  | _, _ => False

abbrev NamedCase := TestEnv.CaseSpec Requirement

def namedCases : List NamedCase := [
  /-<user>a record and a file are written read and deleted in one corpora-/
  ⟨"user-write-read-delete", .user, [.putRecordCall, .recordWrite, .recordsAppendOnly, .getRecordCall,
    .latestRecordWins, .putFileCall, .fileWriteWithRecord, .getFileCall, .deleteRecordCall, .deleteWritesTombstone]⟩,
  /-<user>a new machine syncs records and files from a peer then serves them-/
  ⟨"user-sync-new-machine", .user, [.startArguments, .syncStateMoves, .syncCatchesUp, .syncPageCall, .stateCall]⟩,
  /-<user>a started hub registers its route at the registry-/
  ⟨"user-registers", .user, [.registersAfterListening, .startArguments, .registrationCall]⟩,
  /-<falls>bad keys big files and missing deletes fail without changing the store-/
  ⟨"falls-bad-input", .falls, [.validLabel, .errorStatus, .putRecordCall, .putFileCall, .deleteRecordCall,
    .syncPageCall]⟩,
  /-<falls>a hub whose peer is down stays syncing and answers not ready until the peer returns-/
  ⟨"falls-peer-down", .falls, [.servesOnlyWhenReady, .syncStateMoves, .stateCall, .callGuard, .startFailures]⟩,
  /-<falls>records and files survive a hub restart-/
  ⟨"falls-restart-keeps-data", .falls, [.recordsAppendOnly, .getRecordCall, .getFileCall]⟩,
  /-<edge>calls for another corpora or without the corpora header are refused and calls outside the contract are not found-/
  ⟨"edge-other-corpora", .edge, [.ownCorporaOnly, .callGuard, .errorStatus, .otherCall]⟩,
  /-<edge>a hub never becomes ready from a peer of another corpora-/
  ⟨"edge-peer-other-corpora", .edge, [.syncCatchesUp, .ownCorporaOnly]⟩,
  /-<edge>a bad corpora id or a refused registration stops startup and the network cannot reach a hub-/
  ⟨"edge-start-and-network", .edge, [.startArguments, .validLabel, .loopbackOnly, .startFailures]⟩]

structure DataHubTestConfig where
  hubStartMs : Msec
  portReleaseMs : Msec
  stateWaitMs : Msec
  registryWaitMs : Msec
  peerReturnWaitMs : Msec
  stepTimeoutMs : Msec
  registryPort : Port
  fillByte : UInt8
  corporaHeader : HeaderName
  registryHost : String
  readyState : StateName
  lanAddressName : HubName
  workFolder : String
  echoCommand : String
  fixturesDir : String
  fixtureFiles : List FixtureFileName

def dataHubTestConfig : DataHubTestConfig :=
  { hubStartMs := 10000, portReleaseMs := 5000, stateWaitMs := 10000, registryWaitMs := 5000,
    peerReturnWaitMs := 65000, stepTimeoutMs := 90000, registryPort := 51399, fillByte := 97,
    corporaHeader := "X-Sapi4-Corpora", registryHost := "registry.sapi4.localhost", readyState := "ready",
    lanAddressName := "lan_ipv4", workFolder := "/tmp/datahub-verify", echoCommand := "echo",
    fixturesDir := "modules/microservices/localhost/DataHub/fixtures/DataHub",
    fixtureFiles := ["user.toml", "falls.toml", "edge.toml"] }

deriving instance DecidableEq for Requirement

instance (observation : Observation) (expectation : Expectation) : Decidable (Meets observation expectation) := by
  cases observation <;> cases expectation <;> dsimp only [Meets] <;> infer_instance

def allRequirements : List Requirement :=
  [.validLabel, .recordsAppendOnly, .latestRecordWins, .recordWrite, .fileWriteWithRecord, .deleteWritesTombstone,
   .syncStateMoves, .syncCatchesUp, .servesOnlyWhenReady, .loopbackOnly, .ownCorporaOnly, .registersAfterListening,
   .errorStatus, .startArguments, .callGuard, .putRecordCall, .getRecordCall, .deleteRecordCall, .putFileCall,
   .getFileCall, .syncPageCall, .stateCall, .registrationCall, .otherCall, .startFailures]

theorem allRequirements_complete (requirement : Requirement) : requirement ∈ allRequirements := by
  cases requirement <;> simp [allRequirements]

deriving instance Lean.FromJson for Requirement, HubStart, HubCall, TestAction, ReplyExpectation, Expectation

structure FixtureStep where
  action : TestAction
  expected : Expectation
deriving Lean.FromJson

abbrev LoadedStep := FixtureStep

abbrev LoadedSteps := List LoadedStep

abbrev LoadedCase := TestEnv.LoadedCase Requirement FixtureStep

abbrev LoadedCases := List LoadedCase

inductive StepOutcome where
  | observed (observation : Observation)
  | skipped (reason : FailureReason)
  | broken (reason : FailureReason)

inductive CaseVerdict where
  | passed
  | failed (reason : FailureReason)
  | skipped (reason : FailureReason)

abbrev CaseVerdicts := List (CaseId × CaseVerdict)

def registrationPathOf (config : DataHubTestConfig) (line : String) : Option UrlPath := do
  let json ← (Lean.Json.parse line).toOption
  let event ← (json.getObjValAs? String "event").toOption
  let method ← (json.getObjValAs? String "method").toOption
  let path ← (json.getObjValAs? String "path").toOption
  let pairs ← (json.getObjValAs? (Array (Array String)) "headers").toOption
  let hostPair := pairs.find? (fun pair => pair.size == 2 && pair[0]!.toLower == "host")
  let host : String := (hostPair.map (fun pair => pair[1]!)).getD ""
  if event == "request" && method == "PUT" && host.startsWith config.registryHost then some path else none

def replyObservation (config : DataHubTestConfig) (status : StatusCode) (body : ByteArray) : Observation :=
  let filled : Bool := body.toList.all (fun byte => byte == config.fillByte)
  .replied status (canonicalJson (TestEnv.textOf body)) body.size filled

def requestBody (config : DataHubTestConfig) (request : HubCall) : ByteArray :=
  match request.text, request.size with
  | some text, _ => TestEnv.ascii text
  | none, some size => ByteArray.mk (Array.replicate size config.fillByte)
  | none, none => ByteArray.empty

def describe : Observation → String
  | .done => "done"
  | .refused => "refused"
  | .exited => "exited nonzero"
  | .registrations paths => s!"registrations {paths}"
  | .replied status json size filled => s!"replied {status} · {size} bytes · filled {filled} · {json.take 120}"

/- IO -/

abbrev HubChild := IO.Process.Child { stdin := .null, stdout := .null, stderr := .null }

structure RunningHub where
  name : HubName
  corpora : CorporaId
  port : Port
  child : HubChild

structure RunnerState where
  config : DataHubTestConfig
  hubExe : ExePath
  selfExe : ExePath
  hubs : IO.Ref (List RunningHub)
  registry : IO.Ref (Option TestEnv.CapturedProcess)
  registrations : IO.Ref (List UrlPath)

def findHub (runner : RunnerState) (hub : HubName) : IO RunningHub := do
  let some running := (← runner.hubs.get).find? (fun entry => entry.name == hub)
    | throw (IO.userError s!"hub {hub} is not running")
  pure running

def recordRegistry (runner : RunnerState) (line : String) : IO Unit :=
  match registrationPathOf runner.config line with
  | some path => runner.registrations.modify (fun paths => paths ++ [path])
  | none => pure ()

def startRegistry (runner : RunnerState) : IO Unit := do
  let port := runner.config.registryPort
  let child ← TestEnv.startCaptured runner.selfExe #[runner.config.echoCommand, toString port] (recordRegistry runner)
  runner.registry.set (some child)
  unless ← TestEnv.waitFor runner.config.hubStartMs (TestEnv.canConnect (TestEnv.loopbackAt port)) do
    throw (IO.userError s!"the registry mock did not listen at 127.0.0.1:{port}")

def startHub (runner : RunnerState) (start : HubStart) : IO Observation := do
  let config := runner.config
  let folder := config.workFolder ++ "/" ++ start.hub
  IO.FS.createDirAll folder
  let peer : List String := start.peerPort.toList.map (fun port => s!"127.0.0.1:{port}")
  let arguments := [start.corpora, folder, toString start.port, toString config.registryPort] ++ peer
  let child ← IO.Process.spawn { cmd := runner.hubExe, args := arguments.toArray, stdin := .null, stdout := .null, stderr := .null }
  let listening := TestEnv.canConnect (TestEnv.loopbackAt start.port)
  let settled : IO Bool := do pure ((← child.tryWait).isSome || (← listening))
  discard <| TestEnv.waitFor config.hubStartMs settled
  let registryDown := (← runner.registry.get).isNone
  if registryDown then discard <| TestEnv.waitFor config.hubStartMs (do pure (← child.tryWait).isSome)
  match ← child.tryWait with
  | some exitCode => pure (if exitCode != 0 then .exited else .refused)
  | none =>
    runner.hubs.modify (fun hubs => hubs ++ [{ name := start.hub, corpora := start.corpora, port := start.port, child }])
    pure (if ← listening then .done else .refused)

def stopHub (runner : RunnerState) (hub : HubName) : IO Observation := do
  let running ← findHub runner hub
  running.child.kill
  discard running.child.wait
  runner.hubs.modify (fun hubs => hubs.filter (fun entry => entry.name != hub))
  let portReleased : IO Bool := not <$> TestEnv.canConnect (TestEnv.loopbackAt running.port)
  pure (if ← TestEnv.waitFor runner.config.portReleaseMs portReleased then .done else .refused)

def callHub (runner : RunnerState) (hub : HubName) (request : HubCall) : IO Observation := do
  let running ← findHub runner hub
  let body := requestBody runner.config request
  let corporaHeader : TestEnv.HttpHeaders := request.corpora.toList.map (fun corpora => (runner.config.corporaHeader, corpora))
  let headers := corporaHeader ++ [("Content-Length", toString body.size), ("Connection", "close")]
  let conn ← TestEnv.Conn.open (TestEnv.loopbackAt running.port)
  try
    conn.send (TestEnv.requestHead running.port request.method request.path "127.0.0.1" headers ++ body)
  catch _ => pure ()
  let some head ← conn.readHead | return .refused
  let reply ← conn.readWholeBody head (toEnd := true)
  conn.close
  pure (replyObservation runner.config (TestEnv.statusOf head) reply)

def waitState (runner : RunnerState) (hub : HubName) (state : StateName) (withinMs : Msec) : IO Observation := do
  let running ← findHub runner hub
  let stateCall : HubCall := { method := "GET", path := "/state", corpora := some running.corpora, text := none, size := none }
  let expected := canonicalJson s!"\{\"state\":\"{state}\"}"
  let reached : IO Bool := do
    match ← (try some <$> callHub runner hub stateCall catch _ => pure none) with
    | some (.replied 200 json _ _) => pure (json == expected)
    | _ => pure false
  pure (if ← TestEnv.waitFor withinMs reached then .done else .refused)

def stopRegistry (runner : RunnerState) : IO Observation := do
  if let some registry ← runner.registry.get then TestEnv.stopCaptured registry
  runner.registry.set none
  let portReleased : IO Bool := not <$> TestEnv.canConnect (TestEnv.loopbackAt runner.config.registryPort)
  pure (if ← TestEnv.waitFor runner.config.portReleaseMs portReleased then .done else .refused)

def readRegistrations (runner : RunnerState) : IO Observation := do
  let registered : IO Bool := do pure !(← runner.registrations.get).isEmpty
  discard <| TestEnv.waitFor runner.config.registryWaitMs registered
  pure (.registrations (← runner.registrations.get))

def connectFromNetwork (runner : RunnerState) (hub : HubName) : IO StepOutcome := do
  let running ← findHub runner hub
  let some lanAddress ← TestEnv.lanAddress? | return .skipped "no non-loopback IPv4 address on this machine"
  let reached ← TestEnv.canConnect (.v4 ⟨lanAddress, running.port⟩)
  pure (.observed (if reached then .done else .refused))

def cleanup (runner : RunnerState) : IO Unit := do
  for running in ← runner.hubs.get do
    running.child.kill
    discard running.child.wait
  runner.hubs.set []
  if let some registry ← runner.registry.get then TestEnv.stopCaptured registry
  runner.registry.set none
  runner.registrations.set []
  if ← System.FilePath.pathExists runner.config.workFolder then IO.FS.removeDirAll runner.config.workFolder

def runAction (runner : RunnerState) (loaded : LoadedStep) : IO StepOutcome :=
  match loaded.action with
  | .startHub start => .observed <$> startHub runner start
  | .stopHub hub => .observed <$> stopHub runner hub
  | .call hub request => .observed <$> callHub runner hub request
  | .waitState hub state => .observed <$> waitState runner hub state runner.config.stateWaitMs
  | .waitReadyAfterRetry hub => .observed <$> waitState runner hub runner.config.readyState runner.config.peerReturnWaitMs
  | .stopRegistry => .observed <$> stopRegistry runner
  | .readRegistrations => .observed <$> readRegistrations runner
  | .connectFromNetwork hub => connectFromNetwork runner hub

def runWithTimeout (runner : RunnerState) (loaded : LoadedStep) : IO StepOutcome := do
  try TestEnv.withTimeout runner.config.stepTimeoutMs (runAction runner loaded)
  catch failure => pure (.broken (toString failure))

def runSteps (runner : RunnerState) (stepNumber : Nat) : LoadedSteps → IO (Except CaseVerdict (List Observation))
  | [] => pure (.ok [])
  | loaded :: rest => do
    match ← runWithTimeout runner loaded with
    | .observed observation =>
      let met := decide (Meets observation loaded.expected)
      IO.println s!"    {if met then "ok  " else "FAIL"} step {stepNumber} · {describe observation}"
      let later ← runSteps runner (stepNumber + 1) rest
      pure (later.map (fun observations => observation :: observations))
    | .skipped reason =>
      IO.println s!"    SKIP step {stepNumber} · {reason}"
      pure (.error (.skipped reason))
    | .broken reason =>
      IO.println s!"    FAIL step {stepNumber} · {reason}"
      pure (.error (.failed reason))

def runCase (runner : RunnerState) (loaded : LoadedCase) : IO CaseVerdict := do
  IO.println s!"  {loaded.caseId}"
  let stepResults ← try
    startRegistry runner
    runSteps runner 1 loaded.fixture.steps.toList
  finally cleanup runner
  let steps := loaded.fixture.steps.toList
  let verdict := match stepResults with
    | .ok observed =>
      let allMet := observed.length == steps.length && (observed.zip steps).all (fun (actual, step) => decide (Meets actual step.expected))
      if allMet then .passed else .failed "scenario observations do not meet expectations"
    | .error stopped => stopped
  let verdictText := match verdict with
    | .passed => s!"PASS {loaded.caseId}"
    | .failed reason => s!"FAIL {loaded.caseId} · {reason}"
    | .skipped reason => s!"SKIP {loaded.caseId} · {reason}"
  IO.println s!"  {verdictText}"
  pure verdict

def missingNamedCases (loadedCases : LoadedCases) : CaseVerdicts :=
  let loadedIds := loadedCases.map (fun loaded => loaded.caseId)
  let missing := namedCases.filter (fun named => !loadedIds.contains named.caseId)
  missing.map (fun named => (named.caseId, .failed "named in step 3 but missing from the fixtures"))

open LSpec in
def runTests (hubExe : ExePath) (fixturesDir : Option System.FilePath) : IO UInt32 := do
  let config := dataHubTestConfig
  unless ← System.FilePath.pathExists hubExe do
    IO.println s!"unavailable prerequisite · no datahub executable at {hubExe}"
    IO.println "total 0 · passed 0 · failed 0 · skipped 0 · unavailable 1"
    return 1
  let dir := fixturesDir.getD config.fixturesDir
  let files ← config.fixtureFiles.mapM (fun (fileName : FixtureFileName) =>
    TestEnv.loadCases (requirement := Requirement) (step := FixtureStep) (dir / fileName))
  let loadedCases : LoadedCases := (files.map (fun file => file.1)).flatten
  let caseIds := loadedCases.map (fun loaded => loaded.caseId)
  if caseIds.eraseDups.length ≠ caseIds.length then throw (IO.userError "duplicate case ids in the fixtures")
  let selfExe := (← IO.appPath).toString
  let hubs : IO.Ref (List RunningHub) ← IO.mkRef []
  let registry : IO.Ref (Option TestEnv.CapturedProcess) ← IO.mkRef none
  let registrations : IO.Ref (List UrlPath) ← IO.mkRef []
  let runner : RunnerState := { config, hubExe, selfExe, hubs, registry, registrations }
  IO.println s!"DataHub step 3 · {loadedCases.length} cases from {dir}"
  let tests : LSpec.Spec := do
    sequential do
      for loaded in loadedCases do
        it loaded.caseId do
          TestEnv.assertResult (TestEnv.checkCase namedCases loaded)
          match ← runCase runner loaded with
          | .passed => pure ()
          | .failed reason => LSpec.fail reason
          | .skipped reason => LSpec.pendingWith reason
      for (caseId, _) in missingNamedCases loadedCases do
        it caseId (LSpec.fail "named in step 3 but missing from the fixtures")
      it "every requirement is covered by a case" do
        LSpec.expect (TestEnv.coversAll allRequirements loadedCases) "a requirement has no covering case"
  LSpec.lspecMain tests []

end DataHub

def main (arguments : List String) : IO UInt32 :=
  match arguments with
  | [command, port] =>
    if command == DataHub.dataHubTestConfig.echoCommand then
      match port.toNat? with
      | some portNumber => TestEnv.runEcho portNumber.toUInt16
      | none => throw (IO.userError s!"bad echo port {port}")
    else DataHub.runTests command (some port)
  | [hubExe] => DataHub.runTests hubExe none
  | _ => do
    IO.eprintln "usage: lake exe datahub-verify PATH_TO_DATAHUB_EXE [STEP3_FIXTURES_DIR]"
    pure 2
