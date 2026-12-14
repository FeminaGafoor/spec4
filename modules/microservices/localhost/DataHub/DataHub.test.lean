import «DataHub.Sync.contract»
import TestEnv

namespace DataHub

/-
<?why>prove one corpora hub and its lead follower sync keep the spec and contracts through real localhost calls
<?what>composite user falls and edge scenarios over the localhost HTTP contracts with toml fixtures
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

abbrev HexText := String

abbrev FillText := String

abbrev RawText := String

abbrev ExePath := String

abbrev FixtureFileName := String

abbrev FailureReason := String

inductive Requirement where
  | validKey
  | recordsAppendOnly
  | filesMatchRecords
  | recordRead
  | fileRead
  | recordWrite
  | fileWriteWithRecord
  | deleteWritesTombstone
  | loopbackOnly
  | ownCorporaOnly
  | errorStatus
  | validCorporaId
  | roleFromPeer
  | syncStateMoves
  | writesKeepState
  | followerReadOnly
  | readsNeverWaitForSync
  | followAnswer
  | followStep
  | keepsFollowing
  | registersAfterListening
  | startFailures
  | callGuard
  | putRecordCall
  | getRecordCall
  | deleteRecordCall
  | putFileCall
  | getFileCall
  | otherCall
  | startArguments
  | registrationCall
  | followCall
  | followerWriteCall
  | stateCall

structure HubStart where
  hub : HubName
  corpora : CorporaId
  port : Port
  peerPort : Option Port
  arguments : Option (List String)

structure HubCall where
  method : HttpMethod
  path : UrlPath
  corpora : List CorporaId
  text : Option String
  hex : Option HexText
  size : Option ByteCount
  fill : Option FillText

structure ReplyExpectation where
  status : StatusCode
  json : Option JsonText
  size : Option ByteCount
  fill : Option FillText

inductive TestAction where
  | startHub (start : HubStart)
  | stopHub (hub : HubName)
  | resetHub (hub : HubName)
  | call (hub : HubName) (request : HubCall)
  | waitReply (hub : HubName) (request : HubCall) (reply : ReplyExpectation)
  | waitState (hub : HubName) (state : StateName)
  | waitReadyAfterRetry (hub : HubName)
  | sendRaw (hub : HubName) (text : RawText)
  | stopRegistry
  | readRegistrations
  | connectFromNetwork (hub : HubName)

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
  | replied (status : StatusCode) (json : JsonText) (size : ByteCount) (uniformByte : Option UInt8)

structure DataHubTestConfig where
  hubStartMs : Msec
  portReleaseMs : Msec
  stateWaitMs : Msec
  registryWaitMs : Msec
  peerReturnWaitMs : Msec
  stepTimeoutMs : Msec
  registryPort : Port
  fillByte : UInt8
  firstErrorStatus : StatusCode
  corporaHeader : HeaderName
  registryHost : String
  readyState : StateName
  workFolder : String
  echoCommand : String
  fixturesDir : String
  fixtureFiles : List FixtureFileName

def dataHubTestConfig : DataHubTestConfig :=
  { hubStartMs := 10000, portReleaseMs := 5000, stateWaitMs := 10000, registryWaitMs := 5000,
    peerReturnWaitMs := 65000, stepTimeoutMs := 90000, registryPort := 51399, fillByte := 97,
    firstErrorStatus := 400, corporaHeader := "X-Sapi4-Corpora", registryHost := "registry.sapi4.localhost",
    readyState := "ready", workFolder := "/tmp/datahub-verify", echoCommand := "echo",
    fixturesDir := "modules/microservices/localhost/DataHub/fixtures/DataHub",
    fixtureFiles := ["user.toml", "falls.toml", "edge.toml"] }

def canonicalJson (text : JsonText) : JsonText :=
  match Lean.Json.parse text with
  | .ok json => json.compress
  | .error _ => text

def fillByteOf (fill : Option FillText) : UInt8 :=
  let firstCharacter : Option Char := fill.bind (fun text => text.toList.head?)
  (firstCharacter.map (fun character => character.toNat.toUInt8)).getD dataHubTestConfig.fillByte

/-<proposition>an observation meets its expectation and a reply matches status json filled size and has an empty error body-/
def Meets (observation : Observation) (expectation : Expectation) : Prop :=
  match observation, expectation with
  | .done, .done => True
  | .refused, .refused => True
  | .exited, .exited => True
  | .registrations paths, .registrations expectedPaths => paths = expectedPaths
  | .replied status json size uniformByte, .replied reply =>
    let statusMet : Prop := status = reply.status
    let jsonMet : Prop := reply.json.isNone = true ∨ json = canonicalJson (reply.json.getD "")
    let sizeMet : Prop := reply.size.isNone = true ∨ (size = reply.size.getD 0 ∧ uniformByte = some (fillByteOf reply.fill))
    let errorBodyEmpty : Prop := status < dataHubTestConfig.firstErrorStatus ∨ size = 0
    statusMet ∧ jsonMet ∧ sizeMet ∧ errorBodyEmpty
  | _, _ => False

abbrev NamedCase := TestEnv.CaseSpec Requirement

def namedCases : List NamedCase := [
  /-<user>records and files are written read and deleted and deleting one file keeps every other file-/
  ⟨"user-write-read-delete", .user, [.putRecordCall, .recordWrite, .recordsAppendOnly, .getRecordCall, .recordRead,
    .putFileCall, .fileWriteWithRecord, .getFileCall, .fileRead, .deleteRecordCall, .deleteWritesTombstone,
    .filesMatchRecords, .errorStatus]⟩,
  /-<user>a follower copies the lead keeps following new records and refuses writes-/
  ⟨"user-follower-follows", .user, [.startArguments, .roleFromPeer, .syncStateMoves, .followStep, .keepsFollowing,
    .followerReadOnly, .followerWriteCall, .writesKeepState, .stateCall]⟩,
  /-<user>a follow call answers new records with the check record or an empty page after its wait-/
  ⟨"user-follow-call", .user, [.followCall, .followAnswer]⟩,
  /-<user>a started hub registers its route at the registry-/
  ⟨"user-registers", .user, [.registersAfterListening, .registrationCall]⟩,
  /-<falls>bad keys text paths queries and sizes fail with their status without changing the store-/
  ⟨"falls-bad-input", .falls, [.validKey, .errorStatus, .putRecordCall, .putFileCall, .deleteRecordCall,
    .getRecordCall, .followCall, .otherCall]⟩,
  /-<falls>a follower whose lead is down still reads refuses writes and gets ready once the lead returns-/
  ⟨"falls-peer-down", .falls, [.readsNeverWaitForSync, .syncStateMoves, .stateCall, .startFailures, .followerReadOnly]⟩,
  /-<falls>records and files survive a hub restart-/
  ⟨"falls-restart-keeps-data", .falls, [.recordsAppendOnly, .getRecordCall, .getFileCall]⟩,
  /-<falls>a follower of a reset lead flags diverged and keeps serving its own records-/
  ⟨"falls-lead-reset-diverges", .falls, [.followStep, .syncStateMoves, .readsNeverWaitForSync]⟩,
  /-<edge>calls without exactly one corpora header of this corpora are refused-/
  ⟨"edge-other-corpora", .edge, [.ownCorporaOnly, .callGuard, .errorStatus]⟩,
  /-<edge>a follower never becomes ready from a lead of another corpora-/
  ⟨"edge-peer-other-corpora", .edge, [.followStep, .readsNeverWaitForSync]⟩,
  /-<edge>bad corpora ids bad ports missing arguments and a down registry stop startup-/
  ⟨"edge-start-arguments", .edge, [.startArguments, .validCorporaId, .startFailures]⟩,
  /-<edge>the network cannot reach a hub-/
  ⟨"edge-network", .edge, [.loopbackOnly]⟩,
  /-<edge>a hub keeps serving after oversized garbage and cut requests-/
  ⟨"edge-hub-survives", .edge, [.errorStatus, .stateCall]⟩]

deriving instance DecidableEq for Requirement

instance (observation : Observation) (expectation : Expectation) : Decidable (Meets observation expectation) := by
  cases observation <;> cases expectation <;> dsimp only [Meets] <;> infer_instance

def allRequirements : List Requirement :=
  [.validKey, .recordsAppendOnly, .filesMatchRecords, .recordRead, .fileRead, .recordWrite, .fileWriteWithRecord,
   .deleteWritesTombstone, .loopbackOnly, .ownCorporaOnly, .errorStatus, .validCorporaId, .roleFromPeer,
   .syncStateMoves, .writesKeepState, .followerReadOnly, .readsNeverWaitForSync, .followAnswer, .followStep,
   .keepsFollowing, .registersAfterListening, .startFailures, .callGuard, .putRecordCall, .getRecordCall,
   .deleteRecordCall, .putFileCall, .getFileCall, .otherCall, .startArguments, .registrationCall, .followCall,
   .followerWriteCall, .stateCall]

theorem allRequirements_complete (requirement : Requirement) : requirement ∈ allRequirements := by
  cases requirement <;> simp [allRequirements]

deriving instance Lean.FromJson for Requirement, HubStart, HubCall, ReplyExpectation, TestAction, Expectation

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

def hexDigit (character : Char) : Nat :=
  if character.isDigit then character.toNat - '0'.toNat else character.toLower.toNat - 'a'.toNat + 10

def bytesOfHex (hex : HexText) : ByteArray :=
  let digits : List Nat := hex.toList.map hexDigit
  let byteAt (index : Nat) : UInt8 := (16 * digits[2 * index]! + digits[2 * index + 1]!).toUInt8
  ByteArray.mk ((List.range (digits.length / 2)).map byteAt).toArray

def requestBody (request : HubCall) : ByteArray :=
  match request.text, request.hex, request.size with
  | some text, _, _ => TestEnv.ascii text
  | none, some hex, _ => bytesOfHex hex
  | none, none, some size => ByteArray.mk (Array.replicate size (fillByteOf request.fill))
  | none, none, none => ByteArray.empty

def replyObservation (status : StatusCode) (body : ByteArray) : Observation :=
  let bytes : List UInt8 := body.toList
  let uniformByte : Option UInt8 :=
    match bytes.head? with
    | some firstByte => if bytes.all (fun byte => byte == firstByte) then some firstByte else none
    | none => none
  .replied status (canonicalJson (TestEnv.textOf body)) body.size uniformByte

def describe : Observation → String
  | .done => "done"
  | .refused => "refused"
  | .exited => "exited nonzero"
  | .registrations paths => s!"registrations {paths}"
  | .replied status json size uniformByte => s!"replied {status} · {size} bytes · fill {uniformByte} · {json.take 120}"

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

def hubFolder (runner : RunnerState) (hub : HubName) : String := runner.config.workFolder ++ "/" ++ hub

def startHub (runner : RunnerState) (start : HubStart) : IO Observation := do
  let config := runner.config
  let folder := hubFolder runner start.hub
  IO.FS.createDirAll folder
  let peer : List String := start.peerPort.toList.map (fun port => s!"127.0.0.1:{port}")
  let standardArguments := [start.corpora, folder, toString start.port, toString config.registryPort] ++ peer
  let arguments := start.arguments.getD standardArguments
  let child ← IO.Process.spawn { cmd := runner.hubExe, args := arguments.toArray, stdin := .null, stdout := .null, stderr := .null }
  let listening := TestEnv.canConnect (TestEnv.loopbackAt start.port)
  let exitCode : IO.Ref (Option UInt32) ← IO.mkRef none
  let exitedNow : IO Bool := do
    if (← exitCode.get).isNone then
      let checkedCode ← child.tryWait
      exitCode.set checkedCode
    pure (← exitCode.get).isSome
  let settled : IO Bool := do pure ((← exitedNow) || (← listening))
  discard <| TestEnv.waitFor config.hubStartMs settled
  let registryDown := (← runner.registry.get).isNone
  if registryDown then discard <| TestEnv.waitFor config.hubStartMs exitedNow
  discard exitedNow
  match ← exitCode.get with
  | some code => pure (if code != 0 then .exited else .refused)
  | none =>
    runner.hubs.modify (fun hubs => hubs ++ [{ name := start.hub, corpora := start.corpora, port := start.port, child }])
    pure (if ← listening then .done else .refused)

def stopHub (runner : RunnerState) (hub : HubName) : IO Observation := do
  let running ← findHub runner hub
  try running.child.kill catch _ => pure ()
  discard running.child.wait
  runner.hubs.modify (fun hubs => hubs.filter (fun entry => entry.name != hub))
  let portReleased : IO Bool := not <$> TestEnv.canConnect (TestEnv.loopbackAt running.port)
  pure (if ← TestEnv.waitFor runner.config.portReleaseMs portReleased then .done else .refused)

def resetHub (runner : RunnerState) (hub : HubName) : IO Observation := do
  let folder := hubFolder runner hub
  let running := (← runner.hubs.get).any (fun entry => entry.name == hub)
  if running then return .refused
  if ← System.FilePath.pathExists folder then IO.FS.removeDirAll folder
  pure .done

def callHub (runner : RunnerState) (hub : HubName) (request : HubCall) : IO Observation := do
  let running ← findHub runner hub
  let body := requestBody request
  let corporaHeaders : TestEnv.HttpHeaders := request.corpora.map (fun corpora => (runner.config.corporaHeader, corpora))
  let headers := corporaHeaders ++ [("Content-Length", toString body.size), ("Connection", "close")]
  let conn ← TestEnv.Conn.open (TestEnv.loopbackAt running.port)
  try
    conn.send (TestEnv.requestHead running.port request.method request.path "127.0.0.1" headers ++ body)
  catch _ => pure ()
  let some head ← conn.readHead | return .refused
  let reply ← conn.readWholeBody head (toEnd := true)
  conn.close
  pure (replyObservation (TestEnv.statusOf head) reply)

def waitReply (runner : RunnerState) (hub : HubName) (request : HubCall) (reply : ReplyExpectation)
    (withinMs : Msec) : IO Observation := do
  let reached : IO Bool := do
    match ← (try some <$> callHub runner hub request catch _ => pure none) with
    | some observation => pure (decide (Meets observation (.replied reply)))
    | none => pure false
  pure (if ← TestEnv.waitFor withinMs reached then .done else .refused)

def waitState (runner : RunnerState) (hub : HubName) (state : StateName) (withinMs : Msec) : IO Observation := do
  let running ← findHub runner hub
  let stateCall : HubCall :=
    { method := "GET", path := "/state", corpora := [running.corpora], text := none, hex := none, size := none, fill := none }
  let stateReply : ReplyExpectation := { status := 200, json := some s!"\{\"state\":\"{state}\"}", size := none, fill := none }
  waitReply runner hub stateCall stateReply withinMs

def sendRaw (runner : RunnerState) (hub : HubName) (text : RawText) : IO Observation := do
  let running ← findHub runner hub
  let conn ← TestEnv.Conn.open (TestEnv.loopbackAt running.port)
  try conn.send (TestEnv.ascii text) catch _ => pure ()
  conn.close
  pure .done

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
    try running.child.kill catch _ => pure ()
    discard running.child.wait
  runner.hubs.set []
  if let some registry ← runner.registry.get then TestEnv.stopCaptured registry
  runner.registry.set none
  runner.registrations.set []
  if ← System.FilePath.pathExists runner.config.workFolder then IO.FS.removeDirAll runner.config.workFolder

def runAction (runner : RunnerState) (loaded : LoadedStep) : IO StepOutcome :=
  let config := runner.config
  match loaded.action with
  | .startHub start => .observed <$> startHub runner start
  | .stopHub hub => .observed <$> stopHub runner hub
  | .resetHub hub => .observed <$> resetHub runner hub
  | .call hub request => .observed <$> callHub runner hub request
  | .waitReply hub request reply => .observed <$> waitReply runner hub request reply config.stateWaitMs
  | .waitState hub state => .observed <$> waitState runner hub state config.stateWaitMs
  | .waitReadyAfterRetry hub => .observed <$> waitState runner hub config.readyState config.peerReturnWaitMs
  | .sendRaw hub text => .observed <$> sendRaw runner hub text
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
