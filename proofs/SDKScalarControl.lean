import proofs.SDKScalarBridge

/-! A closed interpreter for the checked `TypedWitness.ScalarWitness.claim`
host-control plan. Provider replies are canonical bounded scalars. The model
starts with an empty invocation journal, checks the staged-read overlay at each
private read, and records a rejected staged-read reply as a still-pending call.
Provider errors, malformed or crossed protocol responses, retry counts, and
the runtime's resource counters are outside this interpreter. -/
namespace Noctium.SDKScalarControl

open Lean
open Noctium.SDKScalarVerification

private def span : Json := json% {"line":1,"file":"","column":1}

private def ref (name : String) : Json :=
  json% {"tag":"reference","name":$(toJson name),"span":$(span)}

private def uintOne : Json :=
  json% {"tag":"uint","value":"1","maximum":"255","span":$(span)}

private def witnessCall (site name : String) (arguments : List Json := []) : Json :=
  json% {"tag":"witnessCall","site":$(toJson site),"name":$(toJson name),
    "arguments":$(toJson arguments),"span":$(span)}

private def functionCall (function : String) (arguments : List Json) : Json :=
  json% {"tag":"call","function":$(toJson function),
    "arguments":$(toJson arguments),"span":$(span)}

private def bind (name type : String) (value : Json) : Json :=
  json% {"tag":"bind","name":$(toJson name),"type":$(toJson type),
    "value":$(value),"span":$(span)}

private def assertEq (left right : Json) : Json :=
  json% {"tag":"assert","condition":{"tag":"eq","left":$(left),
    "right":$(right),"span":$(span)},"span":$(span)}

private def stageJson (value : Json) : Json :=
  json% {"tag":"stage","capability":"private","key":"cache/last",
    "type":"UIntRange<256>","value":$(value),"span":$(span)}

private def returnValue (value : Json) : Json :=
  json% {"tag":"return","value":$(value),"span":$(span)}

private def parameter (name : String) : Json :=
  json% {"name":$(toJson name),"type":"UIntRange<256>"}

private def function (id name : String) (parameters body : List Json) : Json :=
  json% {"id":$(toJson id),"name":$(toJson name),
    "parameters":$(toJson parameters),"resultType":"UIntRange<256>",
    "body":$(toJson body)}

private def fetchBody : List Json :=
  [bind "previous" "UIntRange<256>" (witnessCall "read-cache" "cache"),
   assertEq (ref "previous") uintOne,
   returnValue (witnessCall "fetch-value" "lookup" [ref "seed"])]

private def claimBody : List Json :=
  [stageJson uintOne,
   bind "afterStage" "UIntRange<256>" (witnessCall "read-after-stage" "cache"),
   assertEq (ref "afterStage") uintOne,
   bind "first" "UIntRange<256>" (functionCall "s0d0" [ref "seed"]),
   bind "second" "UIntRange<256>" (functionCall "s0d0" [ref "seed"]),
   assertEq (ref "first") (ref "expected"),
   assertEq (ref "second") (ref "expected"),
   stageJson (ref "second"),
   returnValue (ref "expected")]

private def expectedFunctions : Json :=
  toJson [
    function "s0d0" "fetch" [parameter "seed"] fetchBody,
    function "s0d1" "claim" [parameter "expected", parameter "seed"] claimBody]

private def expectedInputs : Json := json% [
  {"visibility":"public","type":"UIntRange<256>","name":"expected"},
  {"visibility":"private","type":"UIntRange<256>","name":"seed"}]

private def expectedWitnesses : Json := json% [
  {"resultType":"UIntRange<256>","privateKey":null,
   "parameters":[{"type":"UIntRange<256>","name":"seed"}],
   "operation":"noctium.lookup.v1","name":"lookup","capability":"lookup"},
  {"resultType":"UIntRange<256>","privateKey":"cache/last","parameters":[],
   "operation":"private_state.read.v1","name":"cache","capability":"private"}]

private def inputBinding (name : String) : Json :=
  json% {"name":$(toJson name),"type":"UIntRange<256>","inputs":[$(toJson name)]}

private def circuitInput (name visibility : String) : Json :=
  json% {"name":$(toJson name),"type":"UIntRange<256>","visibility":$(toJson visibility)}

private def expectedCircuitInputs : Json := toJson [
  circuitInput "expected" "public", circuitInput "seed" "private",
  circuitInput "$helper3" "private", circuitInput "$helper6" "private",
  circuitInput "$helper9" "private", circuitInput "$helper12" "private",
  circuitInput "$helper15" "private"]

private def expectedInputBindings : Json := toJson [inputBinding "expected", inputBinding "seed"]

private def expectedCircuitOutputs : Json := json% [
  {"name":"result","type":"UIntRange<256>"}]

private structure Route where
  ordinal : String
  site : String
  name : String
  inputs : List String
  path : List String
  resultType : String
  deriving DecidableEq, Repr

private def expectedRoutes : List Route := [
  ⟨"0", "read-after-stage", "cache", ["$helper3"], ["s0d1"], "UIntRange<256>"⟩,
  ⟨"1", "read-cache", "cache", ["$helper6"], ["s0d1", "s0d0"], "UIntRange<256>"⟩,
  ⟨"2", "fetch-value", "lookup", ["$helper9"], ["s0d1", "s0d0"], "UIntRange<256>"⟩,
  ⟨"3", "read-cache", "cache", ["$helper12"], ["s0d1", "s0d0"], "UIntRange<256>"⟩,
  ⟨"4", "fetch-value", "lookup", ["$helper15"], ["s0d1", "s0d0"], "UIntRange<256>"⟩]

private def exactObjectKeys (value : Json) (expected : List String) : _root_.Bool :=
  match value.getObj? with
  | .error _ => Bool.false
  | .ok obj =>
      let actual := obj.toList.map Prod.fst
      actual.length == expected.length && expected.all actual.contains

private def route (row : Json) : Option Route := do
  if !exactObjectKeys row ["inputs", "name", "ordinal", "path", "resultType", "site"] then
    none
  let ordinal ← (row.getObjValAs? String "ordinal").toOption
  let site ← (row.getObjValAs? String "site").toOption
  let name ← (row.getObjValAs? String "name").toOption
  let inputs ← (row.getObjValAs? (List String) "inputs").toOption
  let path ← (row.getObjValAs? (List String) "path").toOption
  let resultType ← (row.getObjValAs? String "resultType").toOption
  pure ⟨ordinal, site, name, inputs, path, resultType⟩

private def fieldEquals (value : Json) (name : String) (expected : Json) : _root_.Bool :=
  (value.getObjVal? name).toOption == some expected

private def routes (binding : Json) : Option (List Route) := do
  let rows ← (binding.getObjValAs? (List Json) "calls").toOption
  rows.mapM route

private def signaturesMatch (binding : Json) : _root_.Bool :=
  fieldEquals binding "signatures" expectedWitnesses

private def nativeRelationMatches (binding : Json) : _root_.Bool :=
  match (binding.getObjVal? "nativeRelation").toOption with
  | none => Bool.false
  | some relation =>
      exactObjectKeys relation ["do_communications_commitment", "inputs", "instructions", "outputs", "version"] &&
      fieldEquals relation "do_communications_commitment" (toJson Bool.true) &&
      fieldEquals relation "inputs" (toJson ([] : List Json)) &&
      fieldEquals relation "outputs" (toJson ([] : List Json)) &&
      fieldEquals relation "version" (json% {"major":4,"minor":0}) &&
      SDKScalarRelation.checked relation

private def bindingMatches (binding : Json) : _root_.Bool :=
  exactObjectKeys binding ["calls", "circuitInputs", "circuitName", "circuitOutputs",
      "inputBindings", "kind", "nativeRelation", "schemaVersion", "signatures",
      "sourceExport", "target", "types"] &&
  fieldEquals binding "circuitName" (toJson "TypedWitness.scalarRelation") &&
  fieldEquals binding "circuitInputs" expectedCircuitInputs &&
  fieldEquals binding "circuitOutputs" expectedCircuitOutputs &&
  fieldEquals binding "inputBindings" expectedInputBindings &&
  fieldEquals binding "kind" (toJson "typed-witness-bindings") &&
  fieldEquals binding "schemaVersion" (toJson (1 : Nat)) &&
  fieldEquals binding "sourceExport" (toJson "scalar") &&
  fieldEquals binding "target" (json% {"contractName":"TypedWitness.ScalarWitness",
    "entrypoint":"claim","kind":"entrypoint",
    "nativeCircuitFile":"TypedWitness.ScalarWitness.claim.zkir",
    "targetProfile":"midnight-ledger-10-zkir-4.0.0-rc.2"}) &&
  fieldEquals binding "types" (toJson ([] : List Json)) &&
  routes binding == some expectedRoutes && signaturesMatch binding &&
  nativeRelationMatches binding

def checked (control : Json) : _root_.Bool :=
  ((do
    let bindingText ← (control.getObjValAs? String "binding").toOption
    let binding ← (Json.parse bindingText).toOption
    let entryName ← (control.getObjValAs? String "entry").toOption
    let functions ← (control.getObjVal? "functions").toOption
    let limits ← (control.getObjVal? "limits").toOption
    pure (exactObjectKeys control ["binding", "entry", "functions", "inputs", "kind",
          "limits", "mode", "name", "schemaVersion", "types", "witnesses"] &&
      entryName == "s0d1" && functions == expectedFunctions &&
      fieldEquals control "inputs" expectedInputs &&
      fieldEquals control "kind" (toJson "host-control") &&
      exactObjectKeys limits ["maxSteps"] &&
      fieldEquals limits "maxSteps" (toJson (131072 : Nat)) &&
      fieldEquals control "mode" (toJson "native") &&
      fieldEquals control "name" (toJson "scalar") &&
      fieldEquals control "schemaVersion" (toJson (2 : Nat)) &&
      fieldEquals control "types" (toJson ([] : List Json)) &&
      fieldEquals control "witnesses" expectedWitnesses &&
      bindingMatches binding)
    ) : Option _root_.Bool).getD Bool.false

/-- Private arguments after the runtime adds the key to a typed read.
Request identifiers and the namespace are outside this projection. -/
inductive Arguments where
  | key (name : String)
  | seed (value : Fin 256)
  deriving DecidableEq, Repr

abbrev ProviderCall := String × String × Arguments
abbrev Journal := List (String × Fin 256)

private def afterStageCall : ProviderCall := ("read-after-stage", "cache", .key "cache/last")
private def cacheCall : ProviderCall := ("read-cache", "cache", .key "cache/last")
private def lookupCall (seed : Fin 256) : ProviderCall := ("fetch-value", "lookup", .seed seed)

/-- The request order follows claim, then two sequential calls to fetch. -/
def providerTrace (seed : Fin 256) : List ProviderCall :=
  [afterStageCall, cacheCall, lookupCall seed, cacheCall, lookupCall seed]

private def stageCache (journal : Journal) (value : Fin 256) : Journal :=
  ("cache/last", value) :: journal.filter (fun item => item.1 != "cache/last")

private def cacheOverlay (journal : Journal) : Option (Fin 256) :=
  (journal.find? (fun item => item.1 == "cache/last")).map Prod.snd

def emptyJournal : Journal := []

def afterFirstStage : Journal := stageCache emptyJournal 1

private theorem afterFirstStageOverlay : cacheOverlay afterFirstStage = some (1 : Fin 256) := by rfl

def finalWrites (r : SDKScalarVerification.Request) : Journal :=
  stageCache afterFirstStage r.secondLookup

inductive Outcome where
  | waiting (calls : List ProviderCall) (writes : Journal) (site : String)
  | failed (calls : List ProviderCall)
  | completed (calls : List ProviderCall) (writes : Journal) (result : Fin 256)
  deriving DecidableEq, Repr

def Outcome.providerCalls : Outcome → List ProviderCall
  | .waiting calls _ _ | .failed calls | .completed calls _ _ => calls

def Outcome.invocationWrites : Outcome → Journal
  | .waiting _ writes _ | .completed _ writes _ => writes
  | .failed _ => []

/-- A provider read of the just-staged key must return the newest journal
value. A rejected reply keeps its pending call and journal. Lookup replies
remain external values, and the source asserts both against `expected` after
all callbacks finish. -/
def interpret (r : SDKScalarVerification.Request) : Outcome :=
  if some r.staged = cacheOverlay afterFirstStage then
    if some r.firstRead = cacheOverlay afterFirstStage then
      if some r.secondRead = cacheOverlay afterFirstStage then
        if r.firstLookup = r.expected ∧ r.secondLookup = r.expected then
          .completed (providerTrace r.seed) (finalWrites r) r.expected
        else .failed (providerTrace r.seed)
      else .waiting [afterStageCall, cacheCall, lookupCall r.seed, cacheCall] afterFirstStage "read-cache"
    else .waiting [afterStageCall, cacheCall] afterFirstStage "read-cache"
  else .waiting [afterStageCall] afterFirstStage "read-after-stage"

private def isComplete : Outcome → _root_.Bool
  | .completed .. => Bool.true
  | _ => Bool.false

def run (control : Json) (r : SDKScalarVerification.Request) : Option Outcome :=
  if checked control then some (interpret r) else none

def successful (control : Json) (r : SDKScalarVerification.Request) : _root_.Bool :=
  match run control r with
  | none => Bool.false
  | some outcome => isComplete outcome

def providerArguments (calls : List ProviderCall) : List Arguments :=
  calls.map fun call => call.2.2

theorem provider_trace_arguments (seed : Fin 256) :
    providerArguments (providerTrace seed) =
      [.key "cache/last", .key "cache/last", .seed seed, .key "cache/last", .seed seed] := by rfl

theorem interpret_success_iff (r : SDKScalarVerification.Request) :
    isComplete (interpret r) = Bool.true ↔ r.valid := by
  cases r with
  | mk expected seed staged firstRead firstLookup secondRead secondLookup =>
      by_cases hStage : staged = 1 <;>
        by_cases hFirst : firstRead = 1 <;>
        by_cases hSecond : secondRead = 1 <;>
        by_cases hLookups : firstLookup = expected ∧ secondLookup = expected <;>
        simp [isComplete, interpret, afterFirstStageOverlay, hStage, hFirst, hSecond, hLookups,
          SDKScalarVerification.Request.valid]

theorem interpret_completed_iff (r : SDKScalarVerification.Request) :
    interpret r = .completed (providerTrace r.seed) (finalWrites r) r.expected ↔ r.valid := by
  constructor
  · intro complete
    have done : isComplete (interpret r) = Bool.true := by rw [complete]; rfl
    exact (interpret_success_iff r).mp done
  · intro valid
    rcases valid with ⟨staged, firstRead, secondRead, firstLookup, secondLookup⟩
    simp [interpret, afterFirstStageOverlay, finalWrites, stageCache,
      providerTrace, staged, firstRead,
      secondRead, firstLookup, secondLookup]

theorem staged_reads_are_overlay (r : SDKScalarVerification.Request) (valid : r.valid) :
    cacheOverlay afterFirstStage = some r.staged ∧
    cacheOverlay afterFirstStage = some r.firstRead ∧
    cacheOverlay afterFirstStage = some r.secondRead := by
  rcases valid with ⟨staged, firstRead, secondRead, _, _⟩
  simp [afterFirstStageOverlay, staged, firstRead, secondRead]

theorem accepted_reads_finish_provider_trace (r : SDKScalarVerification.Request)
    (staged : r.staged = 1) (firstRead : r.firstRead = 1) (secondRead : r.secondRead = 1) :
    (interpret r).providerCalls = providerTrace r.seed := by
  by_cases lookups : r.firstLookup = r.expected ∧ r.secondLookup = r.expected
  · simp [Outcome.providerCalls, interpret, afterFirstStageOverlay, staged, firstRead, secondRead, lookups]
  · simp [Outcome.providerCalls, interpret, afterFirstStageOverlay, staged, firstRead, secondRead, lookups]

theorem successful_journal_is_latest_stage (r : SDKScalarVerification.Request)
    (valid : r.valid) : finalWrites r = [("cache/last", r.expected)] := by
  rcases valid with ⟨_, _, _, _, secondLookup⟩
  simp [finalWrites, afterFirstStage, emptyJournal, stageCache, secondLookup]

theorem successful_observation (control : Json) (ok : checked control = Bool.true)
    (r : SDKScalarVerification.Request) (valid : r.valid) :
    run control r = some (.completed (providerTrace r.seed) (finalWrites r) r.expected) := by
  simp [run, ok, interpret_completed_iff, valid]

theorem success_iff (control : Json) (ok : checked control = Bool.true)
    (r : SDKScalarVerification.Request) : successful control r = Bool.true ↔ r.valid := by
  simp [successful, run, ok, interpret_success_iff]

theorem first_read_rejected_keeps_stage (r : SDKScalarVerification.Request)
    (mismatch : r.staged ≠ 1) :
    interpret r = .waiting [afterStageCall] afterFirstStage "read-after-stage" := by
  simp [interpret, afterFirstStageOverlay, mismatch]

theorem second_read_rejected_keeps_stage (r : SDKScalarVerification.Request)
    (staged : r.staged = 1) (mismatch : r.firstRead ≠ 1) :
    interpret r = .waiting [afterStageCall, cacheCall] afterFirstStage "read-cache" := by
  simp [interpret, afterFirstStageOverlay, staged, mismatch]

theorem third_read_rejected_keeps_stage (r : SDKScalarVerification.Request)
    (staged : r.staged = 1) (firstRead : r.firstRead = 1)
    (mismatch : r.secondRead ≠ 1) :
    interpret r = .waiting [afterStageCall, cacheCall, lookupCall r.seed, cacheCall]
      afterFirstStage "read-cache" := by
  simp [interpret, afterFirstStageOverlay, staged, firstRead, mismatch]

theorem lookup_assertion_failure_drops_stage (control : Json) (ok : checked control = Bool.true)
    (r : SDKScalarVerification.Request)
    (staged : r.staged = 1) (firstRead : r.firstRead = 1) (secondRead : r.secondRead = 1)
    (badLookup : r.firstLookup ≠ r.expected ∨ r.secondLookup ≠ r.expected) :
    run control r = some (.failed (providerTrace r.seed)) := by
  have bad : ¬ (r.firstLookup = r.expected ∧ r.secondLookup = r.expected) := by
    intro both
    rcases badLookup with first | second
    · exact first both.1
    · exact second both.2
  simp [run, ok, interpret, afterFirstStageOverlay, staged, firstRead, secondRead, bad]

theorem lookup_assertion_failure_drops_writes (control : Json) (ok : checked control = Bool.true)
    (r : SDKScalarVerification.Request)
    (staged : r.staged = 1) (firstRead : r.firstRead = 1) (secondRead : r.secondRead = 1)
    (badLookup : r.firstLookup ≠ r.expected ∨ r.secondLookup ≠ r.expected) :
    (run control r).map Outcome.invocationWrites = some [] := by
  rw [lookup_assertion_failure_drops_stage control ok r staged firstRead secondRead badLookup]
  rfl

theorem failed_outcome_has_no_invocation_writes (calls : List ProviderCall) :
    (Outcome.failed calls).invocationWrites = [] := by rfl

/-- The lookup provider receives the seed twice. Equal successful public
outputs do not imply equal provider traffic. -/
theorem provider_iff (a b : Request) (left : a.valid) (right : b.valid) :
    (interpret a).providerCalls = (interpret b).providerCalls ↔ a.seed = b.seed := by
  rw [(interpret_completed_iff a).mpr left, (interpret_completed_iff b).mpr right]
  simp [Outcome.providerCalls, providerTrace, lookupCall]

theorem writes_iff (a b : Request) (left : a.valid) (right : b.valid) :
    (interpret a).invocationWrites = (interpret b).invocationWrites ↔ a.expected = b.expected := by
  rw [(interpret_completed_iff a).mpr left, (interpret_completed_iff b).mpr right,
    successful_journal_is_latest_stage a left, successful_journal_is_latest_stage b right]
  simp [Outcome.invocationWrites]

open Verification NativeRelation SDKScalarImpact

/-- The same five replies determine completion and the unique accepted
public operands and successor of the decoded native model. -/
theorem native_completion (control plan call : Json) (ok : checked control = Bool.true)
    (matched : Matches plan) (relation : SDKScalarRelation.checked call = Bool.true)
    (hash : Hash) (r : Request) (old : Fin 256) (given proposed : Scalar)
    (after : NativeState.Machine) :
    Accepted plan call hash (embed r.expected) (embed old) given proposed r.privateFields after ↔
      successful control r = Bool.true ∧ given = embed r.expected ∧ proposed = embed r.expected ∧
      after = successor (embed r.expected) := by
  rw [success_iff control ok, native_iff plan call matched relation]

end Noctium.SDKScalarControl
