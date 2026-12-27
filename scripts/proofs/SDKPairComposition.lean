import proofs.SDKPairComposition
import Noctium.Compiler

namespace Noctium.SDKPairCompositionChecks

open Lean Verification SDKPairArgumentsVerification SDKPairComposition

run_cmd do
  let env ← getEnv
  for root in [``caller_layout, ``caller_run, ``route_read, ``inspect_caller, ``targets_iff,
      ``callee_fields, ``fields_iff, ``composed_iff, ``composed_emits, ``payload_iff, ``native_composed_iff] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing pair composition theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

/-- Rebuild a selected entrypoint, including the optimizer and checked plan. -/
private def production (decl : Name) (contract : Contract) (selected : Entrypoint) :
    Except String (ByteArray × ByteArray) := do
  let ep := Passes.pruneEntrypoint selected
  let (plan, call) ← (Backend.Zkir.lowerPrunedEntrypoint contract.state ep .rangeAndAssertions).mapError
    (·.message)
  let raw ← Compiler.nativePlanJsonChecked TargetProfile.current decl
    contract.state contract.constructor ep plan Bool.false
  pure ((raw.compress ++ "\n").toUTF8, (call.pretty ++ "\n").toUTF8)

private def replay (root : System.FilePath) (decl : Name) (contract : Contract) (selected : Entrypoint) :
    IO (Json × Json) := do
  let stem := s!"{decl}.{selected.name}"
  let plan ← IO.FS.readBinFile (root / (stem ++ ".impact.json"))
  let call ← IO.FS.readBinFile (root / (stem ++ ".zkir"))
  let (planBytes, callBytes) ← IO.ofExcept (production decl contract selected)
  unless plan == planBytes && call == callBytes do
    throw (IO.userError s!"{stem} differs from fresh production output")
  let parse := fun bytes => IO.ofExcept (Json.parse (String.fromUTF8! bytes))
  pure (← parse plan, ← parse call)

/-- Focused caller artifact checks. These do not establish native caller soundness. -/
private def checkCaller (plan call : Json) : Except String Unit := do
  let slots := ["opening", "requestAmount", "requestOkay", "expected"]
  let ref := fun (name : String) => json% {"tag":"reference","name":$(toJson name)}
  let names := (List.range 4).map fun i => s!"_noctium_call_{i}_0"
  let bindings := (names.zip slots).map fun (name, slot) => json% [$(toJson name), $(ref slot)]
  let values := names.mapIdx fun i name =>
    if i == 0 then ref name else json% {"tag":"cast","type":"Native","value":$(ref name)}
  let digest := EntryPointHash.hash subject.entry.name
  unless operation == digest do throw "wrong claim operation identifier"
  let ops ← plan.getObjVal? "operations"
  unless ops == (json% [
    {"op":"dup"}, {"op":"index","pushPath":false,"slot":0},
    {"op":"popeq","alignment":"bytes32","expression":$(ref "target")},
    {"op":"claimcontractcall","address":$(ref "target"),
     "entryPointHash":{"tag":"bytes32Literal","values":$(toJson digest)},
     "commitment":{"tag":"lets","bindings":$(toJson bindings),
       "body":{"tag":"transientHash","values":$(toJson values)}}}]) do
    throw "wrong route read or claim operands"
  let rows ← call.getObjValAs? (Array Json) "instructions"
  let some hash := rows[77]? | throw "missing caller hash"
  let some emission := rows[78]? | throw "missing claim emission"
  let inputs := slots.map ("%input_" ++ ·)
  unless hash == (json% {"op":"transient_hash","output":"%v59","inputs":$(toJson inputs)}) &&
      emission == (json% {"op":"impact","guard":"0x01","inputs":[
        "0x10","0x01","0x03","0x20","0x20",
        "0xfffffffffefffffffe5bfeff02a4bd5305d8a10908d83933487d9d2953a7ed73",
        "%input__noctium_bytes_target_0","%input__noctium_bytes_target_1","0x8a","%v58","%v59"]}) do
    throw "wrong native caller hash input or output use"

private def mutationControls (plan call : Json) : Except String Unit := do
  let ops ← plan.getObjValAs? (Array Json) "operations"
  let callerClaim := ops[3]!
  let wrongAddress := callerClaim.setObjVal! "address" (json% {"tag":"reference","name":"route"})
  let wrongOp := callerClaim.setObjVal! "entryPointHash"
    (json% {"tag":"bytes32Literal","values":$(toJson (EntryPointHash.hash "forward"))})
  for changed in [wrongAddress, wrongOp] do
    let .error "wrong route read or claim operands" := checkCaller (plan.setObjVal! "operations" (.arr (ops.set! 3 changed))) call |
      throw "accepted changed claim address or operation"
  let rows ← call.getObjValAs? (Array Json) "instructions"
  let fields ← rows[77]!.getObjValAs? (Array Json) "inputs"
  for changed in [fields.swapIfInBounds 1 2, fields.eraseIdx! 0, fields.eraseIdx! 3] do
    let hash := rows[77]!.setObjVal! "inputs" (.arr changed)
    let .error "wrong native caller hash input or output use" := checkCaller plan (call.setObjVal! "instructions" (.arr (rows.set! 77 hash))) |
      throw "accepted reordered or shortened native caller preimage"

private def sourceControls : Except String Unit := do
  let f : Forward := ⟨⟨13, by decide⟩, ⟨7, Bool.false⟩, 255⟩
  let r : Request := ⟨255, f.request, ⟨255, Bool.true⟩⟩
  let route := List.replicate 32 3
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unexpected hash"}
  let (out, _) ← subject.entry.run ctx r.env (ledger 19)
  let some fields := calleeFields f.opening r.env out | throw "missing callee fields"
  unless fields == [13, 7, 0, 255] do throw "unexpected callee fields"
  let outputs ← caller.circuit.run ctx f.env
  let (env, _) ← runEffectWithEnv ctx caller.effects[0] (outputs ++ f.env) (routeState route)
  let oracle := fun (xs : List Nat) => fun (observed : List Nat) =>
    if observed == xs then Except.ok 11 else Except.error "unexpected input"
  let check := fun xs => inspect {ctx with transientHash := oracle xs} env caller.effects[1]
  let (target, digest, value) ← check fields
  unless target == route && digest == EntryPointHash.hash subject.entry.name && value == 11 do
    throw "unexpected source claim"
  for wrong in [[14, 7, 0, 255], [13, 8, 0, 255], [13, 7, 1, 255], [13, 7, 0, 254],
      [13, 0, 7, 255], [13, 255, 1, 255], [13, 7, 0]] do
    let .error "unexpected input" := check wrong |
      throw "accepted altered preimage"
  let other : Request := {r with request := ⟨8, Bool.false⟩}
  let (otherOut, _) ← subject.entry.run ctx other.env (ledger 19)
  let some otherFields := calleeFields f.opening other.env otherOut | throw "missing other fields"
  let .error "unexpected input" := check otherFields |
    throw "accepted a successful callee with a different request"
  let invalid : Request := {r with answer := ⟨255, Bool.false⟩}
  let .error "circuit constraint failed" := subject.entry.run ctx invalid.env (ledger 19) |
    throw "accepted false reply"

def run (root : System.FilePath) : IO Unit := do
  let (plan, call) ← replay root ``TypedWitness.PairCaller TypedWitness.PairCaller caller
  let (callee, circuit) ← replay root ``TypedWitness.PairCallArguments subject.contract subject.entry
  unless SDKPairArgumentsImpact.matchesPlan callee && SDKPairArgumentsRelation.checked circuit do
    throw (IO.userError "wrong callee plan or circuit")
  IO.ofExcept (checkCaller plan call)
  IO.ofExcept (mutationControls plan call)
  IO.ofExcept sourceControls
  IO.println "PairCaller.forward and PairCallArguments.claim matched fresh production artifacts. Checked source claim inputs and decoded callee alignment, excluding caller proof and settlement."

end Noctium.SDKPairCompositionChecks

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  Noctium.SDKPairCompositionChecks.run dir
