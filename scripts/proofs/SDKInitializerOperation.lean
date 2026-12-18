import proofs.SDKInitializerOperation
import proofs.SDKConstructorInspectImpact
import Noctium.Compiler

namespace Noctium.SDKInitializerChecks

open Lean Verification NativeRelation SDKInitializerRelation SDKInitializerVerification
open SDKConstructorInspectVerification (subject)
open SDKConstructorInspectImpact (embed initial)

run_cmd do
  let env ← getEnv
  for root in [``decode_checked, ``readSeed_iff, ``initialize_iff, ``malformed, ``slots_match,
      ``soundness, ``completeness, ``overflow_rejected] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing initializer theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

/-- The native initializer supplies exactly the two slots read by inspect. -/
example (raw : Json) (ok : checked raw = Bool.true) (n : Fin 65536) :
    initializeState raw (arguments n.val) = some (initial (embed n) Bool.false) := by
  have same : scalar n.val = embed n := Fin.ext (scalar_no_wrap _ (embed n).isLt)
  apply (initialize_iff raw ok _ _).mpr
  refine ⟨n, rfl, ?_⟩
  unfold slots
  rw [same]
  rfl

private def production : Except String ByteArray := do
  let contract := subject.contract
  let ep := Passes.pruneEntrypoint subject.entry
  let (carrier, call) ← (Backend.Zkir.lowerPrunedEntrypoint contract.state ep .rangeAndAssertions).mapError
    (·.message)
  let raw ← Compiler.nativePlanJsonChecked TargetProfile.selected321 ``ConstructorPreflight
    contract.state contract.constructor ep carrier Bool.false [] (some call)
  pure (raw.compress ++ "\n").toUTF8

private def checkArguments (raw : Json) : Except String Nat := do
  for seed in ([0, 19, 65535] : List (Fin 65536)) do
    unless initializeState raw (arguments seed.val) == some (slots seed) do
      throw "wrong initial slots"
  let malformedMaps : List Arguments := [
    [], [("initialAmount", .str "19")], [("seedValue", .str "19"), ("spent", .bool Bool.false)],
    [("seedValue", .str "19"), ("seedValue", .str "20")]]
  let values : List Json := [
    .null, .bool Bool.true, json% 19, json% [], json% {}, .str "", .str "-1", .str "+1",
    .str "01", .str " 19", .str "19 ", .str "19.0", .str "1e1", .str "0xff", .str "65536",
    .str "999999999999999999999999999999999999999999999999999999999999999999999999999999"]
  let rejected := malformedMaps ++ values.map (fun value => [("seedValue", value)])
  for args in rejected do
    if (initializeState raw args).isSome then throw "accepted malformed initializer arguments"
  pure rejected.length

private def checkPlan (raw : Json) : Except String Nat := do
  unless checked raw do throw "initializer plan identity mismatch"
  let ctor ← raw.getObjVal? "constructor"
  let params ← ctor.getObjValAs? (Array Json) "parameters"
  let inits ← ctor.getObjValAs? (Array Json) "initializers"
  let state ← raw.getObjValAs? (Array Json) "state"
  let replace := fun key value => raw.setObjVal! "constructor" (ctor.setObjVal! key value)
  let parameter := fun key value =>
    replace "parameters" (.arr #[params[0]!.setObjVal! key value])
  let updateInit := fun (i : Nat) key value =>
    replace "initializers" (.arr (inits.set! i (inits[i]!.setObjVal! key value)))
  let updateState := fun (i : Nat) key value =>
    raw.setObjVal! "state" (.arr (state.set! i (state[i]!.setObjVal! key value)))
  let mutations := [
    raw.setObjVal! "contractName" (.str "OtherContract"),
    raw.setObjVal! "entrypoint" (.str "constructor"),
    raw.setObjVal! "nativeCircuitFile" (.str "ConstructorPreflight.constructor.zkir"),
    raw.setObjVal! "target" (.str "midnight-ledger-8"),
    raw.setObjVal! "targetProfile" (json% {}),
    raw.setObjVal! "schemaVersion" (json% 2),
    raw.setObjVal! "constructor" .null,
    raw.setObjVal! "state" (.arr (state.swapIfInBounds 0 1)),
    raw.setObjVal! "state" (.arr (state.push state[0]!)),
    updateState 0 "sealed" (.bool Bool.false),
    updateState 1 "sealed" (.bool Bool.true),
    updateState 0 "kind" (json% {"cell":"UIntRange<65537>"}),
    updateState 1 "name" (.str "initialAmount"),
    replace "parameters" (json% []),
    replace "parameters" (.arr (params.push params[0]!)),
    parameter "name" (.str "wrong"),
    parameter "type" (.str "Native"),
    replace "witness" (json% {}),
    replace "actions" (json% []),
    replace "initializers" (.arr (inits.swapIfInBounds 0 1)),
    replace "initializers" (.arr (inits.eraseIdx! 1)),
    updateInit 0 "state" (.str "spent"),
    updateInit 1 "type" (.str "Native"),
    updateInit 0 "value" (json% {"kind":"scalarExpression","expression":{"tag":"reference","name":"wrong"}}),
    updateInit 1 "value" (json% {"kind":"scalarExpression","expression":{"tag":"bool","value":true}}),
    updateInit 1 "value" (json% {"kind":"scalarExpression","expression":{"tag":"bool","value":false,"extra":1}})]
  for changed in mutations do
    if checked changed then throw "initializer checker accepted a changed plan"
  pure mutations.length

def replay (root : System.FilePath) : IO Unit := do
  let bytes ← IO.FS.readBinFile (root / "ConstructorPreflight.inspect.impact.json")
  unless bytes == (← IO.ofExcept production) do throw (IO.userError "initializer carrier differs from production")
  let raw ← IO.ofExcept (Json.parse (String.fromUTF8! bytes))
  let plans ← IO.ofExcept (checkPlan raw)
  let args ← IO.ofExcept (checkArguments raw)
  IO.println s!"ConstructorPreflight.constructor matched production bytes and both initial slots for 3 seeds. Rejected {plans} plan mutations and {args} argument cases."

end Noctium.SDKInitializerChecks

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected constructor fixture directory")
  Noctium.SDKInitializerChecks.replay dir
