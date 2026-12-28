import proofs.BoundedScalarsOperation

namespace Noctium.BoundedScalarsCost

open Lean Backend Verification NativeRelation NativeRelationJson
open BoundedScalarsRelation (program)
open BoundedScalarsIdentity (fileBytes)
open ScalarCellZkirByteBinding (decodeScalarCallBytes)

abbrev FileBytes := ArtifactBytes.Bytes

def check (plan base : FileBytes) : _root_.Bool :=
  BoundedScalarsIdentity.check program BoundedScalarsImpact.referencePlan plan base

run_cmd do
  for root in [``BoundedScalarsIdentity.check_sound, ``BoundedScalarsOperation.soundness,
      ``BoundedScalarsOperation.completeness] do
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"


/-- Keep the native JSON schema valid in both mutations. Remove the assertion
of sum equality, or replace the final storage operand by the old total. -/
private def mutants (input : FileBytes) : Except String (List FileBytes) := do
  let json ← ArtifactBytes.parse input
  let fields ← json.getObj?
  let rows ← Native.arrayField json "instructions"
  let some assertion := rows[19]? | throw "missing sum assertion"
  let some writeRow := rows[32]? | throw "missing storage group"
  unless (← assertion.getObjValAs? String "cond") == "%v6" &&
      (← assertion.getObjValAs? String "op") == "assert" do
    throw "sum assertion changed"
  let payload ← Native.arrayField writeRow "inputs"
  unless payload[4]? == some (.str "%input_expected") &&
      (← writeRow.getObjValAs? String "op") == "impact" do
    throw "storage binding changed"
  let altered := Json.obj ((← writeRow.getObj?).insert "inputs"
    (.arr (payload.set! 4 (.str "%input_old"))))
  let encodeRows := fun rs => fileBytes (Json.obj (fields.insert "instructions" (.arr rs))).pretty
  let original ← decodeScalarCallBytes input
  let removed := encodeRows (rows.eraseIdx! 19)
  let rebound := encodeRows (rows.set! 32 altered)
  let diagnose : ScalarCall → Except String Unit := fun (changed : ScalarCall) => do
    let before := original.body.instructions
    let after := changed.body.instructions
    if after = before.eraseIdx 19 then throw "missing sum assertion"
    if after[32]? ≠ before[32]? && after.eraseIdx 32 = before.eraseIdx 32 then
      throw "changed storage binding"
    pure ()
  for (variant, reason) in [(removed, "missing sum assertion"), (rebound, "changed storage binding")] do
    let changed ← decodeScalarCallBytes variant
    let .error message := diagnose changed | throw "unchanged scalar relation"
    unless message == reason do throw message
  pure [removed, rebound]

def replay (before : System.FilePath) : IO Unit := do
  let bytes := fun (dir : System.FilePath) (suffix : String) => do
    pure (← IO.FS.readBinFile (dir / ("BoundedScalars.apply." ++ suffix))).data.toList
  let plan ← bytes before "impact.json"
  let base ← bytes before "zkir"
  unless check plan base do throw (IO.userError "default artifact certificate failed")
  for bad in ← IO.ofExcept (mutants base) do
    if check plan bad then throw (IO.userError "accepted altered default relation")
  IO.println "BoundedScalars.apply matched the default certificate and rejected both mutations."

end Noctium.BoundedScalarsCost

def main (args : List String) : IO Unit := do
  let [before] := args | throw (IO.userError "expected default directory")
  Noctium.BoundedScalarsCost.replay before
