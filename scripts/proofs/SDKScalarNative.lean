import proofs.SDKScalarImpact

namespace Noctium.SDKScalarNative

open Lean Verification

run_cmd do
  for root in [``SDKScalarRelation.sound, ``SDKScalarRelation.complete,
      ``SDKScalarRelation.decoded_iff, ``SDKScalarImpact.accepted_iff] do
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def replace (obj : Json) (key : String) (value : Json) : Except String Json := do
  discard (obj.getObjVal? key)
  pure (.obj ((← obj.getObj?).insert key value))

private def check (call plan : Json) : Except String Unit := do
  unless SDKScalarRelation.checked call do throw "unexpected ScalarWitness relation"
  NativeRelationJson.refuseLayouts SDKScalarImpact.matchesPlan plan
  for (key, value) in [("contractName", json% "TypedWitness.PairWitness"), ("entrypoint", json% "forward")] do
    if SDKScalarImpact.matchesPlan (← replace plan key value) then
      throw s!"accepted a ScalarWitness plan with another {key}"
  let rows ← call.getObjValAs? (Array Json) "instructions"
  let some lastAssert := rows[23]? | throw "missing assertion"
  unless (← lastAssert.getObjValAs? String "op") == "assert" do throw "wrong assertion index"
  let changedRows := fun rs => replace call "instructions" (.arr rs)
  if SDKScalarRelation.checked (← changedRows (rows.eraseIdx! 23)) then
    throw "accepted missing second lookup assertion"
  let some byteRow := rows[1]? | throw "missing range constraint"
  unless (← byteRow.getObjValAs? Nat "bits") == 8 do throw "wrong range constraint index"
  if SDKScalarRelation.checked (← changedRows (rows.eraseIdx! 1)) then
    throw "accepted a public input without its 8-bit constraint"
  for (index, key, value) in [(3, "bits", json% 9), (22, "a", json% "%input_$helper9"),
      (24, "guard", json% "0x00"), (27, "guard", json% "0x0")] do
    let some row := rows[index]? | throw "missing instruction"
    let changed ← replace row key value
    if SDKScalarRelation.checked (← changedRows (rows.set! index changed)) then
      throw s!"accepted changed relation row {index}"
  let ops ← plan.getObjValAs? (Array Json) "operations"
  let some storageRow := ops[3]? | throw "missing write"
  let altered ← replace storageRow "expression" (json% {"tag":"constant","value":"0"})
  for replacement in [ops.set! 3 altered, ops.swapIfInBounds 0 1] do
    if SDKScalarImpact.matchesPlan (← replace plan "operations" (.arr replacement)) then
      throw "accepted changed storage or public operand order"

def replay (dir : System.FilePath) : IO Unit := do
  let loadFile := fun (suffix : String) => do
    let bytes ← IO.FS.readFile (dir / ("TypedWitness.ScalarWitness.claim." ++ suffix))
    IO.ofExcept (Json.parse bytes)
  IO.ofExcept (check (← loadFile "zkir") (← loadFile "impact.json"))
  IO.println "ScalarWitness.claim matched 30 instructions and 5 Impact operations. Rejected 14 changes."

end Noctium.SDKScalarNative

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected SDK artifact directory")
  Noctium.SDKScalarNative.replay root
