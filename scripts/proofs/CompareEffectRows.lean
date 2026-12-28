import proofs.ConfidentialTokenNativeSteps

open Noctium Noctium.Verification.NativeRelation OpenZeppelinPort.ConfidentialTokenNative
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness)

private def ctx : EvalContext where
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"

private def rowAccepts (v : Nat) (rows : Array Lean.Json) : Except String _root_.Bool := do
  let mut wires := []
  let w : Witness := ⟨fun _ => scalar v, fun _ => (0,0), fun _ => ⟨0, by decide⟩, fun _ => []⟩
  for raw in rows do
    let (step, next) ← decodeStep wires raw
    wires := next
    match step with
    | .base (.shared (.scalar (.bits a n))) =>
      let ok : Decidable (Holds ctx (fun _ => zero) w (instr (.bits a n)) ∧
          Tested w (instr (.bits a n))) := inferInstanceAs (Decidable ((a.read w.native).val < 2^n ∧ True))
      return @decide _ ok
    | .base (.shared (.scalar (.input ..))) | .base (.shared (.scalarFromNative ..)) => pure ()
    | _ => throw "unexpected row"
  throw "missing constraint"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected row corpus")
  let lines ← IO.FS.lines path
  let mut passed := 0
  for line in lines do
    let [value, raw, expected] := line.splitOn "\t" | throw (IO.userError "bad row case")
    let rows ← IO.ofExcept ((Lean.Json.parse raw).bind Lean.Json.getArr?)
    let result := rowAccepts value.toNat! rows
    let accepted := result.toOption.getD _root_.Bool.false
    if toString accepted != expected then throw (IO.userError s!"{line} Lean={repr result}")
    if accepted then passed := passed + 1
  unless passed > 0 && passed < lines.size do throw (IO.userError "missing row outcomes")
  IO.println s!"ZKIR accepted {passed}, refused {lines.size - passed}, differences 0"
