import examples.PrivateClaim
import Noctium.Claim

/- Replay a fixed public fixture through the imported entrypoint. The hash
table covers only this path. Native execution checks the real hash relation. -/
namespace PrivateClaimReplay
open Noctium

private def number (object : Lean.Json) (key : String) : Except String Nat := do
  let some n := (← object.getObjValAs? String key).toNat? | throw "invalid fixture number"
  return n

def run (fixture : Lean.Json) : Except String Lean.Json := do
  let [claim] := PrivateClaim.entrypoints | throw "unexpected operation coverage"
  unless claim.name == "claim" do throw "unexpected entrypoint"
  let values ← fixture.getObjVal? "inputs"
  let hashes ← fixture.getObjVal? "hashTrace"
  let root ← number values "root"
  let campaign ← number values "campaign"
  let nullifier ← number values "suppliedNullifier"
  let secret ← number values "secret"
  let sibling0 ← number values "sibling0"
  let sibling1 ← number values "sibling1"
  let leaf ← number hashes "leaf"
  let node ← number hashes "node"
  let ctx : EvalContext := {
    modulus := Field.modulus
    poseidon2 := fun tag left right =>
      if tag == 1 && left == secret && right == campaign then .ok leaf
      else if tag == 2 && left == leaf && right == sibling0 then .ok node
      else if tag == 2 && left == sibling1 && right == node then .ok root
      else if tag == 3 && left == secret && right == campaign then .ok nullifier
      else .error "unexpected synthetic hash request"
  }
  let env : EvalEnv := [("root", .native root), ("campaign", .native campaign),
    ("suppliedNullifier", .native nullifier), ("secret", .native secret),
    ("sibling0", .native sibling0), ("sibling1", .native sibling1),
    ("direction0", .bool (← values.getObjValAs? _root_.Bool "direction0")),
    ("direction1", .bool (← values.getObjValAs? _root_.Bool "direction1"))]
  let initial ← Claim.initialState root campaign
  let mut state := initial
  let mut rows := #[]
  for _ in [:2] do
    let result := claim.run ctx env state
    match result with
    | .ok (outputs, after) =>
      unless outputs == [("nullifier", .native nullifier)] do throw "unexpected public output"
      state := after
    | .error message =>
      unless message == "state map key already present" do throw "unexpected rejection"
    let spent := state.maps == [("spent", [(.native nullifier, .bool Bool.true)])]
    unless spent || state == initial do throw "unexpected spent map"
    unless { state with maps := initial.maps } == initial do throw "state frame changed"
    rows := rows.push (Lean.Json.mkObj [("accepted", Lean.toJson result.isOk),
      ("spent", Lean.toJson spent)])
  return .arr rows

end PrivateClaimReplay

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a fixture")
  let fixture ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  IO.println (← IO.ofExcept (PrivateClaimReplay.run fixture)).compress
