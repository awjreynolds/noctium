import Noctium.Backend.Zkir
import Noctium.NativeExpression

open Lean Noctium Noctium.Backend

private def a : Expr .native := .ref "a"
private def b : Expr .native := .ref "b"
private def c : Expr .native := .ref "c"

private def fixture : Circuit := {
  name := "rawPoseidonContinuation"
  inputs := [
    {name := "a", ty := .native, visibility := .«public»},
    {name := "b", ty := .native, visibility := .«public»},
    {name := "c", ty := .native, visibility := .«public»}]
  outputs := [
    {name := "lane0", ty := .native,
      value := .poseidonPermutationLane ⟨0, by decide⟩ a b c},
    {name := "lane1", ty := .native,
      value := .poseidonPermutationLane ⟨1, by decide⟩ a b c},
    {name := "lane2", ty := .native,
      value := .poseidonPermutationLane ⟨2, by decide⟩ a b c}]
}

private def replaceField (source : Json) (name : String) (value : Json) : Json := Id.run do
  let .ok fields := source.getObj? | return .null
  return Json.mkObj (fields.toList.map fun (key, old) =>
    (key, if key == name then value else old))

private def replacePermutation (source : Json) (update : Json → Json) : Json := Id.run do
  let .ok instructions := source.getObjValAs? (Array Json) "instructions" | return .null
  return replaceField source "instructions" <| Json.arr <|
    instructions.map fun instruction =>
      if Native.opcode instruction == "poseidon_permutation_v1" then update instruction
      else instruction

def main : IO Unit := do
  let host := NativeExpression.toJson
    (Expr.poseidonPermutationLane ⟨1, by decide⟩ a b c)
  unless (host.getObjValAs? String "tag").toOption == some "poseidonPermutationV1Lane" &&
      (host.getObjValAs? Nat "lane").toOption == some 1 &&
      ((host.getObjValAs? (Array Json) "inputs").toOption.map Array.size) == some 3 do
    throw (IO.userError "raw permutation host expression encoding changed")
  if (Zkir.lowerCircuit fixture).isOk then
    throw (IO.userError "legacy IR 3.2 accepted the raw permutation")
  let program ← match Zkir.lowerCircuitContinuation fixture with
    | .ok value => pure value
    | .error diagnostic => throw (IO.userError diagnostic.message)
  let expected ← match Native.expectedCircuitWithCapabilities Capabilities.continuation330 fixture with
    | .ok value => pure value
    | .error diagnostic => throw (IO.userError diagnostic.message)
  let .ok version := program.getObjVal? "version"
    | throw (IO.userError "continuation relation lacks a version")
  unless (version.getObjValAs? Nat "minor").toOption == some 3 do
    throw (IO.userError "continuation relation did not emit IR minor 3")
  let .ok instructions := program.getObjValAs? (Array Json) "instructions"
    | throw (IO.userError "continuation relation lacks instructions")
  let permutations := instructions.filter (Native.opcode · == "poseidon_permutation_v1")
  unless permutations.size == 1 do
    throw (IO.userError "three lane projections did not share one permutation")
  let instruction := permutations[0]!
  unless (instruction.getObjValAs? (Array String) "inputs").toOption ==
      some #["%input_a", "%input_b", "%input_c"] do
    throw (IO.userError "permutation input order differs from source")
  let some outputs := (instruction.getObjValAs? (Array String) "outputs").toOption
    | throw (IO.userError "permutation lacks outputs")
  unless outputs.size == 3 && outputs.toList.eraseDups.length == 3 do
    throw (IO.userError "permutation outputs are not three distinct lanes")
  let version2 := replaceField version "minor" (toJson (2 : Nat))
  if (Native.validate expected (replaceField program "version" version2)).isOk then
    throw (IO.userError "IR 3.2 admitted the raw permutation")
  let missing := replacePermutation program fun item =>
    replaceField item "outputs" (toJson (outputs.extract 0 2))
  if (Native.validate expected missing).isOk then
    throw (IO.userError "two-output permutation passed producer validation")
  let shortInputs := replacePermutation program fun item =>
    replaceField item "inputs" (toJson #["%input_a", "%input_b"])
  if (Native.validate expected shortInputs).isOk then
    throw (IO.userError "two-input permutation passed producer validation")
  let duplicate := replacePermutation program fun item =>
    replaceField item "outputs" (toJson #[outputs[0]!, outputs[0]!, outputs[2]!])
  if (Native.validate expected duplicate).isOk then
    throw (IO.userError "duplicate permutation lane passed producer validation")
  let swapped := replacePermutation program fun item =>
    replaceField item "outputs" (toJson #[outputs[1]!, outputs[0]!, outputs[2]!])
  if (Native.validate expected swapped).isOk then
    throw (IO.userError "swapped permutation lanes passed source-return validation")
