import Noctium.Compiler
import Noctium.Frontend
import Noctium.Semantics

open Noctium Noctium.Helpers
open scoped Noctium

private def asymmetricProgram : Program := {
  declarations := [
    {id := ⟨0, 0⟩, name := "subtractAsymmetric",
      parameters := [⟨"left", .uint 255⟩, ⟨"right", .uint 65535⟩],
      result := .scalar (.uint 255),
      body := [.return (some (.call "subtractLeftBound" [.ref "left", .ref "right"]))]},
    {id := ⟨0, 1⟩, name := "subtractLeftBound", declaredPure := Bool.true,
      parameters := [⟨"left", .uint 255⟩, ⟨"right", .uint 65535⟩],
      result := .scalar (.uint 255),
      body := [.return (some (.binary .sub (.ref "left") (.ref "right")))]}]
  exports := [{name := "subtractAsymmetric", target := ⟨0, 0⟩, inputs := [
    {name := "left", ty := .uint 255, visibility := .public},
    {name := "right", ty := .uint 65535, visibility := .public}]}]
}

noctium_helper_circuit asymmetricUintSubtractionCircuit from asymmetricProgram entry "subtractAsymmetric"

noctium_contract AsymmetricUintSubtraction where
  entry subtractAsymmetric uses asymmetricUintSubtractionCircuit where
    return difference : UInt 8 := result
  end
end

private def ctx : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "this fixture does not hash"
}

#guard asymmetricUintSubtractionCircuit.inputs.map (·.name) == ["left", "right"]
#guard asymmetricUintSubtractionCircuit.outputs.map (·.ty) == [.uint 255]
#guard match asymmetricUintSubtractionCircuit.run ctx [
    ("left", .uint 255 255), ("right", .uint 65535 0)] with
  | .ok [("result", .uint 255 255)] => Bool.true
  | _ => Bool.false
#guard match asymmetricUintSubtractionCircuit.run ctx [
    ("left", .uint 255 255), ("right", .uint 65535 255)] with
  | .ok [("result", .uint 255 0)] => Bool.true
  | _ => Bool.false
#guard match asymmetricUintSubtractionCircuit.run ctx [
    ("left", .uint 255 255), ("right", .uint 65535 256)] with
  | .error "unsigned subtraction underflow" => Bool.true
  | _ => Bool.false

private def narrowResultProgram : Program :=
  match asymmetricProgram.declarations with
  | wrapper :: helper :: rest =>
      {asymmetricProgram with declarations :=
        wrapper :: {helper with result := .scalar (.uint 254)} :: rest}
  | _ => asymmetricProgram

#guard match (Helpers.compile narrowResultProgram "subtractAsymmetric") with
  | .error message => message.message == "helper return type mismatch"
  | .ok _ => _root_.Bool.false
