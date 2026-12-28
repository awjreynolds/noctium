import Noctium.Compile.Witness
import Noctium.Frontend
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium
open Noctium.Helpers
open Noctium.Types

namespace NestedMaybeInput

private def uint8Wire : Helpers.Wire.Codec := {
  payload := .scalar (.uint 255)
  frameBytes := 1
}

private def innerWire : Helpers.Wire.Codec := Helpers.Wire.maybe
  "NestedMaybeInput.MaybeUInt8" uint8Wire

private def outerWire : Helpers.Wire.Codec := Helpers.Wire.maybe
  "NestedMaybeInput.MaybeMaybeUInt8" innerWire

noctium_witness_circuit echo using outerWire where
  public value : Payload outerWire
  output echoed := value
end

private def compiledEcho := Noctium.Witness.compile echo.__program
  "noctium.witness-circuit.NestedMaybeInput.echo.v1"

#guard match compiledEcho with
  | .ok compiled =>
      compiled.circuit.inputs.map (·.name) == [
        "value.is_some", "value.value.is_some", "value.value.value"] &&
      compiled.circuit.outputs.map (·.name) == [
        "result.is_some", "result.value.is_some", "result.value.value"]
  | .error _ => Bool.false

private def echoContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by nested Maybe input fixture"
}

private def echoInputs (outer inner : Nat) (payload : Nat) : EvalEnv := [
  ("value.is_some", .native outer),
  ("value.value.is_some", .native inner),
  ("value.value.value", .native payload)
]

private def echoMatches (outer inner payload : Nat) : _root_.Bool :=
  match echo.run echoContext (echoInputs outer inner payload) with
  | .ok outputs => outputs == [
      ("result.is_some", .native outer),
      ("result.value.is_some", .native inner),
      ("result.value.value", .native payload)]
  | .error _ => _root_.Bool.false

#guard echoMatches 0 1 255
#guard echoMatches 1 0 255
#guard echoMatches 1 1 0
#guard echoMatches 1 1 255

end NestedMaybeInput

noctium_contract NestedMaybeInput where
  entry echo uses NestedMaybeInput.echo where
    return echoed
  end
end

private def nestedMaybeInputEntry : Entrypoint :=
  (NestedMaybeInput.entrypoints.find? (·.name == "echo")).getD
    {name := "missing", circuit := {name := "missing"}}

#guard (Backend.Impact.lower NestedMaybeInput.state nestedMaybeInputEntry).isOk
#guard (Backend.Zkir.lowerEntrypoint NestedMaybeInput.state nestedMaybeInputEntry).isOk
