import Noctium.IR.Expression
import Std.Data.TreeMap
import Std.Data.TreeSet

namespace Noctium.Backend.KeyGeneration

open Lean

private structure State where
  curves : Std.TreeMap String Foreign.Curve := {}
  products : Std.TreeSet String := {}
  negated : Std.TreeSet String := {}
  coordinates : Std.TreeSet String := {}
  constants : Std.TreeSet String := {}

private def nameField? (instruction : Json) (field : String) : Option String :=
  (instruction.getObjValAs? String field).toOption

private def namesField (instruction : Json) (field : String) : List String :=
  (instruction.getObjValAs? (List String) field).toOption.getD []

private def operands (instruction : Json) : List String :=
  ["a", "b", "scalar", "point"].filterMap (nameField? instruction) ++
    namesField instruction "inputs"

private def curveOf? (state : State) (value : Json) : Option Foreign.Curve :=
  match nameField? value "type" with
  | some type => (Foreign.kinds.find? (·.nativeName == type)).map (·.curve)
  | none => (operands value).findSome? (state.curves[·]?)

private def refusal (curve : Foreign.Curve) (use : String) : String :=
  s!"Midnight's ZKIR 4.0.0-rc.2 cannot make a key for this circuit: it {use} of a {curve.name} \
    point that comes from curveMul or curveMulGenerator. The program is valid, but ZKIR key \
    generation stops on this pattern: https://github.com/midnightntwrk/midnight-zk/issues/757"

private def refusal? (state : State) (opcode : String) (curve : Foreign.Curve)
    (values : List String) : Option String :=
  if opcode == "inv" && values.any state.coordinates.contains then
    some (refusal curve "takes the inverse of a coordinate")
  else if opcode == "from_coordinates" && values.any state.coordinates.contains &&
      values.all fun value =>
        state.coordinates.contains value || state.constants.contains value then
    some (refusal curve "builds a point from a coordinate")
  else none

private def zeroCoordinates (curve : Foreign.Curve) (negated : Bool) (outputs : List String) :
    List String :=
  match curve, negated with
  | .curve25519, true => []
  | .curve25519, false | _, true => outputs.take 1
  | _, false => outputs

private def record (state : State) (opcode : String) (curve : Foreign.Curve)
    (values outputs : List String) : State :=
  let state := {state with curves := outputs.foldl (·.insert · curve) state.curves}
  let product := {state with products := state.products.insertMany outputs}
  let zero := fun names => {state with coordinates := state.coordinates.insertMany names}
  let allProducts := !values.isEmpty && values.all state.products.contains
  let allZero := !values.isEmpty && values.all state.coordinates.contains
  match opcode with
  | "load_constant" => {state with constants := state.constants.insertMany outputs}
  | "ec_mul" | "ec_mul_generator" => product
  | "add" => if allProducts then product else state
  | "neg" =>
    if allProducts then {product with negated := state.negated.insertMany outputs} else state
  | "into_coordinates" =>
    let negated := values.any state.negated.contains
    if allProducts then zero (zeroCoordinates curve negated outputs) else state
  | "mul" => if allZero then zero outputs else state
  | _ => state

def refusalReason? (relation : Json) : Option String := do
  let instructions ← (relation.getObjValAs? (Array Json) "instructions").toOption
  let mut state : State := {}
  for instruction in instructions do
    let some curve := curveOf? state instruction | continue
    let some opcode := nameField? instruction "op" | continue
    let values := operands instruction
    if let some reason := refusal? state opcode curve values then return reason
    let outputs := (nameField? instruction "output").toList ++ namesField instruction "outputs"
    state := record state opcode curve values outputs
  none

end Noctium.Backend.KeyGeneration
