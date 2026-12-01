import Noctium.Frontend

open scoped Noctium
open Noctium
open Noctium.Helpers

namespace NestedEitherReturn

private def uint8Wire : Wire.Codec := {
  payload := .scalar (.uint 255)
  frameBytes := 1
}

private def maybeWire : Wire.Codec :=
  Wire.maybe "NestedEitherReturn.MaybeUInt8" uint8Wire

private def memoWire : Wire.Codec := {
  payload := .bytes 4
  frameBytes := 4
}

private def eitherWire : Wire.Codec :=
  Wire.either "NestedEitherReturn.MaybeOrBytes" maybeWire memoWire

noctium_witness_circuit choose using maybeWire, memoWire, eitherWire where
  public isLeft : Bool
  public isSome : Bool
  public value : UInt 8
  public memo : Bytes 4
  let maybeValue := record(Payload maybeWire, {
    is_some := isSome,
    value := if isSome then value else default(UInt 8)
  })
  output selected := if isLeft then
    left(Payload eitherWire, maybeValue)
  else right(Payload eitherWire, memo)
end

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by nested Either fixture"
}

private def inputs (isLeft isSome : Nat) : List (String × Value) := [
  ("isLeft", .bool (isLeft != 0)), ("isSome", .bool (isSome != 0)),
  ("value", .uint 255 255), ("memo", .bytes 4 [1, 2, 3, 4])
]

#guard (choose.run context (inputs 1 0)).toOption == some [
  ("result.is_left", .native 1),
  ("result.left.is_some", .native 0),
  ("result.left.value", .native 0),
  ("result.right.0", .native 0), ("result.right.1", .native 0),
  ("result.right.2", .native 0), ("result.right.3", .native 0)
]

#guard (choose.run context (inputs 1 1)).toOption == some [
  ("result.is_left", .native 1),
  ("result.left.is_some", .native 1),
  ("result.left.value", .native 255),
  ("result.right.0", .native 0), ("result.right.1", .native 0),
  ("result.right.2", .native 0), ("result.right.3", .native 0)
]

#guard (choose.run context (inputs 0 1)).toOption == some [
  ("result.is_left", .native 0),
  ("result.left.is_some", .native 0),
  ("result.left.value", .native 0),
  ("result.right.0", .native 1), ("result.right.1", .native 2),
  ("result.right.2", .native 3), ("result.right.3", .native 4)
]

noctium_contract Codec where
  entry choose uses choose where
    return selected
  end
end

end NestedEitherReturn
