import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_uint_type Amount := UInt 8

noctium_witness_circuit sameAmount where
  public left : Amount
  public right : Amount
  output equal : Bool := disclose(eq(left, right))
end

private def equalityContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by nominal equality"
}

#guard match sameAmount.run equalityContext [("left", .uint 255 0), ("right", .uint 255 0)] with
  | .ok [("equal", .bool Bool.true)] => Bool.true
  | _ => Bool.false

#guard match sameAmount.run equalityContext [("left", .uint 255 0), ("right", .uint 255 255)] with
  | .ok [("equal", .bool Bool.false)] => Bool.true
  | _ => Bool.false

#guard match sameAmount.run equalityContext [("left", .uint 255 255), ("right", .uint 255 255)] with
  | .ok [("equal", .bool Bool.true)] => Bool.true
  | _ => Bool.false

noctium_contract NominalUIntEquality where
  entry compare uses sameAmount where
    return result : Bool := equal
  end
end
