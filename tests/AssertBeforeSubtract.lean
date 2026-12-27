import Noctium.Frontend
import Noctium.Semantics

open Noctium
open scoped Noctium

noctium_circuit checkedSubtract where
  public permitted : Bool
  public left : UInt 8
  public right : UInt 8
  output difference : UInt 8 := assert(permitted, "permitted must hold", sub(left, right))
end

noctium_contract AssertBeforeSubtract where
  entry checkedSubtract uses checkedSubtract where
    return result : UInt 8 := difference
  end
end

private def ctx : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "this fixture does not hash"
}

#guard match checkedSubtract.run ctx [
    ("permitted", .bool Bool.true), ("left", .uint 255 9), ("right", .uint 255 4)] with
  | .ok [("difference", .uint 255 5)] => Bool.true
  | _ => Bool.false
#guard match checkedSubtract.run ctx [
    ("permitted", .bool Bool.true), ("left", .uint 255 4), ("right", .uint 255 4)] with
  | .ok [("difference", .uint 255 0)] => Bool.true
  | _ => Bool.false
#guard match checkedSubtract.run ctx [
    ("permitted", .bool Bool.false), ("left", .uint 255 4), ("right", .uint 255 9)] with
  | .error "helper assertion failed" => Bool.true
  | _ => Bool.false
#guard match checkedSubtract.run ctx [
    ("permitted", .bool Bool.true), ("left", .uint 255 4), ("right", .uint 255 9)] with
  | .error "unsigned subtraction underflow" => Bool.true
  | _ => Bool.false
