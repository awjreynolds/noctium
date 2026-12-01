import Noctium.Frontend
import Noctium.Semantics

open Noctium
open scoped Noctium

noctium_circuit unusedUintSubtraction where
  private left : UInt 8
  private right : UInt 8
  let ignored : UInt 8 := sub(left, right)
  output fixed : UInt 8 := disclose(uint(7))
end

noctium_witness_circuit guardedUnusedUintSubtraction where
  private left : UInt 8
  private right : UInt 8
  public enabled : Bool
  if enabled then
    let ignored : UInt 8 := sub(left, right)
  end
  output fixed : UInt 8 := disclose(uint(7))
end

noctium_contract UnusedUintSubtraction where
  entry discard uses unusedUintSubtraction where
    return result : UInt 8 := fixed
  end
  entry guarded uses guardedUnusedUintSubtraction where
    return result : UInt 8 := fixed
  end
end

private def ctx : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "this fixture does not hash"
}

#guard match unusedUintSubtraction.run ctx [
    ("left", .uint 255 0), ("right", .uint 255 0)] with
  | .ok [("fixed", .uint 255 7)] => Bool.true | _ => Bool.false
#guard match unusedUintSubtraction.run ctx [
    ("left", .uint 255 255), ("right", .uint 255 0)] with
  | .ok [("fixed", .uint 255 7)] => Bool.true | _ => Bool.false
#guard match unusedUintSubtraction.run ctx [
    ("left", .uint 255 3), ("right", .uint 255 5)] with
  | .error "unsigned subtraction underflow" => Bool.true | _ => Bool.false
#guard match guardedUnusedUintSubtraction.run ctx [
    ("left", .uint 255 3), ("right", .uint 255 5), ("enabled", .bool Bool.false)] with
  | .ok [("fixed", .uint 255 7)] => Bool.true | _ => Bool.false
#guard match guardedUnusedUintSubtraction.run ctx [
    ("left", .uint 255 3), ("right", .uint 255 5), ("enabled", .bool Bool.true)] with
  | .error "unsigned subtraction underflow" => Bool.true | _ => Bool.false
