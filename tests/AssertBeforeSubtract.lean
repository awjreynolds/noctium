import Noctium.Frontend
import Noctium.Semantics

open Noctium
open scoped Noctium

noctium_circuit checkedSubtract where
  public permitted : Bool
  public left : UInt 8
  public right : UInt 8
  output difference : UInt 8 := assert(permitted, "permitted must hold", left - right)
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

noctium_circuit infixArithmetic where
  public eq : UInt 8
  public sub : UInt 8
  public c : UInt 8
  output chained : UInt 8 := eq - sub - c
  output grouped : UInt 8 := eq - (sub - c)
  output matchesValue : Bool := eq - cast(UInt 8, sub) == c
  output matchesFlag : Bool := eq != sub
end

#guard match infixArithmetic.run ctx [
    ("eq", .uint 255 9), ("sub", .uint 255 6), ("c", .uint 255 3)] with
  | .ok [("chained", .uint 255 0), ("grouped", .uint 255 6),
      ("matchesValue", .bool Bool.true), ("matchesFlag", .bool Bool.true)] => Bool.true
  | _ => Bool.false

open Lean in
run_meta do
  for (source, reason) in [("a == b == c", "end of input"), ("a != b != c", "end of input"),
      ("a != b == c", "end of input"), ("a == b != c", "end of input"), ("a - -1", "expected identifier"),
      ("-1", "expected identifier"), ("a == b < c", "end of input")] do
    match Parser.runParserCategory (← getEnv) `nlexpr source with
    | .error message => unless message.contains reason do throwError "{source}: {message}"
    | .ok _ => throwError "unexpectedly parsed {source}"

open Lean in
run_meta do
  let env ← getEnv
  let parse : String → MetaM Syntax := fun text => Lean.ofExcept (Parser.runParserCategory env `nlexpr text)
  let difference ← parse "a - b"
  let some (.arithmetic .sub left right) := Surface.readNumber id ⟨difference⟩
    | throwError "expected subtraction"
  unless left.raw[0].getId == `a && right.raw[0].getId == `b do
    throwError "wrong subtraction operands"
  let comparison ← parse "a - b == c"
  unless comparison.isOfKind ``infixEquality && comparison[0].isOfKind ``infixSubtraction do
    throwError "subtraction must bind before equality"
  unless Surface.sourceText (← parse "a - (b - c)") == "a - (b - c)" do
    throwError "printed subtraction lost its grouping"
  let ordinary ← parse "other(a, b)"
  for name in ["eq", "sub"] do
    unless (← parse s!"{name}(a, b)").isOfKind ordinary.getKind do
      throwError "{name} must parse as an ordinary call"
