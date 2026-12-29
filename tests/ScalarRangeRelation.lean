import Noctium.Verification.NativeRelationJson

namespace ScalarRangeRelationTests

open Lean
open Noctium.Verification.NativeRelation
open Noctium.Verification.NativeRelationJson

private def nativeType : Json := toJson ("Scalar<BLS12-381>" : String)

private def instruction (opcode : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("op", toJson opcode) :: fields)

private def root (instructions : List Json) : Json := Json.mkObj [
  ("version", Json.mkObj [("major", toJson (4 : Nat)), ("minor", toJson (0 : Nat))]),
  ("inputs", Json.arr #[]), ("outputs", Json.arr #[nativeType]),
  ("do_communications_commitment", toJson false), ("instructions", toJson instructions)]

private def rangeFixture : Json := root [
  instruction "constrain_bits" [("val", toJson ("%input_value" : String)), ("bits", toJson (8 : Nat))],
  instruction "less_than" [("a", toJson ("%input_value" : String)),
    ("b", toJson ("0x0a" : String)), ("bits", toJson (8 : Nat)),
    ("output", toJson ("%v0" : String))],
  instruction "output" [("vals", toJson (["%v0"] : List String))]]

#guard match Noctium.Verification.NativeRelationJson.decode rangeFixture with
  | .ok program => match program.instructions with
    | [.bits (.reference value) 8, .lessThan (.reference left) (.immediate bound) 8 output,
       .output [.reference returned]] =>
      value == "%input_value" && left == value && bound.val == 10 &&
      output == "%v0" && returned == output &&
      (Noctium.Verification.NativeRelationJson.encode program).compress == rangeFixture.compress
    | _ => false
  | .error _ => false

#guard match Noctium.Verification.NativeRelationJson.decode (root [
    instruction "constrain_bits" [("val", toJson ("%v0" : String)), ("bits", toJson (0 : Nat))]]) with
  | .error message => message == "unsupported native bit width"
  | .ok _ => false

#guard match Noctium.Verification.NativeRelationJson.decode (root [
    instruction "less_than" [("a", toJson ("%a" : String)), ("b", toJson ("%b" : String)),
      ("bits", toJson (Noctium.ScalarPolicy.maxBits + 1)), ("output", toJson ("%v0" : String))]]) with
  | .error message => message == "unsupported native bit width"
  | .ok _ => false

example (hash : Hash) (witness : Assignment) (value : Operand) (width : Nat)
    (holds : Instruction.Holds hash witness (.bits value width)) :
    (value.read witness).val ≤ 2 ^ width - 1 :=
  range_constraint_bound hash witness value width holds

example (hash : Hash) (witness : Assignment) (a b : Operand) (width : Nat)
    (result : String)
    (holds : Instruction.Holds hash witness (.lessThan a b width result)) :
    witness result = bit (decide ((a.read witness).val < (b.read witness).val)) :=
  less_than_sound hash witness a b width result holds

/-- The circuit of a one-bit comparison bounds both operands to four bits. -/
example (hash : Hash) (witness : Assignment) (destination : String) :
    ¬Instruction.Holds hash witness
      (.lessThan (.immediate (scalar 16)) (.immediate (scalar 0)) 1 destination) :=
  fun holds => absurd holds.1.1 (Nat.lt_irrefl _)

/-- Without a range row, the circuit of a three-bit comparison fixes the result for 8 and 9. -/
example (hash : Hash) (witness : Assignment) (destination : String) :
    Instruction.Holds hash witness
      (.lessThan (.immediate (scalar 8)) (.immediate (scalar 9)) 3 destination) ↔
      witness destination = one :=
  ⟨fun holds => holds.2, fun result =>
    ⟨⟨show (8 : Nat) < 16 by decide, show (9 : Nat) < 16 by decide⟩, result⟩⟩

example (hash : Hash) (witness : Assignment) (destination : String)
    (result : witness destination = zero) :
    ¬Instruction.Holds hash witness
      (.lessThan (.immediate (scalar 8)) (.immediate (scalar 9)) 3 destination) :=
  fun holds => zero_ne_one (result.symm.trans holds.2)

end ScalarRangeRelationTests
