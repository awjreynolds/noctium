import Noctium.Verification.ReuseEvaluator

/-! Reused byte leaves in compiled programs, and an evaluator that meets the
premises of their theorems. -/
namespace ReuseLeavesTests

open Lean Noctium Noctium.Backend Noctium.Verification ReuseSemantics ReuseLeaves

private def count (op : String) (outputs : List Output) : Option Nat := do
  let program ← (Zkir.lowerCircuit {
    name := "leaves", outputs
    inputs := [{name := "raw", ty := .bytes 40, visibility := .public},
      {name := "byte", ty := .uint 255, visibility := .public},
      {name := "wide", ty := .uint 256, visibility := .public}]}).toOption
  let rows ← (Native.arrayField program "instructions").toOption
  return (rows.toList.filterMap opcode).countP (· == op)

private def out {ty : Ty} (name : String) (value : Expr ty) : Output := {name, ty, value}
private def raw : Expr (.bytes 40) := .ref "raw"
private def leaves : Expr (.bytes 40) := .bytesLiteral 40 ((List.range 40).map (· + 1))
private def widened (maximum : Nat) (name : String) : Expr (.bytes 32) :=
  .toBytes32 (.cast .native (.ref name : Expr (.uint maximum)))

-- Leaf operands need no byte row. Packed operands go through the native one.
#guard count "slice" [out "x" (.sliceBytes leaves 3 35)] == some 0
#guard count "slice" [out "x" (.sliceBytes raw 3 35)] == some 1
#guard count "nth" [out "x" (.bytesAt leaves 7)] == some 0
#guard count "nth" [out "x" (.bytesAt raw 7)] == some 1
#guard count "concat" [out "x" (.concatBytes leaves leaves)] == some 0
#guard count "concat" [out "x" (.concatBytes raw raw)] == some 1
-- A prefix of 31 bytes ends on a chunk boundary.
#guard count "concat" [out "x" (.concatBytes (.sliceBytes raw 0 31) raw)] == some 0
-- Only a value bounded by one byte takes the leaf form.
#guard count "to_bytes" [out "x" (widened 255 "byte")] == some 0
#guard count "to_bytes" [out "x" (widened 256 "wide")] == some 1

-- The chunks are those of the source semantics, which lists them last first.
#guard
  let context : EvalContext :=
    {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let bytes := (List.range 40).map (· * 6)
  match (List.range 2).mapM fun index =>
      (Expr.bytesField (.bytesLiteral 40 bytes) index).eval context [] with
  | .ok fields => fields.reverse.map Value.native == chunkValues bytes
  | .error _ => false

-- One evaluator meets every premise, for each length a fixed byte string can have.
example : ByteRows ReuseEvaluator.nativeRows ReuseEvaluator.maxBytes :=
  ReuseEvaluator.nativeRows_bytes

/-- info: 'Noctium.Verification.ReuseLeaves.slice_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_reuse_exact

/-- info: 'Noctium.Verification.ReuseLeaves.concat_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms concat_reuse_exact

/-- info: 'Noctium.Verification.ReuseLeaves.byteAt_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms byteAt_reuse_exact

/-- info: 'Noctium.Verification.ReuseLeaves.reversedByte_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reversedByte_reuse_exact

/-- info: 'Noctium.Verification.ReuseLeaves.widenedByte_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms widenedByte_reuse_exact

end ReuseLeavesTests
