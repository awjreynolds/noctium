import Noctium.Verification.ReuseCompiled

/-! Cached rows in compiled programs, by operation family. -/
namespace ReuseExactTests

open Lean Noctium Noctium.Backend Noctium.Verification

private def compiled (outputs : List Output) : Except Diagnostic (List String) := do
  let program ← Zkir.lowerCircuit {
    name := "reuse", outputs
    inputs := [{name := "a", ty := .native, visibility := .public},
      {name := "b", ty := .native, visibility := .public},
      {name := "raw", ty := .bytes 32, visibility := .public},
      {name := "point", ty := .jubjubPoint, visibility := .public}]}
  let rows ← (Native.arrayField program "instructions").mapError fun message =>
    {span := {}, message}
  return (rows.toList.filterMap ReuseSemantics.opcode)

private def count (op : String) (outputs : List Output) : Option Nat :=
  ((compiled outputs).map (·.countP (· == op))).toOption

private def out {ty : Ty} (name : String) (value : Expr ty) : Output := {name, ty, value}

private def a : Expr .native := .ref "a"
private def b : Expr .native := .ref "b"
private def raw : Expr (.bytes 32) := .ref "raw"
private def point : Expr .jubjubPoint := .ref "point"
private def scalar (value : Expr .native) : Expr .jubjubScalar := .jubjubScalarFromNative value

-- Each family is emitted once for equal operands.
#guard count "ec_mul" [out "x" (.jubjubMul point (scalar a)),
  out "y" (.jubjubMul point (scalar a))] == some 1
#guard count "ec_mul_generator" [out "x" (.jubjubMulGenerator (scalar a)),
  out "y" (.jubjubMulGenerator (scalar a))] == some 1
#guard count "hash_to_curve" [out "x" (.hashToCurve [a, b]),
  out "y" (.hashToCurve [a, b])] == some 1
#guard count "transient_hash" [out "x" (.transientHash [a, b]),
  out "y" (.transientHash [a, b])] == some 1
#guard count "sha512" [out "x" (.sha512 raw), out "y" (.sha512 raw)] == some 1
#guard count "keccak256" [out "x" (.keccak256 raw), out "y" (.keccak256 raw)] == some 1
#guard count "persistent_hash" [out "x" (.persistentHash32 raw),
  out "y" (.persistentHash32 raw)] == some 1

-- Different operands, order, start or width are never shared.
#guard count "ec_mul" [out "x" (.jubjubMul point (scalar a)),
  out "y" (.jubjubMul point (scalar b))] == some 2
#guard count "hash_to_curve" [out "x" (.hashToCurve [a, b]),
  out "y" (.hashToCurve [b, a])] == some 2
#guard count "transient_hash" [out "x" (.transientHash [a, b]),
  out "y" (.transientHash [b, a])] == some 2
#guard count "slice" [out "x" (.sliceBytes raw 1 9), out "y" (.sliceBytes raw 2 10)] == some 2
#guard count "slice" [out "x" (.sliceBytes raw 1 9), out "y" (.sliceBytes raw 1 10)] == some 2
#guard count "nth" [out "x" (.bytesAt raw 3), out "y" (.bytesAt raw 4)] == some 2

/-- info: 'Noctium.Verification.ReuseCompiled.circuit_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseCompiled.circuit_reuse_exact

/-- info: 'Noctium.Verification.ReuseCompiled.entrypoint_reuse_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseCompiled.entrypoint_reuse_exact

/-- info: 'Noctium.Verification.ReuseFingerprint.fingerprint_layout'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseFingerprint.fingerprint_layout

end ReuseExactTests
