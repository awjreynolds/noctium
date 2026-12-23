import Noctium.Verification.ReuseCoordinates

/-! Shared Jubjub reconstructions and openings in compiled programs. -/
namespace ReuseCoordinatesTests

open Lean Noctium Noctium.Backend Noctium.Verification ReuseSemantics

private def count (op : String) (outputs : List Output) : Option Nat := do
  let program ← (Zkir.lowerCircuit {
    name := "coordinates", outputs
    inputs := [{name := "a", ty := .native, visibility := .public},
      {name := "b", ty := .native, visibility := .public}]}).toOption
  let rows ← (Native.arrayField program "instructions").toOption
  return (rows.toList.filterMap opcode).countP (· == op)

private def out {ty : Ty} (name : String) (value : Expr ty) : Output := {name, ty, value}
private def a : Expr .native := .ref "a"
private def b : Expr .native := .ref "b"
private def rebuilt (x y : Expr .native) : Expr .jubjubPoint := .jubjubFromCoordinates x y
private def opened (index : Nat) : Expr .native := .jubjubCoordinate (rebuilt a b) index

-- One reconstruction keeps one opening and both equality checks.
#guard count "from_coordinates" [out "p" (rebuilt a b)] == some 1
#guard count "into_coordinates" [out "p" (rebuilt a b)] == some 1
#guard count "constrain_eq" [out "p" (rebuilt a b)] == some 2

-- Repeating it shares all four rows, and reading the coordinates adds none.
#guard count "from_coordinates" [out "p" (rebuilt a b), out "q" (rebuilt a b)] == some 1
#guard count "constrain_eq" [out "p" (rebuilt a b), out "q" (rebuilt a b)] == some 2
#guard count "into_coordinates" [out "x" (opened 0), out "y" (opened 1)] == some 1

-- A different operand order is a different point with its own checks.
#guard count "from_coordinates" [out "p" (rebuilt a b), out "q" (rebuilt b a)] == some 2
#guard count "constrain_eq" [out "p" (rebuilt a b), out "q" (rebuilt b a)] == some 4

/-- An off-circuit style evaluator. Reconstruction ignores all of `x` but its
lowest bit, and an equality row compares two operands. -/
private def loose : Evaluator := fun row values =>
  match row.op with
  | some (.str "constrain_eq") =>
    match values.a, values.b with
    | some [left], some [right] => if left = right then some [] else none
    | _, _ => none
  | some (.str "from_coordinates") =>
    match values.inputs with
    | some [.native x, .native y] => some [.jubjubPoint (x % 2) y]
    | _ => none
  | some (.str "into_coordinates") =>
    match values.point with
    | some [.jubjubPoint x y] => some [.native x, .native y]
    | _ => none
  | _ => none

/-- The equality premise holds even for the loose reconstruction. -/
example : ReuseCoordinates.EqualityRule loose := by
  intro left right outs
  change (match left, right with
    | some [left], some [right] => if left = right then some [] else none
    | _, _ => none) = some outs → _
  intro run
  split at run
  · next first _ =>
    split at run
    · next same => exact ⟨first, rfl, by rw [same]⟩
    · cases run
  · cases run

/-- info: 'Noctium.Verification.ReuseCoordinates.circuit_open_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseCoordinates.circuit_open_exact

/-- info: 'Noctium.Verification.ReuseCoordinates.entrypoint_open_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseCoordinates.entrypoint_open_exact

/-- info: 'Noctium.Verification.ReuseCoordinates.reconstruction_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseCoordinates.reconstruction_exact

end ReuseCoordinatesTests
