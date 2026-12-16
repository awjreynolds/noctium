import proofs.ConfidentialTokenMintProcessorReuse
import Noctium.Verification.BoundedScalarsRelation

/-! Exercise a production rewrite with two copies. This checks instruction
execution, independently of the existing byte and constraint certificate. -/
namespace Noctium.BoundedScalarsProcessorReuse

open Lean (Json)
open Noctium.Verification NativeRelation NativeRelationJson BoundedScalarsRelation
open Noctium.Backend.RangeDedup
open OpenZeppelinPort ConfidentialTokenMintRelation ConfidentialTokenMintProcessorTyped
open ConfidentialTokenMintProcessorWhole ConfidentialTokenMintProcessorComparison

def scalarRow (j : Json) : Option Row := Row.scalar <$> (decodeInstruction j).toOption

def execute (rows : Array Json) (initial : TypedState) : Option TypedState := do
  let final ← runRaw ConfidentialTokenMintSupply.supplyContext scalarRow initial rows.toList
  finishTyped final

theorem execution_preserved (rows : Array Json) (initial : TypedState)
    (ok : checkComparisons rows.toList = Bool.true) :
    execute (reuseComparisons rows) initial = execute rows initial := by
  unfold execute
  rw [reuse_preserves_array _ _ _ _ (checkComparisons_sound ok)]

private def inputs (expected left right old : Nat) : TypedState :=
  { scalar := { memory := fun _ => none
                publicTape := [scalar expected, scalar old]
                privateTape := [scalar left, scalar right]
                activeTape := (groups expected old).flatten
                groups := [], skips := [] }
    exponent := fun _ => none, point := fun _ => none, digest := fun _ => none }

private def instructions (path : String) : IO (Array Json) := do
  let raw ← IO.FS.readFile path
  let .ok json := Json.parse raw | throw (IO.userError "invalid ZKIR")
  let .ok rows := arrayField json "instructions" | throw (IO.userError "missing instructions")
  return rows

def replay (baseline optimized : String) : IO Unit := do
  let before ← instructions baseline
  let after ← instructions optimized
  unless before.size == 35 && checkComparisons before.toList &&
      reuseComparisons before == after &&
      (before.filter (fun j => (comparison? j).isSome)).size == 5 &&
      (after.filter (fun j => (comparison? j).isSome)).size == 3 &&
      (after.filter (fun j => (stringField j "op").toOption == some "copy")).size == 2 do
    throw (IO.userError "unexpected comparison rewrite")
  for rows in [before, after] do
    for (expected, left, right) in [(0,0,0), (255,127,128), (510,255,255)] do
      let some final := execute rows (inputs expected left right 0)
        | throw (IO.userError "valid sum rejected")
      unless final.scalar.groups == groups expected 0 &&
          final.scalar.skips == List.replicate 8 none &&
          ["%v2", "%v3", "%v5"].all (fun k => final.scalar.memory k == some one) do
        throw (IO.userError "comparison result or Impact groups changed")
    for bad in [inputs 509 255 255 0, inputs 510 255 255 1, inputs 256 256 0 0,
        inputs 511 255 256 0] do
      if (execute rows bad).isSome then throw (IO.userError "invalid scalar history accepted")
  IO.println "BoundedScalars: two copies, three accepted and four rejected cases per build"

end Noctium.BoundedScalarsProcessorReuse
