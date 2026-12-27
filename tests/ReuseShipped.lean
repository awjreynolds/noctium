import examples.BoundedScalars
import examples.openzeppelin.ConfidentialToken
import Noctium.Verification.ReuseEvaluator

/-! The reuse theorems for the default build, on contracts of this repository. -/
namespace ReuseShippedTests

-- Opening the namespace itself would activate the source DSL's keywords.
open Noctium (StateDecl Entrypoint Passes.pruneEntrypoint)
open Lean Noctium.Backend Noctium.Verification OpenZeppelinPort
open ReuseSemantics ReuseCache ReuseKeys ReuseTrace ReuseReroute ReuseExact ReuseCompiled
  ReuseShipped ReuseEvaluator

private def rows (state : List StateDecl) (entry : Option Entrypoint) (rewrites : Zkir.Rewrites) :
    Option (List Json) := do
  let program ← (Zkir.lowerEntrypoint state (← entry) rewrites).toOption
  return (← (Native.arrayField program "instructions").toOption).toList

private def final (state : List StateDecl) (entry : Option Entrypoint) :
    Option Zkir.LowerState := do
  let entry := Passes.pruneEntrypoint (← entry)
  let plan ← (Impact.lower state entry).toOption
  return ((Zkir.lowerEntrypointBody entry plan).run {}).2

/-- Rows lowered, rows shipped, cached names read by at least two later rows,
and shared openings. The first two must differ for the default passes to matter. -/
private def counts (state : List StateDecl) (entry : Option Entrypoint) :
    Option (Nat × Nat × Nat × Nat) := do
  let lowered ← rows state entry .disabled
  let shipped ← rows state entry .rangeAndAssertions
  let final ← final state entry
  guard (final.instructions.toList == lowered)
  let shared := final.expressions.filter fun (_, out) =>
    (lowered.countP fun raw => (mentions raw).contains out) > 2
  return (lowered.length, shipped.length, shared.length, final.pointCoordinates.length)

private def token (name : String) : Option Entrypoint :=
  ConfidentialToken.entrypoints.find? (·.name == name)

private def apply : Option Entrypoint := BoundedScalars.entrypoints.head?

-- Accepted builds that the default passes change and that reuse cached rows.
#guard counts BoundedScalars.state apply == some (37, 35, 1, 0)
#guard counts ConfidentialToken.state (token "burn") == some (537, 516, 11, 6)
#guard counts ConfidentialToken.state (token "transfer") == some (731, 688, 20, 13)

/-- Run a program, then check its final assignment against every row. -/
private def stoppedAt (program : List Json) (publicStream privateStream : List Nat)
    (opcode : String) (bits : Option Nat := none) : _root_.Bool :=
  match ({publicStream, privateStream} : Machine).run program with
  | .ok _ => false
  | .error index =>
    match program[index]? with
    | none => false
    | some row => row.getObjValD "op" == toJson opcode &&
        bits.all (fun width => row.getObjValD "bits" == toJson width)

private def accepted (rewrites : Zkir.Rewrites) (publicStream privateStream : List Nat) :
    Option _root_.Bool := do
  let program ← rows BoundedScalars.state apply rewrites
  match ({publicStream, privateStream} : Machine).run program with
  | .ok last => some (accepts last.values program)
  | .error _ => some false

-- One evaluator meets every premise and accepts both programs of a contract.
#guard accepted .disabled [300, 0] [100, 200] == some true
#guard accepted .rangeAndAssertions [300, 0] [100, 200] == some true
-- It rejects a wrong sum and a wide operand in both.
private def rejectedAtExpectedRows (rewrites : Zkir.Rewrites) : _root_.Bool :=
  match rows BoundedScalars.state apply rewrites with
  | none => false
  | some program =>
    stoppedAt program [301, 0] [100, 200] "assert" &&
    stoppedAt program [300, 0] [256, 44] "constrain_bits" (some 8)

#guard rejectedAtExpectedRows .disabled
#guard rejectedAtExpectedRows .rangeAndAssertions

/-- The theorem for the default build has no premise left but acceptance.
`nativeRows` gives no result for curve and hash rows. For a token call it accepts
no assignment, so both directions hold there with nothing to compare. -/
example {state : List StateDecl} {entry : Entrypoint} {program : Json}
    (accepted : Zkir.lowerEntrypoint state entry .rangeAndAssertions = .ok program) :=
  And.intro (entrypoint_reuse_shipped nativeRows_range accepted)
    (entrypoint_open_shipped nativeRows_range accepted)

/-- No statement about a hit is empty. A miss has rows, and a build without this
reuse would ship them after the same default passes. -/
example {evaluate : Evaluator} {layout : String → Json} {shipped : Array Json}
    {state final : Zkir.LowerState} {key : Zkir.ExpressionKey} {out : String}
    (whole : Earlier layout final final)
    (hit : ShippedHit evaluate layout shipped state final key out) :
    ∃ copies made news after, Emission layout key copies made news ∧
      SameBehavior evaluate shipped.toList (ShippedRewrites.rewrittenRows
        (state.instructions.toList ++ copies ++ after).toArray).toList := by
  obtain ⟨olds, after, _, split, misses, undo⟩ := hit
  obtain ⟨copies, made, news, miss, length, nodup, unused, built⟩ := misses final.next
  refine ⟨copies, made, news, after, miss,
    (undo miss length nodup unused (.refl (Rerouted.refl _) after)).2 fun raw member => ?_⟩
  rcases List.mem_append.mp member with new | later
  · exact built raw new
  · exact whole.traced.built raw (split ▸ List.mem_append_right _ later)

/-- info: 'Noctium.Verification.ReuseShipped.circuit_reuse_shipped'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms circuit_reuse_shipped

/-- info: 'Noctium.Verification.ReuseShipped.entrypoint_reuse_shipped'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entrypoint_reuse_shipped

/-- info: 'Noctium.Verification.ReuseShipped.circuit_open_shipped'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms circuit_open_shipped

/-- info: 'Noctium.Verification.ReuseShipped.entrypoint_open_shipped'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entrypoint_open_shipped

/-- info: 'Noctium.Verification.ReuseShipped.reconstruction_shipped'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reconstruction_shipped

/-- info: 'Noctium.Verification.ReuseEvaluator.nativeRows_bytes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nativeRows_bytes

end ReuseShippedTests
