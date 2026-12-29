import examples.openzeppelin.ConfidentialToken
import Noctium.Verification.ReuseDepth
import Noctium.Verification.ReuseEvaluator

/-! Packing and byte leaf reuse inside a shipped program, on programs that this
repository compiles. -/
namespace ReuseSitesTests

open Lean Noctium.Backend Noctium.Verification Zkir
open Noctium (Ty Expr Circuit Entrypoint Output Passes.pruneCircuit Passes.pruneEntrypoint)
open ReuseSemantics ReuseLeaves ReusePacking ReuseWhole ReuseBounds ReuseNarrow ReuseSplice
  ReuseSites ReuseEvaluator ReuseTwin
open ReuseCompiled (fabLayout)
open ShippedRewrites (defaultRewrites rewrittenRows)

open Noctium.Backend.Zkir.Internal (lowerBytes lowerFixedSlice lowerFixedByteAt packBytes)

/-- Eight leaves of a widened byte. No row checks a leaf again. -/
private def leaves : Expr (.bytes 8) :=
  .sliceBytes (.toBytes32 (.cast .native (.ref "byte" : Expr (.uint 255)))) 0 8

private def read : Expr (.uint 255) := .bytesAt leaves 0

private def circuit : Circuit := {
  name := "read", inputs := [{name := "byte", ty := .uint 255, visibility := .public}]
  constraints := [.eq (ty := .native) (.cast .native read) (.native 7)]
  outputs := [{name := "read", ty := .uint 255, value := read},
    {name := "leaves", ty := .bytes 8, value := leaves}]}

private abbrev final : LowerState := ((lowerBody circuit).run {}).2

private theorem leaves_open (state : LowerState) :
    ((lowerBytes leaves).run state).1.packed = false := by
  simp [leaves, lowerBytes, lowerFixedSlice]
  rfl

-- The premise holds: an ordinary build accepts the circuit.
#guard (lowerCircuit circuit defaultRewrites).isOk

/-- The first returned value, one leaf. An ordinary build reads it without a byte row, and the
program it ships behaves as if a native `nth` had read it. The evaluator that
meets every rule is an executable one, so no premise is left but acceptance. -/
example {program : Json} (accepted : lowerCircuit circuit defaultRewrites = .ok program) :
    ∃ shipped state, Native.arrayField program "instructions" = .ok shipped ∧
      let ready := (lowerBytes leaves).run state
      Interchange nativeRows shipped ready.2 final (lowerFixedByteAt 8 0 ready.1)
        (nativeByteAt 8 0 ready.1) := by
  obtain ⟨rows, shipped, _, returned⟩ := circuit_ready nativeRows_rules accepted
  obtain ⟨state, site⟩ := returned {name := "read", ty := .uint 255, value := read}
    (by simp [circuit, Passes.pruneCircuit]) (.cast .native read)
    (by simp [Expr.nativeCallFields])
  exact ⟨_, state, rows, byteAt_site shipped site.uncast rfl (leaves_open state)⟩

/-- The second returned value, one packed field. The seven zeros after the byte
are skipped, and the program behaves as if all eight had been packed. -/
example {program : Json} (accepted : lowerCircuit circuit defaultRewrites = .ok program) :
    ∃ shipped state, Native.arrayField program "instructions" = .ok shipped ∧
      let ready := (lowerBytes leaves).run state
      let chunk := fieldLeaves 8 0 ready.1.values
      Interchange nativeRows shipped ready.2 final (packBytes chunk) (packEvery chunk) := by
  obtain ⟨rows, shipped, _, returned⟩ := circuit_ready nativeRows_rules accepted
  obtain ⟨state, site⟩ := returned {name := "leaves", ty := .bytes 8, value := leaves}
    (by simp [circuit, Passes.pruneCircuit]) (.bytesField leaves 0)
    (by simp [Expr.nativeCallFields])
  exact ⟨_, state, rows, field_site shipped site (leaves_open state)⟩

/-- The same leaf read again inside the condition, under a cast and an equality.
A site needs no place of its own at the top of the program. -/
example {program : Json} (accepted : lowerCircuit circuit defaultRewrites = .ok program) :
    ∃ shipped env state, Native.arrayField program "instructions" = .ok shipped ∧
      Here fabLayout env state ∧
      let ready := (lowerBytes leaves).run state
      Interchange nativeRows shipped ready.2 final (lowerFixedByteAt 8 0 ready.1)
        (nativeByteAt 8 0 ready.1) := by
  obtain ⟨rows, shipped, visits⟩ := circuit_visits nativeRows_rules accepted
  have inside : Inside (.value read)
      (.value (.eq (ty := .native) (.cast .native read) (.native 7))) :=
    .under (.under (.whole _) (middle := .value read) (whole := .value (.cast .native read))
      (by simp [Part.parts, valueParts])) (by simp [Part.parts, valueParts])
  have visited := visits _ (by simp [circuitParts, circuit, Passes.pruneCircuit,
    Noctium.pruneTrue]) _ inside
  obtain ⟨env, state, here, same⟩ := byteAt_visited shipped rfl visited
  exact ⟨_, env, state, rows, here, same (leaves_open state)⟩

/-- Rows of one operation in an ordinary build. -/
private def count (op : String) : Option Nat := do
  let program ← (lowerCircuit circuit defaultRewrites).toOption
  let rows ← (Native.arrayField program "instructions").toOption
  return (rows.toList.filterMap opcode).countP (· == op)

-- The shipped rows show both forms of reuse: no byte row and no packing of zeros.
#guard ["to_bytes", "slice", "nth", "mul", "add"].map count == List.replicate 5 (some 0)

private def burn : Option Entrypoint :=
  OpenZeppelinPort.ConfidentialToken.entrypoints.find? (·.name == "burn")

/-- The same facts for a call of a contract in this repository. `nativeRows` gives
no result for the curve and hash rows of `burn`, so it accepts no assignment there
and this checks only that the premises of the theorem can be met. -/
example {entry : Entrypoint} {program : Json}
    (accepted : lowerEntrypoint OpenZeppelinPort.ConfidentialToken.state entry defaultRewrites =
      .ok program) :=
  entrypoint_ready nativeRows_rules accepted

#guard (burn.bind fun entry => (lowerEntrypoint OpenZeppelinPort.ConfidentialToken.state entry
  defaultRewrites).toOption).isSome
#guard (burn.map (·.circuit.constraints.length)).any (0 < ·)

/-- info: 'Noctium.Verification.ReuseSites.circuit_ready'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms circuit_ready

/-- info: 'Noctium.Verification.ReuseSites.entrypoint_ready'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entrypoint_ready

/-- info: 'Noctium.Verification.ReuseSites.byteAt_site'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms byteAt_site

/-- info: 'Noctium.Verification.ReuseSites.field_site'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms field_site

/-- info: 'Noctium.Verification.ReuseSites.packing_shipped'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms packing_shipped

/-- info: 'Noctium.Verification.ReuseSites.slice_shipped'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_shipped

/-- info: 'Noctium.Verification.ReuseSites.concat_shipped'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms concat_shipped

/-- info: 'Noctium.Verification.ReuseSites.reversedByte_shipped'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reversedByte_shipped

/-- info: 'Noctium.Verification.ReuseSites.widened_shipped'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms widened_shipped

/-- info: 'Noctium.Verification.ReuseTwin.circuit_visits'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseTwin.circuit_visits

/-- info: 'Noctium.Verification.ReuseTwin.entrypoint_visits'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseTwin.entrypoint_visits

/-- info: 'Noctium.Verification.ReuseTwin.entrypoint_visits_inside'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseTwin.entrypoint_visits_inside

/-- info: 'Noctium.Verification.ReuseTwin.Visited.inside'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseTwin.Visited.inside

/-- info: 'Noctium.Verification.ReuseTwin.byteAt_visited'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseTwin.byteAt_visited

/-- info: 'Noctium.Verification.ReuseTwin.reversedByte_visited'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseTwin.reversedByte_visited

/-- info: 'Noctium.Verification.ReuseTwin.widenedByte_visited'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseTwin.widenedByte_visited

/-- info: 'Noctium.Verification.ReuseTwin.widened_visited'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseTwin.widened_visited

/-- info: 'Noctium.Verification.ReuseTwin.slice_visited'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseTwin.slice_visited

/-- info: 'Noctium.Verification.ReuseTwin.concat_visited'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseTwin.concat_visited

/-- info: 'Noctium.Verification.ReuseTwin.field_visited'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ReuseTwin.field_visited

end ReuseSitesTests
