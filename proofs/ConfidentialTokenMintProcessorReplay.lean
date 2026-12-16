import proofs.ConfidentialTokenMintProcessorSound
import proofs.ConfidentialTokenMintRustImpactCompleteness

/-! Replay the modeled Impact branch using the successful typed processor's
actual partial memory. Unresolved operands on inactive rows remain optional.
The proof supplies no default values for unallocated wires. -/

namespace OpenZeppelinPort.ConfidentialTokenMintProcessorReplay

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintProcessorScalar
open ConfidentialTokenMintProcessorTyped ConfidentialTokenMintProcessorRun
open ConfidentialTokenMintProcessorWhole ConfidentialTokenMintProcessorSound
open ConfidentialTokenMintRustImpactRefinement
open ConfidentialTokenMintRustImpactCompleteness (compareFields_complete)

private theorem operand_present {s final : ScalarState} {op : Operand} {v : Scalar}
    (later : ScalarExtends s final) (found : readOperand s op = some v) :
    rustRead final.memory op = some v := by
  cases op with
  | immediate _ => exact found
  | reference name => exact later name v found

private theorem fields_present {s final : ScalarState}
    {inputs : List Operand} {fields : List Scalar}
    (later : ScalarExtends s final) (found : readMany s inputs = some fields) :
    rustReadFields final.memory inputs = some fields := by
  induction inputs generalizing fields with
  | nil => exact found
  | cons op rest ih =>
    obtain ⟨_, head, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, other, result⟩ := Option.bind_eq_some_iff.mp tail
    rw [rustReadFields, operand_present later head, ih other]
    exact result

/-- The Impact replay reads one fixed memory. Its cursor follows the typed
processor's remaining active tape as the two runs traverse the same rows. -/
private structure Tracks (header tape : List Scalar) (final s : ScalarState)
    (r : RustImpactState) : Prop where
  memory : r.memory = final.memory
  transcript : r.transcript = tape
  remaining : s.activeTape = tape.drop r.cursor
  pis : r.pis = header ++ s.groups.flatten
  skips : r.piSkips = s.skips
  bound : r.cursor ≤ tape.length

variable {header tape : List Scalar} {r : RustImpactState}

private theorem replay_impact {s middle final : ScalarState} (guard : Operand)
    (inputs : List Operand) (tracks : Tracks header tape final s r)
    (later : ScalarExtends s final)
    (stepOk : step s (decodedRow guard inputs) = some middle) :
    ∃ next, rustImpactStep r guard inputs = some next ∧ Tracks header tape final middle next := by
  rw [step_decoded] at stepOk
  obtain ⟨g, guardRead, action⟩ := Option.bind_eq_some_iff.mp stepOk
  have available : rustRead r.memory guard = some g := by
    rw [tracks.memory]
    exact operand_present later guardRead
  by_cases active : g = one
  · obtain ⟨fields, fieldRead, emitted⟩ :=
      Option.bind_eq_some_iff.mp (by simpa [active] using action)
    have allFields : rustReadFields r.memory inputs = some fields := by
      rw [tracks.memory]
      exact fields_present later fieldRead
    obtain ⟨_, _, consumed, groups, skips⟩ := emitImpact_active_effect emitted
    have matchesTape : tape.drop r.cursor = fields ++ middle.activeTape :=
      tracks.remaining.symm.trans consumed
    have nonzero : (one : Scalar) ≠ zero := by decide
    refine ⟨{ r with
      pis := r.pis ++ fields
      piSkips := r.piSkips ++ [none]
      cursor := r.cursor + fields.length }, ?_, tracks.memory, tracks.transcript, ?_, ?_, ?_, ?_⟩
    · simp [rustImpactStep, available, active, nonzero, rustActive, allFields,
        tracks.transcript, matchesTape, compareFields_complete]
    · change middle.activeTape = tape.drop (r.cursor + fields.length)
      rw [← List.drop_drop, matchesTape, List.drop_left]
    · simp [tracks.pis, groups, List.flatten_append, List.append_assoc]
    · simp [tracks.skips, skips]
    · change r.cursor + fields.length ≤ tape.length
      have count := congrArg List.length matchesTape
      simp only [List.length_drop, List.length_append] at count
      have bound := tracks.bound
      omega
  · by_cases inactive : g = zero
    · have emitted : emitImpact s (List.replicate inputs.length zero) .false = some middle := by
        simpa [active, inactive, show (zero : Scalar) ≠ one by decide] using action
      obtain ⟨_, _, unchanged, groups, skips⟩ := emitImpact_inactive_effect emitted
      refine ⟨rustInactive r inputs.length, by simp [rustImpactStep, available, inactive],
        tracks.memory, tracks.transcript, unchanged.symm.trans tracks.remaining, ?_, ?_, tracks.bound⟩
      · simp [rustInactive, tracks.pis, groups, List.flatten_append, List.append_assoc]
      · simp [rustInactive, tracks.skips, skips]
    · simp [active, inactive] at action

private theorem replay_other {s middle final : ScalarState} {row : Row}
    (observed : StepObserves s middle final row) (tracks : Tracks header tape final s r)
    (same : rustImpactRow r row = some r)
    (unused : rowActive (assignment final) row = [])
    (noGroup : rowGroups (assignment final) row = [])
    (noSkip : rowSkips (assignment final) row = []) :
    ∃ next, rustImpactRow r row = some next ∧ Tracks header tape final middle next := by
  obtain ⟨_, _, active, groups, skips⟩ := observed
  simp only [unused, noGroup, noSkip, List.nil_append, List.append_nil] at active groups skips
  exact ⟨r, same, tracks.memory, tracks.transcript, active.symm.trans tracks.remaining,
    by rw [groups, tracks.pis], by rw [skips, tracks.skips], tracks.bound⟩

private theorem replay_row {ctx : EvalContext} {s middle final : TypedState} {row : Row}
    (tracks : Tracks header tape final.scalar s.scalar r)
    (accepted : stepTyped ctx s row = some middle)
    (later : TypedExtends middle final) :
    ∃ next, rustImpactRow r row = some next ∧ Tracks header tape final.scalar middle.scalar next := by
  have observed := stepTyped_observes accepted later
  have extendsToFinal := scalar_extends_trans (stepTyped_extends accepted).scalar later.scalar
  cases row with
  | scalar instruction =>
    cases instruction with
    | impact guard inputs =>
      obtain ⟨_, stepOk, result⟩ := Option.bind_eq_some_iff.mp accepted
      cases result
      exact replay_impact guard inputs tracks extendsToFinal (by cases guard <;> exact stepOk)
    | _ => exact replay_other observed tracks rfl rfl rfl rfl
  | guardedImpact name inputs =>
    obtain ⟨_, stepOk, result⟩ := Option.bind_eq_some_iff.mp accepted
    cases result
    exact replay_impact (.reference name) inputs tracks extendsToFinal stepOk
  | _ => exact replay_other observed tracks rfl rfl rfl rfl

private theorem replay_rows {ctx : EvalContext} {initial final : TypedState} {rows : List Row}
    (tracks : Tracks header tape final.scalar initial.scalar r)
    (accepted : runTyped ctx initial rows = some final) :
    ∃ next, rustImpactRows r rows = some next ∧ Tracks header tape final.scalar final.scalar next := by
  induction rows generalizing initial r with
  | nil =>
    cases accepted
    exact ⟨r, rfl, tracks⟩
  | cons row rest ih =>
    obtain ⟨middle, stepOk, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨after, ran, aligned⟩ := replay_row tracks stepOk (runTyped_extends tail)
    obtain ⟨next, remaining, doneRun⟩ := ih aligned tail
    exact ⟨next, by rw [rustImpactRows, ran]; exact remaining, doneRun⟩

def partialStart (initial final : TypedState) (header : List Scalar) : RustImpactState :=
  ⟨final.scalar.memory, header ++ initial.scalar.groups.flatten, initial.scalar.skips,
    initial.scalar.activeTape, 0⟩

/-- A finished typed execution supplies the actual guard and active operand
bindings for replay. The modeled Impact branch consumes the whole original
tape and reproduces the typed run's padded fields and skip schedule.
The header is external. The theorem models only the Rust Impact branch. -/
theorem runFinished_replays_partial_impact {ctx : EvalContext} {initial final : TypedState}
    {rows : List Row} (header : List Scalar)
    (accepted : runFinished ctx initial rows = some final) :
    ∃ r, rustImpactRows (partialStart initial final header) rows = some r ∧
      r.cursor = initial.scalar.activeTape.length ∧
      r.pis = header ++ final.scalar.groups.flatten ∧
      r.piSkips = final.scalar.skips ∧ r.memory = final.scalar.memory := by
  obtain ⟨middle, ran, finished⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨same, _, _, empty⟩ := finishTyped_exact_tapes finished
  subst final
  have start : Tracks header initial.scalar.activeTape middle.scalar initial.scalar
      (partialStart initial middle header) := ⟨rfl, rfl, rfl, rfl, rfl, Nat.zero_le _⟩
  obtain ⟨r, replay, aligned⟩ := replay_rows start ran
  have tail := congrArg List.length aligned.remaining
  simp only [empty, List.length_nil, List.length_drop] at tail
  have limit := aligned.bound
  exact ⟨r, replay, by omega, aligned.pis, aligned.skips, aligned.memory⟩

private def controlStart : TypedState :=
  ⟨⟨fun _ => none, [one], [], [one], [[scalar 3]], [none]⟩,
    fun _ => none, fun _ => none, fun _ => none⟩

private def controlRows : List Row :=
  [.scalar (.input .public "wire"), .guardedImpact "wire" [.reference "wire"],
   .scalar (.impact (.immediate zero) [.reference "absent"])]

/-- The active row consumes a newly allocated wire. The inactive row pads
its output without allocating the missing operand. -/
theorem mixed_partial_replay (ctx : EvalContext) :
    (do
      let final ← runFinished ctx controlStart controlRows
      let replay ← rustImpactRows (partialStart controlStart final [scalar 5]) controlRows
      pure (replay.cursor, replay.pis, replay.piSkips, replay.memory "absent")) =
      some (1, [scalar 5, scalar 3, one, zero], [none, none, some 1], none) := by
  rfl

/-- Replaying through the initial memory loses the new guard wire. -/
theorem initial_memory_rejected :
    rustImpactRows (partialStart controlStart controlStart []) controlRows = none := by
  rfl

/-- A matching zero on the tape cannot replace an absent active operand.
Explicitly storing zero at the same wire makes the comparison succeed. -/
theorem missing_active_wire_rejected :
    let start := { partialStart controlStart controlStart [] with transcript := [zero] }
    let rows := [Row.scalar (.impact (.immediate one) [.reference "absent"])]
    let stored := { start with memory := fun n => if n = "absent" then some zero else none }
    rustImpactRows start rows = none ∧ (rustImpactRows stored rows).isSome = Bool.true := by
  exact ⟨rfl, rfl⟩

end OpenZeppelinPort.ConfidentialTokenMintProcessorReplay
