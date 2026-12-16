import proofs.ConfidentialTokenMintPartialImpact

/-! Model the public and private input cursors of midnight-zkir 7a51b33
(zkir/src/ir_vm.rs, lines 423–461 and 857–865). Decoded mint input rows
are unguarded, single native fields. Compare the decoded value with the
final SSA binding instead of simulating a second mutable map. An unavailable
slice cannot give a successful replay. No claim about Rust panic handling. -/

namespace OpenZeppelinPort.ConfidentialTokenMintInputCursors

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation ConfidentialTokenMintNativeMeaning
open ConfidentialTokenMintProcessorScalar ConfidentialTokenMintProcessorTyped
open ConfidentialTokenMintProcessorRun ConfidentialTokenMintProcessorWhole
open ConfidentialTokenMintProcessorSound

/-- One stream, in the order of its input instructions. Neither a missing
wire nor a missing field counts as a zero. -/
def replayInputs (memory : String → Option Scalar) (tape : List Scalar) :
    Nat → List String → Option Nat
  | cursor, [] => some cursor
  | cursor, name :: rest => do
    let value ← memory name
    let field ← tape[cursor]?
    if field = value then replayInputs memory tape (cursor + 1) rest else none

theorem replayInputs_exact {memory : String → Option Scalar} {w : Assignment}
    {names : List String} {tape : List Scalar} {cursor : Nat}
    (allocated : ∀ name ∈ names, memory name = some (w name))
    (bound : cursor ≤ tape.length) :
    replayInputs memory tape cursor names = some tape.length ↔
      tape.drop cursor = names.map w := by
  induction names generalizing cursor with
  | nil =>
    simp only [replayInputs, Option.some.injEq, List.map_nil]
    constructor
    · rintro rfl
      simp
    intro empty
    have len := congrArg List.length empty
    simp only [List.length_drop, List.length_nil] at len
    omega
  | cons name rest ih =>
    have head := allocated name (by simp)
    have tail : ∀ n ∈ rest, memory n = some (w n) :=
      fun n h => allocated n (List.mem_cons_of_mem _ h)
    by_cases h : cursor < tape.length
    · simp [replayInputs, head, List.getElem?_eq_getElem h, ih tail h]
      rw [List.drop_eq_getElem_cons h, List.cons.injEq]
    · have eq : cursor = tape.length := by omega
      subst cursor
      simp [replayInputs, head]

private theorem pop_stored {s middle : ScalarState} {name : String} {v : Visibility}
    (ok : popInput s v name = some middle) : ∃ value, middle.memory name = some value := by
  cases v with
  | «public» =>
    cases h : s.publicTape with
    | nil => simp [popInput, h] at ok
    | cons x xs =>
      rw [popInput, h] at ok
      obtain ⟨written, stored, result⟩ := Option.bind_eq_some_iff.mp ok
      cases result
      exact ⟨x, (put_preserves_existing stored).2.1⟩
  | «private» =>
    cases h : s.privateTape with
    | nil => simp [popInput, h] at ok
    | cons x xs =>
      rw [popInput, h] at ok
      obtain ⟨written, stored, result⟩ := Option.bind_eq_some_iff.mp ok
      cases result
      exact ⟨x, (put_preserves_existing stored).2.1⟩

private theorem row_stored {ctx : EvalContext} {s final : TypedState} {rows : List Row}
    {name : String} {v : Visibility}
    (ran : runTyped ctx s rows = some final)
    (occursIn : Row.scalar (.input v name) ∈ rows) :
    ∃ value, final.scalar.memory name = some value := by
  induction rows generalizing s with
  | nil => cases occursIn
  | cons row rows ih =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    rcases List.mem_cons.mp occursIn with same | later
    · subst row
      obtain ⟨out, popped, written⟩ := Option.bind_eq_some_iff.mp first
      cases written
      obtain ⟨value, found⟩ := pop_stored popped
      exact ⟨value, (runTyped_extends rest).scalar name value found⟩
    · exact ih rest later

theorem allocated_inputs {ctx : EvalContext} {initial final : TypedState} {rows : List Row}
    (accepted : runFinished ctx initial rows = some final) (v : Visibility) :
    ∀ name ∈ inputNames rows v, final.scalar.memory name = some ((observe final).native name) := by
  obtain ⟨middle, ran, finished⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨same, _⟩ := finishTyped_exact_tapes finished
  subst final
  intro name occursIn
  obtain ⟨row, present, selected⟩ := List.mem_filterMap.mp occursIn
  split at selected
  · split at selected
    · cases selected
      obtain ⟨value, found⟩ := row_stored ran present
      simp [observe, found]
    · contradiction
  · contradiction

theorem exact_input_cursors {ctx : EvalContext} {initial final : TypedState} {rows : List Row}
    (accepted : runFinished ctx initial rows = some final) (pub priv : List Scalar) :
    (replayInputs final.scalar.memory pub 0 (inputNames rows .public) = some pub.length ∧
     replayInputs final.scalar.memory priv 0 (inputNames rows .private) = some priv.length) ↔
      pub = initial.scalar.publicTape ∧ priv = initial.scalar.privateTape := by
  obtain ⟨publicEq, privateEq, _⟩ := runFinished_observes accepted
  rw [replayInputs_exact (allocated_inputs accepted .public) (Nat.zero_le _),
      replayInputs_exact (allocated_inputs accepted .private) (Nat.zero_le _),
      List.drop_zero, List.drop_zero, publicEq, privateEq]

open ConfidentialTokenMintProcessorReplay ConfidentialTokenMintRustImpactRefinement
open ConfidentialTokenMintPartialImpact

/-- Project the two input streams and the Impact branch from the same rows.
All three cursors must reach the ends of their own streams. -/
def replayTranscripts (initial final : TypedState) (rows : List Row)
    (header pub priv active : List Scalar) : Option RustImpactState := do
  let publicEnd ← replayInputs final.scalar.memory pub 0 (inputNames rows .public)
  let privateEnd ← replayInputs final.scalar.memory priv 0 (inputNames rows .private)
  let out ← rustImpactRows { partialStart initial final header with transcript := active } rows
  if publicEnd = pub.length ∧ privateEnd = priv.length ∧ out.cursor = active.length then
    some out
  else none

/-- For a fixed successful typed execution even a same-length change to
one stream rules out a finished replay. The original three streams
always admit a replay. -/
theorem exact_transcripts {ctx : EvalContext} {initial final : TypedState} {rows : List Row}
    (accepted : runFinished ctx initial rows = some final)
    (header pub priv active : List Scalar) :
    (∃ out, replayTranscripts initial final rows header pub priv active = some out) ↔
      pub = initial.scalar.publicTape ∧ priv = initial.scalar.privateTape ∧
      active = initial.scalar.activeTape := by
  constructor
  · rintro ⟨out, replay⟩
    obtain ⟨p, publicRun, step2⟩ := Option.bind_eq_some_iff.mp replay
    obtain ⟨q, privateRun, step3⟩ := Option.bind_eq_some_iff.mp step2
    obtain ⟨r, impactRun, check⟩ := Option.bind_eq_some_iff.mp step3
    split at check
    · rename_i finished
      obtain ⟨rfl, rfl, cursor⟩ := finished
      obtain ⟨pubEq, privEq⟩ :=
        (exact_input_cursors accepted pub priv).mp ⟨publicRun, privateRun⟩
      refine ⟨pubEq, privEq, ?_⟩
      have consumed := partial_consumed_fields (a := (observe final).native)
        (fun name value found => by
          change final.scalar.memory name = some value at found
          simp [observe, found]) impactRun
      rw [rustImpactRows_preserves_transcript impactRun, cursor] at consumed
      obtain ⟨_, _, tapeEq, _⟩ := runFinished_observes accepted
      have same : rowActive (observe final).native =
          ConfidentialTokenMintProcessorTranscript.activeFields (observe final).native := by
        funext row
        cases row with
        | scalar instruction => cases instruction <;> rfl
        | _ => rfl
      rw [tapeEq, same]
      simpa [partialStart] using consumed
    · contradiction
  · rintro ⟨rfl, rfl, rfl⟩
    obtain ⟨p, q⟩ := (exact_input_cursors accepted _ _).mpr ⟨rfl, rfl⟩
    obtain ⟨out, replay, endPos, _⟩ := runFinished_replays_partial_impact header accepted
    refine ⟨out, ?_⟩
    simp only [replayTranscripts, p, q]
    change (rustImpactRows (partialStart initial final header) rows >>= _) = _
    simp [replay, endPos]

end OpenZeppelinPort.ConfidentialTokenMintInputCursors
