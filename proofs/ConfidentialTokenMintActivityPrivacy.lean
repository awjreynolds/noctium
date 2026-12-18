import proofs.ConfidentialTokenMintNativeObservers

/-! The checked mint processor's skip schedule is a separate observation
from its active tape and padded public values. It exposes which prior memo
and epoch initialization paths were skipped. The selected linked view already
discloses these two membership bits. This model does not assume the chain
publishes the schedule or expose arbitrary rejected processor runs. -/
namespace OpenZeppelinPort.ConfidentialTokenMintActivityPrivacy

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintNativeRelease (NativeTrace checked_fields_exact)
open ConfidentialTokenMintNativeObservers (Trace frame decoded_link_exact selected_two_run_iff)
open ConfidentialTokenMintPairRelease (Attempt result)
open ConfidentialTokenMintProcessorTranscript (checkPreimage checked_active_tape publicFields skipEntry)
open ConfidentialTokenMintRelease (release)

private def slots (guard : Scalar) (widths : List Nat) : List (Option Nat) :=
  widths.map fun width => if guard = one then none else some width

private def layoutSchedule (memoReset epochReset : Scalar) : List (Option Nat) :=
  List.replicate 33 none ++ slots memoReset [4, 6, 8, 1] ++ List.replicate 5 none ++
    slots epochReset [4, 6, 5, 1] ++ List.replicate 29 none

def schedule (presence : _root_.Bool × _root_.Bool) : List (Option Nat) :=
  layoutSchedule (bit (!presence.1)) (bit (!presence.2))

def presence (t : NativeTrace) : _root_.Bool × _root_.Bool :=
  let released := release t.state t.address
  (released.hasMemos, released.hasEpoch)

set_option maxRecDepth 10000 in
private theorem layout_schedule (a : Assignment) :
    ConfidentialTokenMintLayout.expected.rows.flatMap (skipEntry a) =
      layoutSchedule (a "%v129") (a "%v134") := by
  with_unfolding_all rfl

private theorem native_schedule (t : NativeTrace) :
    t.rustFinal.piSkips = t.program.rows.flatMap (skipEntry t.w.native) := by
  obtain ⟨result, checked, _, _, exactSkips, _⟩ := checked_active_tape t.sat
  rw [← t.activeInputs] at checked
  have accepted := t.checkedPreimage
  simp only [checkPreimage, checked, Bind.bind, Option.bind, Pure.pure] at accepted
  have resultSkips := congrArg Prod.snd (Option.some.inj accepted)
  exact (checked_fields_exact t).2.1.trans (resultSkips.symm.trans exactSkips)

private theorem reset_bit (present : _root_.Bool) :
    bit (decide (bit present = zero)) = bit (!present) := by
  cases present <;> decide

/-- There are exactly eight conditional skip slots. Their fixed widths
come from the checked emitted rows, and their activity follows the two
matched readings in the entering ledger. -/
theorem accepted_schedule (t : NativeTrace) :
    t.rustFinal.piSkips = schedule (presence t) := by
  have gates := t.verified
  simp only [ConfidentialTokenMintSoundness.check, Bool.and_eq_true] at gates
  obtain ⟨parsed, _, guardLayout⟩ :=
    ConfidentialTokenMintNativeGuards.check_sound gates.2 t.decoded
  have facts := ConfidentialTokenMintNativeGuards.guard_facts guardLayout t.sat
  have decoded := (ConfidentialTokenMintSoundness.checked_layout t.verified).1
  simp only [parsed, Except.bind, t.decoded] at decoded
  rw [native_schedule t, Except.ok.inj decoded, layout_schedule, facts.resetMemos,
    facts.resetEpoch, t.matched.memoPresent, t.matched.epochPresent, reset_bit,
    reset_bit, presence, ConfidentialTokenMintRelease.history_release t.history]
  rfl

private def readPresence (observed : List (Option Nat)) : _root_.Bool × _root_.Bool :=
  (observed[33]? == some (some 4), observed[42]? == some (some 4))

private theorem recover_presence (flags : _root_.Bool × _root_.Bool) :
    readPresence (schedule flags) = flags := by
  rcases flags with ⟨m, e⟩
  cases m <;> cases e <;> decide

/-- The activity alone recovers exactly the two entering presence flags.
It need not determine the recipient or any active read payload. -/
theorem schedule_two_run_iff (left right : NativeTrace) :
    left.rustFinal.piSkips = right.rustFinal.piSkips ↔ presence left = presence right := by
  rw [accepted_schedule left, accepted_schedule right]
  constructor
  · intro equal
    simpa only [recover_presence] using congrArg readPresence equal
  · intro equal
    rw [equal]

/-- Adding the whole mint skip schedule to the selected linked view
distinguishes no additional checked executions. -/
theorem linked_schedule_redundant {a b : Attempt} (left : Trace a) (right : Trace b)
    (l : (frame left).linked = Bool.true) (r : (frame right).linked = Bool.true) :
    ((frame left).selected, left.callee.rustFinal.piSkips) =
      ((frame right).selected, right.callee.rustFinal.piSkips) ↔
      (frame left).selected = (frame right).selected := by
  constructor
  · exact congrArg Prod.fst
  · intro equal
    have membership := ((selected_two_run_iff left right l r).mp equal).2
    have leftAddress := (decoded_link_exact left l).2.2.2.1
    have rightAddress := (decoded_link_exact right r).2.2.2.1
    have flags : presence left.callee = presence right.callee := by
      simp only [presence, left.state, right.state, leftAddress, rightAddress, membership]
    rw [equal, (schedule_two_run_iff left.callee right.callee).mpr flags]

/-- Two refused settlements agree in the committed chain view. If an
observer also publishes each accepted processor's pre-settlement skip
schedule on refusal, the observer can distinguish different presence bits. -/
theorem publishing_schedule_on_refusal {a b : Attempt} (left : Trace a) (right : Trace b)
    (noLeft : result a = none) (noRight : result b = none) :
    (ConfidentialTokenMintChainObserver.observe a, left.callee.rustFinal.piSkips) =
      (ConfidentialTokenMintChainObserver.observe b, right.callee.rustFinal.piSkips) ↔
      presence left.callee = presence right.callee := by
  rw [ConfidentialTokenMintChainObserver.refused_two_run noLeft noRight]
  simp only [Prod.mk.injEq, true_and, schedule_two_run_iff]

#print axioms accepted_schedule
#print axioms schedule_two_run_iff
#print axioms linked_schedule_redundant
#print axioms publishing_schedule_on_refusal

end OpenZeppelinPort.ConfidentialTokenMintActivityPrivacy
