import Noctium.Witness.Semantics.RecordingRules

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

/-- Successful source computation replays over one frozen extension of its tape.
Private writes belong only to the source machine. -/
def SuccessSim {α : Type} (sourceComputation replayComputation : MachineM α) : Prop :=
  ∀ source replay value sourceFinal frozen,
    ReplayStateRelation frozen source replay →
    sourceComputation source = (.ok value, sourceFinal) →
    (∃ tail, frozen = sourceFinal.tape ++ tail) →
    ∃ replayFinal, replayComputation replay = (.ok value, replayFinal) ∧
      ReplayStateRelation frozen sourceFinal replayFinal ∧
      replayFinal.stagedState = replay.stagedState ∧
      replayFinal.journal = replay.journal

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

theorem successSim_bind {α β : Type}
    (c d : MachineM α) (k l : α → MachineM β)
    (firstSafe : RecordSafe c) (nextSafe : ∀ value, RecordSafe (k value))
    (firstSim : SuccessSim c d) (nextSim : ∀ value, SuccessSim (k value) (l value)) :
    SuccessSim (c >>= k) (d >>= l) := by
  intro source replay value sourceFinal frozen relation sourceRun finalPrefix
  cases firstRun : c source with
  | mk firstResult middle =>
    cases firstResult with
    | error message =>
      simp [Bind.bind, firstRun] at sourceRun
    | ok initialValue =>
      have middleRecord : RecordStep source middle := by
        simpa [firstRun] using firstSafe source relation.1 relation.2.2.1
      have nextRun : k initialValue middle = (.ok value, sourceFinal) := by
        simpa [machineMMonad, Monad.toBind, Bind.bind, firstRun] using sourceRun
      have finalRecord : RecordStep middle sourceFinal := by
        simpa [nextRun] using nextSafe initialValue middle middleRecord.1 middleRecord.2.1
      have middlePrefix : ∃ tail, frozen = middle.tape ++ tail := by
        rcases finalRecord.2.2.2 with ⟨suffix, ⟨appended, _⟩⟩
        rcases finalPrefix with ⟨tail, frozenAppend⟩
        refine ⟨suffix ++ tail, ?_⟩
        rw [frozenAppend, appended, List.append_assoc]
      obtain ⟨middleReplay, replayFirst, middleRelation, middleStore, middleJournal⟩ :=
        firstSim source replay initialValue middle frozen relation firstRun middlePrefix
      obtain ⟨replayFinal, replayNext, finalRelation, finalStore, finalJournal⟩ :=
        nextSim initialValue middle middleReplay value sourceFinal frozen
          middleRelation nextRun finalPrefix
      refine ⟨replayFinal, ?_, finalRelation, finalStore.trans middleStore,
        finalJournal.trans middleJournal⟩
      simp [Bind.bind, replayFirst, replayNext]

@[simp] theorem successSim_pure {α : Type} (value : α) :
    SuccessSim (pure value : MachineM α) (pure value : MachineM α) := by
  intro source replay returned sourceFinal frozen relation sourceRun _
  change ((Except.ok value : Except String α), source) = (.ok returned, sourceFinal) at sourceRun
  cases sourceRun
  exact ⟨replay, rfl, relation, rfl, rfl⟩

@[simp] theorem successSim_fail {α : Type} (message : String) :
    SuccessSim (fail message : MachineM α) (fail message : MachineM α) := by
  intro source replay returned sourceFinal frozen relation sourceRun _
  change ((Except.error message : Except String α), source) = (.ok returned, sourceFinal) at sourceRun
  cases sourceRun

@[simp] theorem successSim_liftResult {α : Type} (result : Except String α) :
    SuccessSim (liftResult result) (liftResult result) := by
  cases result with
  | ok value => exact successSim_pure value
  | error message => exact successSim_fail message

theorem successSim_withCallPath {α : Type} (path : List DeclarationId)
    (c d : MachineM α) (simulation : SuccessSim c d) :
    SuccessSim (withCallPath path c) (withCallPath path d) := by
  intro source replay returned sourceFinal frozen relation sourceRun finalPrefix
  rcases relation with ⟨sourceMode, replayMode, sourceCursor, replayCursor,
    originalPath, replayTape, initialPrefix⟩
  have enteredRelation : ReplayStateRelation frozen
      {source with path} {replay with path} :=
    ⟨sourceMode, replayMode, sourceCursor, replayCursor, rfl, replayTape, initialPrefix⟩
  cases enteredRun : c {source with path} with
  | mk result sourceAfter =>
    cases result with
    | error message =>
      simp [withCallPath, enteredRun] at sourceRun
    | ok value =>
      simp only [withCallPath, enteredRun, Prod.mk.injEq, Except.ok.injEq] at sourceRun
      rcases sourceRun with ⟨rfl, rfl⟩
      obtain ⟨replayAfter, replayRun, finalRelation, replayStore, replayJournal⟩ :=
        simulation {source with path} {replay with path} value sourceAfter frozen
          enteredRelation enteredRun finalPrefix
      refine ⟨{replayAfter with path := replay.path}, ?_, ?_, replayStore, replayJournal⟩
      · simp [withCallPath, replayRun]
      · rcases finalRelation with ⟨finalSourceMode, finalReplayMode, finalSourceCursor,
          finalReplayCursor, _, finalReplayTape, finalPrefix⟩
        exact ⟨finalSourceMode, finalReplayMode, finalSourceCursor, finalReplayCursor,
          originalPath, finalReplayTape, finalPrefix⟩

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

def SuccessRelSim {α β : Type} (related : α → β → Prop)
    (c : MachineM α) (d : MachineM β) : Prop :=
  ∀ source replay value sourceFinal frozen,
    ReplayStateRelation frozen source replay →
    c source = (.ok value, sourceFinal) →
    (∃ tail, frozen = sourceFinal.tape ++ tail) →
    ∃ replayValue replayFinal, related value replayValue ∧
      d replay = (.ok replayValue, replayFinal) ∧
      ReplayStateRelation frozen sourceFinal replayFinal ∧
      replayFinal.stagedState = replay.stagedState ∧
      replayFinal.journal = replay.journal

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

theorem successRelSim_bind {α β γ : Type}
    (related : α → β → Prop) (c : MachineM α) (d : MachineM β)
    (k : α → MachineM γ) (l : β → MachineM γ)
    (firstSafe : RecordSafe c) (nextSafe : ∀ value, RecordSafe (k value))
    (firstSim : SuccessRelSim related c d)
    (nextSim : ∀ x y, related x y → SuccessSim (k x) (l y)) :
    SuccessSim (c >>= k) (d >>= l) := by
  intro source replay value sourceFinal frozen relation sourceRun finalPrefix
  cases firstRun : c source with
  | mk firstResult middle =>
    cases firstResult with
    | error message =>
      simp [Bind.bind, firstRun] at sourceRun
    | ok initialValue =>
      have middleRecord : RecordStep source middle := by
        simpa [firstRun] using firstSafe source relation.1 relation.2.2.1
      have nextRun : k initialValue middle = (.ok value, sourceFinal) := by
        simpa [machineMMonad, Monad.toBind, Bind.bind, firstRun] using sourceRun
      have finalRecord : RecordStep middle sourceFinal := by
        simpa [nextRun] using nextSafe initialValue middle middleRecord.1 middleRecord.2.1
      have middlePrefix : ∃ tail, frozen = middle.tape ++ tail := by
        rcases finalRecord.2.2.2 with ⟨suffix, ⟨appended, _⟩⟩
        rcases finalPrefix with ⟨tail, frozenAppend⟩
        refine ⟨suffix ++ tail, ?_⟩
        rw [frozenAppend, appended, List.append_assoc]
      obtain ⟨relatedValue, middleReplay, relatedValues, replayFirst,
          middleRelation, middleStore, middleJournal⟩ :=
        firstSim source replay initialValue middle frozen relation firstRun middlePrefix
      obtain ⟨replayFinal, replayNext, finalRelation, finalStore, finalJournal⟩ :=
        nextSim initialValue relatedValue relatedValues middle middleReplay value sourceFinal frozen
          middleRelation nextRun finalPrefix
      refine ⟨replayFinal, ?_, finalRelation, finalStore.trans middleStore,
        finalJournal.trans middleJournal⟩
      simp [Bind.bind, replayFirst, replayNext]

theorem discard_then_eq {α β : Type} (first : MachineM α) (next : MachineM β) :
    (do discard first; next) = (first >>= fun _ => next) := by
  funext state
  cases firstRun : first state with
  | mk result middle =>
    cases result <;> simp [Functor.discard, Functor.mapConst, Bind.bind, firstRun]

end Noctium.Witness.Semantics.Internal
