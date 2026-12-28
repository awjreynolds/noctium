import Noctium.Witness.Semantics.SuccessfulReplay.Relation

namespace Noctium.Witness.Semantics
open Helpers Noctium.Witness.Semantics.Internal

/-- A failed source computation replays the same error against a frozen tape.
The relation deliberately leaves source private state and journals independent. -/
def FailureSim {α : Type} (sourceComputation replayComputation : MachineM α) : Prop :=
  ∀ source replay message sourceFinal frozen,
    ReplayStateRelation frozen source replay →
    source.boundaryRejections = [] →
    sourceComputation source = (.error message, sourceFinal) →
    sourceFinal.boundaryRejections = [] →
    (∃ tail, frozen = sourceFinal.tape ++ tail) →
    ∃ replayFinal, replayComputation replay = (.error message, replayFinal) ∧
      ReplayStateRelation frozen sourceFinal replayFinal ∧
      replayFinal.stagedState = replay.stagedState ∧
      replayFinal.journal = replay.journal

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

theorem failureSim_bind {α β : Type}
    (first second : MachineM α) (next nextReplay : α → MachineM β)
    (firstSafe : RecordSafe first) (nextSafe : ∀ value, RecordSafe (next value))
    (firstFailure : FailureSim first second) (firstSuccess : SuccessSim first second)
    (nextFailure : ∀ value, FailureSim (next value) (nextReplay value)) :
    FailureSim (first >>= next) (second >>= nextReplay) := by
  intro source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
  cases firstRun : first source with
  | mk firstResult middle =>
    cases firstResult with
    | error firstMessage =>
      simp only [Bind.bind, firstRun,
        Prod.mk.injEq, Except.error.injEq] at sourceRun
      rcases sourceRun with ⟨rfl, rfl⟩
      obtain ⟨replayFinal, replayRun, finalRelation, finalStore, finalJournal⟩ :=
        firstFailure source replay firstMessage middle frozen relation initialAdmitted firstRun
          finalAdmitted finalPrefix
      refine ⟨replayFinal, ?_, finalRelation, finalStore, finalJournal⟩
      simp [Bind.bind, replayRun]
    | ok value =>
      have middleRecord : RecordStep source middle := by
        simpa [firstRun] using firstSafe source relation.1 relation.2.2.1
      have nextRun : next value middle = (.error message, sourceFinal) := by
        simpa [machineMMonad, Monad.toBind, Bind.bind, firstRun] using sourceRun
      have finalRecord : RecordStep middle sourceFinal := by
        simpa [nextRun] using nextSafe value middle middleRecord.1 middleRecord.2.1
      have middlePrefix : ∃ tail, frozen = middle.tape ++ tail := by
        rcases finalRecord.2.2.2 with ⟨suffix, ⟨appended, trace⟩⟩
        rcases finalPrefix with ⟨tail, frozenAppend⟩
        refine ⟨suffix ++ tail, ?_⟩
        rw [frozenAppend, appended, List.append_assoc]
      have middleAdmitted : middle.boundaryRejections = [] := by
        rcases finalRecord.2.2.2 with ⟨_, ⟨_, ⟨rejected, rejectedAppend⟩⟩⟩
        have emptyAppend : middle.boundaryRejections ++ rejected = [] := by
          rw [← rejectedAppend]
          exact finalAdmitted
        cases rejectedBefore : middle.boundaryRejections with
        | nil => rfl
        | cons head tail => simp [rejectedBefore] at emptyAppend
      obtain ⟨middleReplay, replayFirst, middleRelation, middleStore, middleJournal⟩ :=
        firstSuccess source replay value middle frozen relation firstRun middlePrefix
      obtain ⟨replayFinal, replayNext, finalRelation, finalStore, finalJournal⟩ :=
        nextFailure value middle middleReplay message sourceFinal frozen
          middleRelation middleAdmitted nextRun finalAdmitted finalPrefix
      refine ⟨replayFinal, ?_, finalRelation, finalStore.trans middleStore,
        finalJournal.trans middleJournal⟩
      simp [Bind.bind, replayFirst, replayNext]

theorem failureSim_fail {α : Type} (message : String) :
    FailureSim (fail message : MachineM α) (fail message) := by
  intro source replay target sourceFinal frozen relation _ sourceRun _ _
  change ((Except.error message : Except String α), source) =
    (.error target, sourceFinal) at sourceRun
  have targetEq : target = message := (Except.error.inj (congrArg Prod.fst sourceRun)).symm
  have stateEq : sourceFinal = source := (congrArg Prod.snd sourceRun).symm
  subst target
  subst sourceFinal
  exact ⟨replay, rfl, relation, rfl, rfl⟩

theorem failureSim_pure {α : Type} (value : α) :
    FailureSim (pure value : MachineM α) (pure value) := by
  intro source replay message sourceFinal frozen relation _ sourceRun _ _
  change ((Except.ok value : Except String α), source) =
    (.error message, sourceFinal) at sourceRun
  cases sourceRun

theorem failureSim_liftResult {α : Type} (result : Except String α) :
    FailureSim (liftResult result) (liftResult result) := by
  cases result with
  | error message => exact failureSim_fail message
  | ok value => exact failureSim_pure value

theorem failureSim_withCallPath {α : Type} (path : List DeclarationId)
    (c d : MachineM α) (simulation : FailureSim c d) :
    FailureSim (withCallPath path c) (withCallPath path d) := by
  intro source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
  rcases relation with ⟨sourceMode, replayMode, sourceCursor, replayCursor,
    originalPath, replayTape, initialPrefix⟩
  have enteredRelation : ReplayStateRelation frozen
      {source with path} {replay with path} :=
    ⟨sourceMode, replayMode, sourceCursor, replayCursor, rfl, replayTape, initialPrefix⟩
  cases enteredRun : c {source with path} with
  | mk result sourceAfter =>
    cases result with
    | ok value =>
      simp [withCallPath, enteredRun] at sourceRun
    | error errorMessage =>
      simp only [withCallPath, enteredRun, Prod.mk.injEq, Except.error.injEq] at sourceRun
      rcases sourceRun with ⟨rfl, rfl⟩
      obtain ⟨replayAfter, replayRun, finalRelation, replayStore, replayJournal⟩ :=
        simulation {source with path} {replay with path} errorMessage sourceAfter frozen
          enteredRelation initialAdmitted enteredRun finalAdmitted finalPrefix
      refine ⟨{replayAfter with path := replay.path}, ?_, ?_, replayStore, replayJournal⟩
      · simp [withCallPath, replayRun]
      · rcases finalRelation with ⟨finalSourceMode, finalReplayMode, finalSourceCursor,
          finalReplayCursor, _, finalReplayTape, finalPrefix⟩
        exact ⟨finalSourceMode, finalReplayMode, finalSourceCursor, finalReplayCursor,
          originalPath, finalReplayTape, finalPrefix⟩

end Noctium.Witness.Semantics.Internal
