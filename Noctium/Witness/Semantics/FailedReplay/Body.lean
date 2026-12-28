import Noctium.Witness.Semantics.ErasedProgram
import Noctium.Witness.Semantics.FailedReplay.Relation

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem failureSim_liftResult_left {α β : Type} (result : Except String α)
    (k : α → MachineM β) (d : MachineM β)
    (simulation : ∀ value, result = .ok value → FailureSim (k value) d)
    (success : ∃ value, result = .ok value) :
    FailureSim (liftResult result >>= k) d := by
  cases result with
  | error message =>
      rcases success with ⟨value, impossible⟩
      cases impossible
  | ok value =>
      intro source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
      change k value source = (.error message, sourceFinal) at sourceRun
      exact simulation value rfl source replay message sourceFinal frozen
        relation initialAdmitted sourceRun finalAdmitted finalPrefix

private theorem failureSim_sourceStage (grants : HostGrants)
    (capability key : String) (value : RuntimeValue)
    (c d : MachineM RuntimeValue)
    (authorized : authorizedWrite grants capability key = true)
    (simulation : FailureSim c d) :
    FailureSim (get >>= fun state => stageContinue grants capability key value state c) d := by
  intro source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
  have sourceMode := relation.1
  let written : MachineState := {source with
    stagedState := writeState source.stagedState key value,
    journal := source.journal ++ [(key, value)]}
  have writtenRelation : ReplayStateRelation frozen written replay := by
    rcases relation with ⟨sourceMode, replayMode, sourceCursor, replayCursor,
      path, replayTape, initialPrefix⟩
    exact ⟨sourceMode, replayMode, sourceCursor, replayCursor,
      path, replayTape, initialPrefix⟩
  have continuationRun : c written = (.error message, sourceFinal) := by
    change stageContinue grants capability key value source c source =
      (.error message, sourceFinal) at sourceRun
    simpa [stageContinue, sourceMode, authorized, modify, Bind.bind, written] using sourceRun
  exact simulation written replay message sourceFinal frozen writtenRelation
    (by simpa [written] using initialAdmitted) continuationRun finalAdmitted finalPrefix

private theorem failureSim_stageContinue (grants : HostGrants)
    (capability key : String) (value : RuntimeValue)
    (c d : MachineM RuntimeValue) (simulation : FailureSim c d) :
    FailureSim (get >>= fun state => stageContinue grants capability key value state c) d := by
  intro source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
  cases authorized : authorizedWrite grants capability key with
  | true =>
      exact failureSim_sourceStage grants capability key value c d authorized simulation
        source replay message sourceFinal frozen relation initialAdmitted sourceRun
        finalAdmitted finalPrefix
  | false =>
      have stateEquality :
          {source with boundaryRejections := source.boundaryRejections ++ [.stageWrite]} = sourceFinal := by
        have stateEquality := congrArg Prod.snd sourceRun
        simpa [get, stageContinue, relation.1, authorized, rejectBoundary, modify,
          machineMMonad, Monad.toBind, Bind.bind] using stateEquality
      have impossibleTrace : source.boundaryRejections ++ [.stageWrite] = [] := by
        have traceEquality : source.boundaryRejections ++ [.stageWrite] = sourceFinal.boundaryRejections := by
          simpa using congrArg (fun state => state.boundaryRejections) stateEquality
        rw [traceEquality]
        exact finalAdmitted
      simp at impossibleTrace

private theorem failureSim_stageCast (program : Program) (context : EvalContext)
    (type : ResultType)
    (value : RuntimeValue) (next : RuntimeValue → MachineM RuntimeValue)
    (replay : MachineM RuntimeValue)
    (simulation : ∀ castValue, stageConversion program context type value = .ok castValue →
      FailureSim (next castValue) replay) :
    FailureSim (stageCast program context type value >>= next) replay := by
  cases castResult : stageConversion program context type value with
  | error castMessage =>
      intro source replayState message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
      have stateEquality :
          {source with boundaryRejections := source.boundaryRejections ++ [.stageCast]} = sourceFinal := by
        have stateEquality := congrArg Prod.snd sourceRun
        simpa [stageCast, castResult, rejectBoundary, machineMMonad,
          Monad.toBind, Bind.bind] using stateEquality
      have impossibleTrace : source.boundaryRejections ++ [.stageCast] = [] := by
        have traceEquality : source.boundaryRejections ++ [.stageCast] = sourceFinal.boundaryRejections := by
          simpa using congrArg (fun state => state.boundaryRejections) stateEquality
        rw [traceEquality]
        exact finalAdmitted
      simp at impossibleTrace
  | ok castValue =>
      intro source replayState message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
      simp [stageCast, castResult, Bind.bind] at sourceRun
      exact simulation castValue castResult source replayState message sourceFinal frozen relation
        initialAdmitted sourceRun finalAdmitted finalPrefix

theorem evalBody_failureSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (termSafe : ∀ scope environment term, RecordSafe
      (evalTerm fuel program context grants sourceProvider scope environment term))
    (bodySafe : ∀ declaration environment body, RecordSafe
      (evalBody fuel program context grants sourceProvider declaration environment body))
    (termSuccess : ∀ scope environment term, SuccessSim
      (evalTerm fuel program context grants sourceProvider scope environment term)
      (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term))
    (termFailure : ∀ scope environment term, FailureSim
      (evalTerm fuel program context grants sourceProvider scope environment term)
      (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term))
    (bodySuccess : ∀ declaration environment body, SuccessSim
      (evalBody fuel program context grants sourceProvider declaration environment body)
      (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
        {declaration with body := Noctium.Witness.eraseStages declaration.body}
        environment (Noctium.Witness.eraseStages body)))
    (bodyFailure : ∀ declaration environment body, FailureSim
      (evalBody fuel program context grants sourceProvider declaration environment body)
      (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
        {declaration with body := Noctium.Witness.eraseStages declaration.body}
        environment (Noctium.Witness.eraseStages body))) :
    ∀ declaration environment body, FailureSim
      (evalBody (fuel + 1) program context grants sourceProvider declaration environment body)
      (evalBody (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider
        {declaration with body := Noctium.Witness.eraseStages declaration.body}
        environment (Noctium.Witness.eraseStages body)) := by
  intro declaration environment body
  cases body with
  | nil =>
      simp only [evalBody, Noctium.Witness.eraseStages]
      exact failureSim_pure RuntimeValue.unit
  | cons statement rest =>
    cases statement with
    | bind name type term =>
      simp only [Noctium.Witness.eraseStages, evalBody, coerceRuntime_eraseProgram_body]
      apply failureSim_bind
      · exact termSafe declaration.id.scope environment term
      · intro value
        exact recordSafe_bind _ _ (recordSafe_liftResult _)
          (fun castValue => bodySafe declaration ((name, castValue) :: environment) rest)
      · exact termFailure declaration.id.scope environment term
      · exact termSuccess declaration.id.scope environment term
      · intro value
        apply failureSim_bind
        · exact recordSafe_liftResult _
        · intro castValue
          exact bodySafe declaration ((name, castValue) :: environment) rest
        · exact failureSim_liftResult (coerceRuntime program context type value)
        · exact successSim_liftResult (coerceRuntime program context type value)
        · intro castValue
          exact bodyFailure declaration ((name, castValue) :: environment) rest
    | evaluate term =>
      simp only [Noctium.Witness.eraseStages, evalBody, discard_then_eq]
      apply failureSim_bind
      · exact termSafe declaration.id.scope environment term
      · intro _
        exact bodySafe declaration environment rest
      · exact termFailure declaration.id.scope environment term
      · exact termSuccess declaration.id.scope environment term
      · intro _
        exact bodyFailure declaration environment rest
    | assert term message =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      apply failureSim_bind
      · exact termSafe declaration.id.scope environment term
      · intro value
        apply recordSafe_bind
        · exact recordSafe_liftResult (runtimeScalar value)
        · intro scalar
          cases scalar with
          | bool selected => cases selected
                             · exact recordSafe_fail _
                             · exact bodySafe declaration environment rest
          | native _ => exact recordSafe_fail _
          | uint _ _ => exact recordSafe_fail _
          | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
          | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact recordSafe_fail _
      · exact termFailure declaration.id.scope environment term
      · exact termSuccess declaration.id.scope environment term
      · intro value
        apply failureSim_bind
        · exact recordSafe_liftResult (runtimeScalar value)
        · intro scalar
          cases scalar with
          | bool selected => cases selected
                             · exact recordSafe_fail _
                             · exact bodySafe declaration environment rest
          | native _ => exact recordSafe_fail _
          | uint _ _ => exact recordSafe_fail _
          | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
          | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact recordSafe_fail _
        · exact failureSim_liftResult (runtimeScalar value)
        · exact successSim_liftResult (runtimeScalar value)
        · intro scalar
          cases scalar with
          | bool selected => cases selected
                             · exact failureSim_fail _
                             · exact bodyFailure declaration environment rest
          | native _ => exact failureSim_fail _
          | uint _ _ => exact failureSim_fail _
          | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
          | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact failureSim_fail _
    | «return» term =>
      cases term with
      | none =>
          simp only [Noctium.Witness.eraseStages, evalBody, coerceRuntime_eraseProgram_body]
          exact failureSim_liftResult (coerceRuntime program context declaration.result .unit)
      | some term =>
          simp only [Noctium.Witness.eraseStages, evalBody, coerceRuntime_eraseProgram_body]
          apply failureSim_bind
          · exact termSafe declaration.id.scope environment term
          · intro _
            exact recordSafe_liftResult _
          · exact termFailure declaration.id.scope environment term
          · exact termSuccess declaration.id.scope environment term
          · intro value
            exact failureSim_liftResult (coerceRuntime program context declaration.result value)
    | stage capability key type term =>
      simp only [Noctium.Witness.eraseStages, evalBody, discard_then_eq]
      intro source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
      let sourceContinuation : RuntimeValue → MachineM RuntimeValue := fun value => do
        let castValue ← stageCast program context type value
        let state ← get
        stageContinue grants capability key castValue state
          (evalBody fuel program context grants sourceProvider declaration environment rest)
      let replayContinuation : MachineM RuntimeValue :=
        evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
          {declaration with body := Noctium.Witness.eraseStages declaration.body}
          environment (Noctium.Witness.eraseStages rest)
      have sourceShape :
          (evalTerm fuel program context grants sourceProvider declaration.id.scope environment term >>= fun value =>
            stageCast program context type value >>= fun castValue =>
              get >>= fun state => stageContinue grants capability key castValue state
                (evalBody fuel program context grants sourceProvider declaration environment rest)) =
          (evalTerm fuel program context grants sourceProvider declaration.id.scope environment term >>= fun value =>
            sourceContinuation value) := by
        rfl
      have replayShape :
          evalBody (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider
            {declaration with body := Noctium.Witness.eraseStages declaration.body}
            environment (Noctium.Witness.eraseStages (Statement.stage capability key type term :: rest)) =
          (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
            declaration.id.scope environment term >>= fun _ => replayContinuation) := by
        simp [Noctium.Witness.eraseStages, evalBody, discard_then_eq, replayContinuation]
      cases termRun : evalTerm fuel program context grants sourceProvider
          declaration.id.scope environment term source with
      | mk termResult afterTerm =>
        cases termResult with
        | error termMessage =>
            have sourceRun' : ((Except.error termMessage : Except String RuntimeValue), afterTerm) =
                (.error message, sourceFinal) := by
              simpa [sourceShape, termRun, machineMMonad, Monad.toBind, Bind.bind] using sourceRun
            have messageEq : termMessage = message := by
              exact Except.error.inj (congrArg Prod.fst sourceRun')
            have finalEq : afterTerm = sourceFinal := congrArg Prod.snd sourceRun'
            subst message
            subst sourceFinal
            obtain ⟨replayFinal, replayTermRun, finalRelation, storeFrame, journalFrame⟩ :=
              termFailure declaration.id.scope environment term
                source replay termMessage afterTerm frozen relation initialAdmitted termRun
                finalAdmitted finalPrefix
            refine ⟨replayFinal, ?_, finalRelation, storeFrame, journalFrame⟩
            simp [replayTermRun, Bind.bind]
        | ok value =>
            have sourceRun' : sourceContinuation value afterTerm = (.error message, sourceFinal) := by
              simpa [sourceShape, sourceContinuation, termRun, machineMMonad, Monad.toBind, Bind.bind] using sourceRun
            have continuationSafe : RecordSafe (sourceContinuation value) := by
              apply recordSafe_bind
              · exact recordSafe_stageCast program context type value
              · intro castValue
                exact recordSafe_getStageContinue grants capability key castValue
                  (evalBody fuel program context grants sourceProvider declaration environment rest)
                  (bodySafe declaration environment rest)
            have termRecord : RecordStep source afterTerm := by
              simpa [termRun] using termSafe declaration.id.scope environment term
                source relation.1 relation.2.2.1
            have finalRecord : RecordStep afterTerm sourceFinal := by
              simpa [sourceRun'] using continuationSafe afterTerm termRecord.1 termRecord.2.1
            have intermediatePrefix : ∃ tail, frozen = afterTerm.tape ++ tail := by
              rcases finalRecord.2.2.2 with ⟨suffix, ⟨appended, _⟩⟩
              rcases finalPrefix with ⟨tail, frozenAppend⟩
              refine ⟨suffix ++ tail, ?_⟩
              rw [frozenAppend, appended, List.append_assoc]
            have intermediateAdmitted : afterTerm.boundaryRejections = [] := by
              rcases finalRecord.2.2.2 with ⟨_, ⟨_, ⟨rejected, rejectedAppend⟩⟩⟩
              have emptyAppend : afterTerm.boundaryRejections ++ rejected = [] := by
                rw [← rejectedAppend]
                exact finalAdmitted
              cases traceBefore : afterTerm.boundaryRejections with
              | nil => rfl
              | cons head tail => simp [traceBefore] at emptyAppend
            obtain ⟨replayAfterTerm, replayTermRun, intermediateRelation, termStore, termJournal⟩ :=
              termSuccess declaration.id.scope environment term source replay value afterTerm frozen
                relation termRun intermediatePrefix
            have continuationFailure : FailureSim (sourceContinuation value) replayContinuation := by
              apply failureSim_stageCast program context type value
                (fun castValue => get >>= fun state => stageContinue grants capability key castValue state
                  (evalBody fuel program context grants sourceProvider declaration environment rest))
                replayContinuation
              intro castValue castSucceeded
              exact failureSim_stageContinue grants capability key castValue
                (evalBody fuel program context grants sourceProvider declaration environment rest)
                replayContinuation (bodyFailure declaration environment rest)
            obtain ⟨replayFinal, replayContinuationRun, finalRelation, storeFrame, journalFrame⟩ :=
              continuationFailure afterTerm replayAfterTerm message sourceFinal frozen
                intermediateRelation intermediateAdmitted sourceRun' finalAdmitted finalPrefix
            refine ⟨replayFinal, ?_, finalRelation, storeFrame.trans termStore,
              journalFrame.trans termJournal⟩
            simpa [replayShape, replayTermRun, replayContinuationRun,
              machineMMonad, Monad.toBind, Bind.bind]
    | branch condition yes no =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      apply failureSim_bind
      · exact termSafe declaration.id.scope environment condition
      · intro value
        apply recordSafe_bind
        · exact recordSafe_liftResult _
        · intro selected
          exact recordSafe_bind _ _ (bodySafe declaration environment _)
            (fun _ => bodySafe declaration environment rest)
      · exact termFailure declaration.id.scope environment condition
      · exact termSuccess declaration.id.scope environment condition
      · intro value
        apply failureSim_bind
        · exact recordSafe_liftResult _
        · intro selected
          exact recordSafe_bind _ _ (bodySafe declaration environment _)
            (fun _ => bodySafe declaration environment rest)
        · exact failureSim_liftResult _
        · exact successSim_liftResult _
        · intro selected
          apply failureSim_bind
          · exact bodySafe declaration environment _
          · exact fun _ => bodySafe declaration environment rest
          · cases selected <;> exact bodyFailure declaration environment _
          · cases selected <;> exact bodySuccess declaration environment _
          · exact fun _ => bodyFailure declaration environment rest
    | forRange index start stop loopBody =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact failureSim_fail _
    | emitEvent kind payload =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact failureSim_fail _
    | claimShielded kind digest =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact failureSim_fail _
    | claimContractCall address entryPointHash commitment =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact failureSim_fail _
    | readCell state destination ty =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact failureSim_fail _
    | writeCell state ty value =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact failureSim_fail _
    | readMap state destination keyTy valueTy key =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact failureSim_fail _
    | readMember state destination keyTy valueTy key =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact failureSim_fail _
    | writeMap state keyTy valueTy key value =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact failureSim_fail _

end Noctium.Witness.Semantics.Internal
