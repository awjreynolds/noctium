import Noctium.Witness.Semantics.ErasedProgram

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem successSim_sourceStage (grants : HostGrants)
    (capability key : String) (value : RuntimeValue)
    (c d : MachineM RuntimeValue) (simulation : SuccessSim c d) :
    SuccessSim
      (get >>= fun state => stageContinue grants capability key value state c) d := by
  intro source replay returned sourceFinal frozen relation sourceRun finalPrefix
  have sourceMode := relation.1
  change stageContinue grants capability key value source c source =
    (.ok returned, sourceFinal) at sourceRun
  cases granted : authorizedWrite grants capability key with
  | false =>
      simp [stageContinue, sourceMode, granted, rejectBoundary, Bind.bind] at sourceRun
  | true =>
      let written : MachineState := {source with
        stagedState := writeState source.stagedState key value,
        journal := source.journal ++ [(key, value)]}
      have writtenRelation : ReplayStateRelation frozen written replay := by
        rcases relation with ⟨sourceMode, replayMode, sourceCursor, replayCursor,
          path, replayTape, initialPrefix⟩
        exact ⟨sourceMode, replayMode, sourceCursor, replayCursor,
          path, replayTape, initialPrefix⟩
      have continuationRun : c written = (.ok returned, sourceFinal) := by
        simpa [stageContinue, sourceMode, granted, modify, Bind.bind, written] using sourceRun
      exact simulation written replay returned sourceFinal frozen
        writtenRelation continuationRun finalPrefix

private theorem successSim_stageCast (program : Program) (context : EvalContext)
    (type : ResultType)
    (value : RuntimeValue) (next : RuntimeValue → MachineM RuntimeValue)
    (replay : MachineM RuntimeValue)
    (simulation : ∀ castValue,
      stageConversion program context type value = .ok castValue → SuccessSim (next castValue) replay) :
    SuccessSim (stageCast program context type value >>= next) replay := by
  cases castResult : stageConversion program context type value with
  | error message =>
      intro source replayState returned sourceFinal frozen relation sourceRun _
      simp [stageCast, castResult, rejectBoundary, Bind.bind] at sourceRun
  | ok castValue =>
      intro source replayState returned sourceFinal frozen relation sourceRun finalPrefix
      simp [stageCast, castResult, Bind.bind] at sourceRun
      exact simulation castValue castResult source replayState returned sourceFinal frozen
        relation sourceRun finalPrefix

private theorem successSim_liftResult_left {α β : Type} (result : Except String α)
    (k : α → MachineM β) (d : MachineM β)
    (simulation : ∀ value, result = .ok value → SuccessSim (k value) d) :
    SuccessSim (liftResult result >>= k) d := by
  cases result with
  | error message =>
      intro source replay returned sourceFinal frozen relation sourceRun _
      change ((Except.error message : Except String β), source) =
        (.ok returned, sourceFinal) at sourceRun
      cases sourceRun
  | ok value =>
      intro source replay returned sourceFinal frozen relation sourceRun finalPrefix
      change k value source = (.ok returned, sourceFinal) at sourceRun
      exact simulation value rfl source replay returned sourceFinal frozen
        relation sourceRun finalPrefix

theorem evalBody_successSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (termSafe : ∀ scope environment term, RecordSafe
      (evalTerm fuel program context grants sourceProvider scope environment term))
    (bodySafe : ∀ declaration environment body, RecordSafe
      (evalBody fuel program context grants sourceProvider declaration environment body))
    (termSim : ∀ scope environment term, SuccessSim
      (evalTerm fuel program context grants sourceProvider scope environment term)
      (evalTerm fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment term))
    (bodySim : ∀ declaration environment body, SuccessSim
      (evalBody fuel program context grants sourceProvider declaration environment body)
      (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
        {declaration with body := Noctium.Witness.eraseStages declaration.body}
        environment (Noctium.Witness.eraseStages body))) :
    ∀ declaration environment body, SuccessSim
      (evalBody (fuel + 1) program context grants sourceProvider declaration environment body)
      (evalBody (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider
        {declaration with body := Noctium.Witness.eraseStages declaration.body}
        environment (Noctium.Witness.eraseStages body)) := by
  intro declaration environment body
  cases body with
  | nil =>
    simp only [evalBody, Noctium.Witness.eraseStages]
    exact successSim_pure RuntimeValue.unit
  | cons statement rest =>
    cases statement with
    | bind name type term =>
      simp only [Noctium.Witness.eraseStages, evalBody, coerceRuntime_eraseProgram_body]
      apply successSim_bind
      · exact termSafe declaration.id.scope environment term
      · intro value
        exact recordSafe_bind _ _ (recordSafe_liftResult _)
          (fun value => bodySafe declaration ((name, value) :: environment) rest)
      · exact termSim declaration.id.scope environment term
      · intro value
        apply successSim_bind
        · exact recordSafe_liftResult _
        · intro value
          exact bodySafe declaration ((name, value) :: environment) rest
        · exact successSim_liftResult _
        · intro value
          exact bodySim declaration ((name, value) :: environment) rest
    | evaluate term =>
      simp only [Noctium.Witness.eraseStages, evalBody, discard_then_eq]
      apply successSim_bind
      · exact termSafe declaration.id.scope environment term
      · intro value
        exact bodySafe declaration environment rest
      · exact termSim declaration.id.scope environment term
      · intro value
        exact bodySim declaration environment rest
    | assert term message =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      apply successSim_bind
      · exact termSafe declaration.id.scope environment term
      · intro value
        apply recordSafe_bind
        · exact recordSafe_liftResult _
        · intro scalar
          cases scalar with
          | bool selected => cases selected
                             · exact recordSafe_fail _
                             · exact bodySafe declaration environment rest
          | native _ => exact recordSafe_fail _
          | uint _ _ => exact recordSafe_fail _
          | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
          | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact recordSafe_fail _
      · exact termSim declaration.id.scope environment term
      · intro value
        apply successSim_bind
        · exact recordSafe_liftResult _
        · intro scalar
          cases scalar with
          | bool selected => cases selected
                             · exact recordSafe_fail _
                             · exact bodySafe declaration environment rest
          | native _ => exact recordSafe_fail _
          | uint _ _ => exact recordSafe_fail _
          | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
          | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact recordSafe_fail _
        · exact successSim_liftResult _
        · intro scalar
          cases scalar with
          | bool selected => cases selected
                             · exact successSim_fail _
                             · exact bodySim declaration environment rest
          | native _ => exact successSim_fail _
          | uint _ _ => exact successSim_fail _
          | bytes _ _ | opaqueBytes _ | opaqueString _ | jubjubScalar _ | jubjubPoint _ _
          | foreignBase _ _ | foreignScalar _ _ | foreignPoint _ _ | record _ => exact successSim_fail _
    | «return» term =>
      cases term with
      | none =>
          simp only [Noctium.Witness.eraseStages, evalBody, coerceRuntime_eraseProgram_body]
          exact successSim_liftResult _
      | some term =>
          simp only [Noctium.Witness.eraseStages, evalBody, coerceRuntime_eraseProgram_body]
          apply successSim_bind
          · exact termSafe declaration.id.scope environment term
          · intro value
            exact recordSafe_liftResult _
          · exact termSim declaration.id.scope environment term
          · intro value
            exact successSim_liftResult _
    | stage capability key type term =>
      simp only [Noctium.Witness.eraseStages, evalBody, discard_then_eq]
      apply successSim_bind
      · exact termSafe declaration.id.scope environment term
      · intro value
        exact recordSafe_bind _ _ (recordSafe_stageCast program context type value)
          (fun value => recordSafe_getStageContinue grants capability key value _
            (bodySafe declaration environment rest))
      · exact termSim declaration.id.scope environment term
      · intro value
        apply successSim_stageCast program context type value
        intro castValue castSucceeded
        exact successSim_sourceStage grants capability key castValue _ _
          (bodySim declaration environment rest)
    | branch condition yes no =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      apply successSim_bind
      · exact termSafe declaration.id.scope environment condition
      · intro value
        apply recordSafe_bind
        · exact recordSafe_liftResult _
        · intro selected
          exact recordSafe_bind _ _ (bodySafe declaration environment _)
            (fun _ => bodySafe declaration environment rest)
      · exact termSim declaration.id.scope environment condition
      · intro value
        apply successSim_bind
        · exact recordSafe_liftResult _
        · intro selected
          exact recordSafe_bind _ _ (bodySafe declaration environment _)
            (fun _ => bodySafe declaration environment rest)
        · exact successSim_liftResult _
        · intro selected
          apply successSim_bind
          · exact bodySafe declaration environment _
          · exact fun _ => bodySafe declaration environment rest
          · cases selected <;> exact bodySim declaration environment _
          · exact fun _ => bodySim declaration environment rest
    | forRange index start stop loopBody =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact successSim_fail _
    | emitEvent kind payload =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact successSim_fail _
    | claimShielded kind digest =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact successSim_fail _
    | claimContractCall address entryPointHash commitment =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact successSim_fail _
    | readCell state destination ty =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact successSim_fail _
    | writeCell state ty value =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact successSim_fail _
    | readMap state destination keyTy valueTy key =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact successSim_fail _
    | readMember state destination keyTy valueTy key =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact successSim_fail _
    | writeMap state keyTy valueTy key value =>
      simp only [Noctium.Witness.eraseStages, evalBody]
      exact successSim_fail _

end Noctium.Witness.Semantics.Internal
