import Noctium.Witness.Semantics.ErasedProgram

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem successSim_getWithCallPath {α : Type} (id : DeclarationId)
    (sourceBody replayBody : MachineM α) (simulation : SuccessSim sourceBody replayBody) :
    SuccessSim
      (get >>= fun state => withCallPath (state.path ++ [id]) sourceBody)
      (get >>= fun state => withCallPath (state.path ++ [id]) replayBody) := by
  intro source replay value sourceFinal frozen relation sourceRun finalPrefix
  have relationOriginal := relation
  rcases relation with ⟨sourceMode, replayMode, sourceCursor, replayCursor,
    pathEq, replayTape, initialPrefix⟩
  let callPath := source.path ++ [id]
  have sourceCallRun : withCallPath callPath sourceBody source = (.ok value, sourceFinal) := by
    simpa [callPath, get, machineMMonad, Monad.toBind, Bind.bind] using sourceRun
  have enteredRelation : ReplayStateRelation frozen {source with path := callPath}
      {replay with path := callPath} := by
    exact ⟨sourceMode, replayMode, sourceCursor, replayCursor, rfl, replayTape, initialPrefix⟩
  obtain ⟨replayFinal, replayCallRun, finalRelation, storeFrame, journalFrame⟩ :=
    successSim_withCallPath callPath sourceBody replayBody simulation
      source replay value sourceFinal frozen relationOriginal sourceCallRun finalPrefix
  have replayRun :
      (get >>= fun state => withCallPath (state.path ++ [id]) replayBody) replay =
        (.ok value, replayFinal) := by
    simpa [callPath, pathEq, get, machineMMonad, Monad.toBind, Bind.bind] using replayCallRun
  exact ⟨replayFinal, replayRun, finalRelation, storeFrame, journalFrame⟩

theorem resolveCall_eraseProgram_relSim (program : Program) (scope : Nat)
    (name : String) (arguments : List ResultType)
    (sourceAdmitted : Helpers.syntacticPreflight {} program = .ok ())
    (replayAdmitted : Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram program) = .ok ()) :
    SuccessRelSim (fun source replay =>
        replay = {source with body := Noctium.Witness.eraseStages source.body})
      (liftResult ((Helpers.resolve program scope name arguments).mapError (·.message)))
      (liftResult ((Helpers.resolve (Noctium.Witness.eraseProgram program) scope name arguments).mapError (·.message))) := by
  intro source replay target sourceFinal frozen relation sourceRun _
  cases resolved : Helpers.resolve program scope name arguments with
  | error diagnostic =>
      simp [liftResult, resolved] at sourceRun
      cases sourceRun.1
  | ok declaration =>
      have mappedResolved : Helpers.resolve (Noctium.Witness.eraseProgram program)
          scope name arguments = .ok
            {declaration with body := Noctium.Witness.eraseStages declaration.body} := by
        have h := resolve_eraseProgram {} program scope name arguments {}
          sourceAdmitted replayAdmitted
        change Helpers.resolve (Noctium.Witness.eraseProgram program) scope name arguments =
          (Helpers.resolve program scope name arguments).map
            (fun value => {value with body := Noctium.Witness.eraseStages value.body}) at h
        rw [resolved] at h
        simp only [Except.map] at h
        exact h
      have sourcePair : ((Except.ok declaration : Except String Declaration), source) =
          ((Except.ok target : Except String Declaration), sourceFinal) := by
        simpa [liftResult, resolved, Except.mapError] using sourceRun
      have targetEq : target = declaration := by
        have h := Except.ok.inj (congrArg Prod.fst sourcePair)
        exact h.symm
      have finalEq : sourceFinal = source := (congrArg Prod.snd sourcePair).symm
      subst target
      subst sourceFinal
      refine ⟨{declaration with body := Noctium.Witness.eraseStages declaration.body},
        replay, rfl, ?_, relation, rfl, rfl⟩
      simp [liftResult, mappedResolved, Except.mapError]

theorem evalTerm_call_successSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants)
    (sourceProvider replayProvider : Provider) (scope : Nat)
    (environment : List (String × RuntimeValue)) (name : String) (arguments : List Term)
    (sourceAdmitted : Helpers.syntacticPreflight {} program = .ok ())
    (replayAdmitted : Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram program) = .ok ())
    (termsSafe : ∀ terms, RecordSafe
      (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termsSim : ∀ terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms))
    (bodySafe : ∀ declaration callEnvironment body, RecordSafe
      (evalBody fuel program context grants sourceProvider declaration callEnvironment body))
    (bodySim : ∀ declaration callEnvironment body, SuccessSim
      (evalBody fuel program context grants sourceProvider declaration callEnvironment body)
      (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
        {declaration with body := Noctium.Witness.eraseStages declaration.body}
        callEnvironment (Noctium.Witness.eraseStages body))) :
    SuccessSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.call name arguments))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program)
        context grants replayProvider scope environment (.call name arguments)) := by
  simp only [evalTerm]
  apply successSim_bind
  · exact termsSafe arguments
  · intro values
    apply recordSafe_bind
    · exact recordSafe_liftResult
        ((Helpers.resolve program scope name (values.map resultTypeOfRuntime)).mapError (·.message))
    · intro target
      apply recordSafe_bind
      · exact recordSafe_liftResult (helperEnvironment program context target values)
      · intro helperEnv
        apply recordSafe_bind
        · exact recordSafe_get
        · intro state
          exact recordSafe_withCallPath (state.path ++ [target.id])
            (evalBody fuel program context grants sourceProvider target helperEnv target.body)
            (bodySafe target helperEnv target.body)
  · exact termsSim arguments
  · intro values
    apply successRelSim_bind
      (fun sourceTarget replayTarget =>
        replayTarget = {sourceTarget with body := Noctium.Witness.eraseStages sourceTarget.body})
    · exact recordSafe_liftResult
        ((Helpers.resolve program scope name (values.map resultTypeOfRuntime)).mapError (·.message))
    · intro target
      apply recordSafe_bind
      · exact recordSafe_liftResult (helperEnvironment program context target values)
      · intro helperEnv
        apply recordSafe_bind
        · exact recordSafe_get
        · intro state
          exact recordSafe_withCallPath (state.path ++ [target.id])
            (evalBody fuel program context grants sourceProvider target helperEnv target.body)
            (bodySafe target helperEnv target.body)
    · exact resolveCall_eraseProgram_relSim program scope name
        (values.map resultTypeOfRuntime) sourceAdmitted replayAdmitted
    · intro target replayTarget targetRelated
      subst replayTarget
      have helperEnvEq := helperEnvironment_eraseProgram program context target values
      rw [helperEnvEq]
      apply successSim_bind
      · exact recordSafe_liftResult (helperEnvironment program context target values)
      · intro helperEnv
        apply recordSafe_bind
        · exact recordSafe_get
        · intro state
          exact recordSafe_withCallPath (state.path ++ [target.id])
            (evalBody fuel program context grants sourceProvider target helperEnv target.body)
            (bodySafe target helperEnv target.body)
      · exact successSim_liftResult (helperEnvironment program context target values)
      · intro helperEnv
        exact successSim_getWithCallPath target.id
          (evalBody fuel program context grants sourceProvider target helperEnv target.body)
          (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
            {target with body := Noctium.Witness.eraseStages target.body}
            helperEnv (Noctium.Witness.eraseStages target.body))
          (bodySim target helperEnv target.body)

end Noctium.Witness.Semantics.Internal
