import Noctium.Witness.Semantics.FailedReplay.Relation
import Noctium.Witness.Semantics.SuccessfulReplay.HelperCall

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem failureSim_getWithCallPath {α : Type} (extraPath : List DeclarationId)
    (c d : MachineM α) (simulation : FailureSim c d) :
    FailureSim
      (get >>= fun state => withCallPath (state.path ++ extraPath) c)
      (get >>= fun state => withCallPath (state.path ++ extraPath) d) := by
  intro source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
  have pathEq := relation.2.2.2.2.1
  change withCallPath (source.path ++ extraPath) c source = (.error message, sourceFinal) at sourceRun
  obtain ⟨replayFinal, replayRun, finalRelation, replayStore, replayJournal⟩ :=
    failureSim_withCallPath (source.path ++ extraPath) c d simulation
      source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
  refine ⟨replayFinal, ?_, finalRelation, replayStore, replayJournal⟩
  change withCallPath (replay.path ++ extraPath) d replay = (.error message, replayFinal)
  rw [pathEq]
  exact replayRun

private theorem failureRelSim_bind {α γ : Type}
    (related : α → α → Prop)
    (first second : MachineM α)
    (next nextReplay : α → MachineM γ)
    (firstSafe : RecordSafe first) (nextSafe : ∀ value, RecordSafe (next value))
    (firstFailure : FailureSim first second)
    (firstSuccess : SuccessRelSim related first second)
    (nextFailure : ∀ value replayValue, related value replayValue →
      FailureSim (next value) (nextReplay replayValue)) :
    FailureSim (first >>= next) (second >>= nextReplay) := by
  intro source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
  cases firstRun : first source with
  | mk firstResult middle =>
    cases firstResult with
    | error firstMessage =>
      simp only [Bind.bind, firstRun,
        Prod.mk.injEq, Except.error.injEq] at sourceRun
      rcases sourceRun with ⟨rfl, rfl⟩
      obtain ⟨replayFinal, replayFirst, finalRelation, finalStore, finalJournal⟩ :=
        firstFailure source replay firstMessage middle frozen relation initialAdmitted firstRun
          finalAdmitted finalPrefix
      refine ⟨replayFinal, ?_, finalRelation, finalStore, finalJournal⟩
      simp [Bind.bind, replayFirst]
    | ok value =>
      have middleRecord : RecordStep source middle := by
        simpa [firstRun] using firstSafe source relation.1 relation.2.2.1
      have nextRun : next value middle = (.error message, sourceFinal) := by
        simpa [machineMMonad, Monad.toBind, Bind.bind, firstRun] using sourceRun
      have finalRecord : RecordStep middle sourceFinal := by
        simpa [nextRun] using nextSafe value middle middleRecord.1 middleRecord.2.1
      have middlePrefix : ∃ tail, frozen = middle.tape ++ tail := by
        rcases finalRecord.2.2.2 with ⟨suffix, ⟨appended, _⟩⟩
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
      obtain ⟨replayValue, middleReplay, relatedValues, replayFirst,
        middleRelation, middleStore, middleJournal⟩ :=
        firstSuccess source replay value middle frozen relation firstRun middlePrefix
      obtain ⟨replayFinal, replayNext, finalRelation, finalStore, finalJournal⟩ :=
        nextFailure value replayValue relatedValues middle middleReplay message sourceFinal frozen
          middleRelation middleAdmitted nextRun finalAdmitted finalPrefix
      refine ⟨replayFinal, ?_, finalRelation, finalStore.trans middleStore,
        finalJournal.trans middleJournal⟩
      simp [Bind.bind, replayFirst, replayNext]

private theorem mapError_error {ε ε' α : Type} (f : ε → ε') (error : ε) :
    Except.mapError f (Except.error error : Except ε α) = Except.error (f error) := rfl

private theorem mapError_ok {ε ε' α : Type} (f : ε → ε') (value : α) :
    Except.mapError f (Except.ok value : Except ε α) = Except.ok value := rfl

private theorem failureSim_resolveCall (program : Program) (scope : Nat)
    (name : String) (arguments : List ResultType)
    (sourceAdmitted : Helpers.syntacticPreflight {} program = .ok ())
    (replayAdmitted : Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram program) = .ok ()) :
    FailureSim
      (liftResult ((Helpers.resolve program scope name arguments).mapError (·.message)))
      (liftResult ((Helpers.resolve (Noctium.Witness.eraseProgram program) scope name arguments).mapError (·.message))) := by
  intro source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
  have mappedResolve :
      Helpers.resolve (Noctium.Witness.eraseProgram program) scope name arguments =
        (Helpers.resolve program scope name arguments).map
          (fun declaration => {declaration with body := Noctium.Witness.eraseStages declaration.body}) := by
    have h := resolve_eraseProgram {} program scope name arguments {}
      sourceAdmitted replayAdmitted
    change Helpers.resolve (Noctium.Witness.eraseProgram program) scope name arguments =
      (Helpers.resolve program scope name arguments).map
        (fun declaration => {declaration with body := Noctium.Witness.eraseStages declaration.body}) at h
    exact h
  cases resolved : Helpers.resolve program scope name arguments with
  | error diagnostic =>
    have replayResolved : Helpers.resolve (Noctium.Witness.eraseProgram program)
        scope name arguments = .error diagnostic := by
      rw [mappedResolve, resolved]
      rfl
    have sourceResolveRun :
        liftResult ((Helpers.resolve program scope name arguments).mapError (·.message)) source =
          (.error diagnostic.message, source) := by
      rw [resolved]
      unfold liftResult
      exact congrArg (fun result : Except String Declaration => (result, source))
        (mapError_error (fun x : Noctium.Diagnostic => x.message) diagnostic)
    rw [sourceResolveRun] at sourceRun
    simp only [Prod.mk.injEq, Except.error.injEq] at sourceRun
    rcases sourceRun with ⟨rfl, rfl⟩
    refine ⟨replay, ?_, relation, rfl, rfl⟩
    rw [replayResolved]
    unfold liftResult
    exact congrArg (fun result : Except String Declaration => (result, replay))
      (mapError_error (fun x : Noctium.Diagnostic => x.message) diagnostic)
  | ok declaration =>
    have sourceResolveRun :
        liftResult ((Helpers.resolve program scope name arguments).mapError (·.message)) source =
          (.ok declaration, source) := by
      rw [resolved]
      unfold liftResult
      exact congrArg (fun result : Except String Declaration => (result, source))
        (mapError_ok (fun x : Noctium.Diagnostic => x.message) declaration)
    rw [sourceResolveRun] at sourceRun
    simp only [Prod.mk.injEq] at sourceRun
    cases sourceRun.1

private theorem failureSim_callTail (program : Program) (context : EvalContext)
    (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (arguments : List RuntimeValue) (name : String)
    (sourceAdmitted : Helpers.syntacticPreflight {} program = .ok ())
    (replayAdmitted : Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram program) = .ok ())
    (bodySafe : ∀ declaration callEnvironment body, RecordSafe
      (evalBody fuel program context grants sourceProvider declaration callEnvironment body))
    (bodyFailure : ∀ declaration callEnvironment body, FailureSim
      (evalBody fuel program context grants sourceProvider declaration callEnvironment body)
      (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
        {declaration with body := Noctium.Witness.eraseStages declaration.body}
        callEnvironment (Noctium.Witness.eraseStages body))) :
    FailureSim
      (do
        let target ← liftResult ((Helpers.resolve program scope name (arguments.map resultTypeOfRuntime)).mapError (·.message))
        let helperEnv ← liftResult (helperEnvironment program context target arguments)
        let state ← get
        withCallPath (state.path ++ [target.id])
          (evalBody fuel program context grants sourceProvider target helperEnv target.body))
      (do
        let target ← liftResult ((Helpers.resolve (Noctium.Witness.eraseProgram program) scope name
          (arguments.map resultTypeOfRuntime)).mapError (·.message))
        let helperEnv ← liftResult
          (helperEnvironment (Noctium.Witness.eraseProgram program) context target arguments)
        let state ← get
        withCallPath (state.path ++ [target.id])
          (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
            target helperEnv target.body)) := by
  apply failureRelSim_bind
    (related := fun sourceTarget replayTarget =>
      replayTarget = {sourceTarget with body := Noctium.Witness.eraseStages sourceTarget.body})
  · exact recordSafe_liftResult
      ((Helpers.resolve program scope name (arguments.map resultTypeOfRuntime)).mapError (·.message))
  · intro target
    apply recordSafe_bind
    · exact recordSafe_liftResult (helperEnvironment program context target arguments)
    · intro helperEnv
      apply recordSafe_bind
      · exact recordSafe_get
      · intro state
        exact recordSafe_withCallPath (state.path ++ [target.id])
          (evalBody fuel program context grants sourceProvider target helperEnv target.body)
          (bodySafe target helperEnv target.body)
  · exact failureSim_resolveCall program scope name
      (arguments.map resultTypeOfRuntime) sourceAdmitted replayAdmitted
  · exact resolveCall_eraseProgram_relSim program scope name
      (arguments.map resultTypeOfRuntime) sourceAdmitted replayAdmitted
  · intro target replayTarget targetRelated
    subst replayTarget
    have helperEnvEq := helperEnvironment_eraseProgram program context target arguments
    apply failureSim_bind
    · exact recordSafe_liftResult (helperEnvironment program context target arguments)
    · intro helperEnv
      apply recordSafe_bind
      · exact recordSafe_get
      · intro state
        exact recordSafe_withCallPath (state.path ++ [target.id])
          (evalBody fuel program context grants sourceProvider target helperEnv target.body)
          (bodySafe target helperEnv target.body)
    · simpa [helperEnvEq] using failureSim_liftResult
        (helperEnvironment program context target arguments)
    · simp [helperEnvEq]
    · intro helperEnv
      exact failureSim_getWithCallPath [target.id]
        (evalBody fuel program context grants sourceProvider target helperEnv target.body)
        (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
          {target with body := Noctium.Witness.eraseStages target.body}
          helperEnv (Noctium.Witness.eraseStages target.body))
        (bodyFailure target helperEnv target.body)

theorem evalTerm_call_failureSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants)
    (sourceProvider replayProvider : Provider) (scope : Nat)
    (environment : List (String × RuntimeValue)) (name : String) (arguments : List Term)
    (sourceAdmitted : Helpers.syntacticPreflight {} program = .ok ())
    (replayAdmitted : Helpers.syntacticPreflight {} (Noctium.Witness.eraseProgram program) = .ok ())
    (termsSafe : ∀ terms, RecordSafe
      (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termsSuccess : ∀ terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms))
    (termsFailure : ∀ terms, FailureSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms))
    (bodySafe : ∀ declaration callEnvironment body, RecordSafe
      (evalBody fuel program context grants sourceProvider declaration callEnvironment body))
    (bodyFailure : ∀ declaration callEnvironment body, FailureSim
      (evalBody fuel program context grants sourceProvider declaration callEnvironment body)
      (evalBody fuel (Noctium.Witness.eraseProgram program) context grants replayProvider
        {declaration with body := Noctium.Witness.eraseStages declaration.body}
        callEnvironment (Noctium.Witness.eraseStages body))) :
    FailureSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.call name arguments))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program)
        context grants replayProvider scope environment (.call name arguments)) := by
  simp only [evalTerm]
  apply failureSim_bind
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
  · exact termsFailure arguments
  · exact termsSuccess arguments
  · intro values
    exact failureSim_callTail program context grants sourceProvider replayProvider
      scope values name sourceAdmitted replayAdmitted bodySafe bodyFailure

end Noctium.Witness.Semantics.Internal
