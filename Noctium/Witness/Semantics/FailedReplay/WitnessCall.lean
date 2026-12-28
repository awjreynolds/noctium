import Noctium.Witness.Semantics.FailedReplay.Relation
import Noctium.Witness.Semantics.SuccessfulReplay.WitnessCall

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem terminalProviderFailure_replays
    (program replayProgram : Program) (context : EvalContext)
    (sourceProvider replayProvider : Provider) (site name : String)
    (signature : WitnessSignature) (arguments : List RuntimeValue)
    (signatureName : signature.name = name)
    (source replay : MachineState) (message : String)
    (event : WitnessInvocation)
    (eventDefinition : event = WitnessInvocation.mk source.cursor site name source.path
      signature.operation signature.capability signature.privateKey signature.result arguments
      (.failure message))
    (frozen tail : List WitnessInvocation)
    (relation : ReplayStateRelation frozen source replay)
    (providerAccepted : providerReply sourceProvider signature {
      name := signature.name, operation := signature.operation, capability := signature.capability,
      privateKey := signature.privateKey, stagedState := source.stagedState, arguments} =
      .ok (.failure message))
    (frozenPrefix : frozen = (source.tape ++ [event]) ++ tail) :
    let sourceAfter := {source with tape := source.tape ++ [event], cursor := source.cursor + 1};
    let replayAfter := {replay with cursor := replay.cursor + 1};
    executeWitnessCallMode program context sourceProvider site name signature arguments source =
        (.error message, sourceAfter) ∧
      executeWitnessCallMode replayProgram context replayProvider site name signature arguments replay =
        (.error message, replayAfter) ∧
      ReplayStateRelation frozen sourceAfter replayAfter ∧
      replayAfter.stagedState = replay.stagedState ∧ replayAfter.journal = replay.journal := by
  dsimp only
  have relationOriginal := relation
  rcases relation with ⟨sourceMode, replayMode, sourceCursor, replayCursor,
    path, replayTape, initialPrefix⟩
  have recorded :
      recordWitnessCall program context sourceProvider site name signature arguments source source =
        (.error message, {source with tape := source.tape ++ [event], cursor := source.cursor + 1}) := by
    simp [recordWitnessCall, sourceProviderReply, providerReplyState, providerAccepted,
      recordEvent, modify, witnessValue, normalizedReply, fail, Bind.bind, eventDefinition]
  have lookup : replay.tape[replay.cursor]? = some event := by
    rw [replayTape, replayCursor]
    exact frozen_recorded_event_lookup source event tail frozen sourceCursor frozenPrefix
  have matching : sameInvocation replay.cursor replay.path site signature arguments event = true := by
    rw [eventDefinition, replayCursor, path]
    simpa only [signatureName] using
      sameInvocation_record source.cursor source.path site signature arguments (.failure message)
  have matchingRecord := matching
  rw [eventDefinition] at matchingRecord
  refine ⟨?_, ?_, review_relation_consume frozen source replay event relationOriginal
    ⟨tail, frozenPrefix⟩, rfl, rfl⟩
  · simpa [executeWitnessCallMode, get, sourceMode, Bind.bind] using recorded
  · simp [executeWitnessCallMode, get, replayMode, replayWitnessCall, lookup, matchingRecord,
      eventDefinition, normalizedReply, witnessValue, fail, modify, Bind.bind]

private theorem executeWitnessCallMode_failureSim (program replayProgram : Program)
    (context : EvalContext) (sourceProvider replayProvider : Provider)
    (site name : String) (signature : WitnessSignature) (arguments : List RuntimeValue)
    (signatureName : signature.name = name) :
    FailureSim
      (executeWitnessCallMode program context sourceProvider site name signature arguments)
      (executeWitnessCallMode replayProgram context replayProvider site name signature arguments) := by
  intro source replay message sourceFinal frozen relation initialAdmitted sourceRun finalAdmitted finalPrefix
  have sourceMode := relation.1
  have sourceRunRecord :
      recordWitnessCall program context sourceProvider site name signature arguments source source =
        (.error message, sourceFinal) := by
    simpa [executeWitnessCallMode, get, sourceMode, Bind.bind] using sourceRun
  let request : ProviderRequest := {
    name := signature.name, operation := signature.operation, capability := signature.capability,
    privateKey := signature.privateKey, stagedState := source.stagedState, arguments}
  cases providerResult : providerReply sourceProvider signature request with
  | error callbackError =>
      have resultState := congrArg Prod.snd sourceRunRecord
      have rejected := congrArg MachineState.boundaryRejections resultState
      simp [recordWitnessCall, sourceProviderReply, providerResult, request, Bind.bind,
        finalAdmitted] at rejected
  | ok rawReply =>
      cases rawReply with
      | value value =>
          cases valid : runtimeMatches program context signature.result value with
          | true =>
              have impossible := congrArg Prod.fst sourceRunRecord
              simp [recordWitnessCall, sourceProviderReply, providerReplyState, providerResult,
                request, valid, normalizedReply, recordEvent, modify, witnessValue, Bind.bind] at impossible
          | false =>
              have resultState := congrArg Prod.snd sourceRunRecord
              have rejected := congrArg MachineState.boundaryRejections resultState
              simp [recordWitnessCall, sourceProviderReply, providerReplyState, providerResult,
                request, valid, normalizedReply, recordEvent, modify, witnessValue, fail,
                Bind.bind, finalAdmitted] at rejected
      | failure providerMessage =>
          let event : WitnessInvocation := WitnessInvocation.mk source.cursor site name source.path
            signature.operation signature.capability signature.privateKey signature.result arguments
            (.failure providerMessage)
          let sourceAfter : MachineState := {
            source with tape := source.tape ++ [event], cursor := source.cursor + 1}
          have exactRecord :
              recordWitnessCall program context sourceProvider site name signature arguments source source =
                (.error providerMessage, sourceAfter) := by
            simp [recordWitnessCall, sourceProviderReply, providerReplyState, providerResult,
              request, normalizedReply, recordEvent, modify, witnessValue, fail, Bind.bind,
              event, sourceAfter]
          rw [exactRecord] at sourceRunRecord
          have matchedMessage := Except.error.inj (Prod.mk.inj sourceRunRecord).1
          have matchedState := (Prod.mk.inj sourceRunRecord).2
          subst message
          subst sourceFinal
          rcases finalPrefix with ⟨tail, frozenPrefix⟩
          obtain ⟨_, replayRun, finalRelation, frameStore, frameJournal⟩ :=
            terminalProviderFailure_replays program replayProgram context sourceProvider replayProvider
              site name signature arguments signatureName source replay providerMessage event rfl
              frozen tail relation providerResult frozenPrefix
          exact ⟨{replay with cursor := replay.cursor + 1}, replayRun, finalRelation,
            frameStore, frameJournal⟩

private theorem coerceArguments_eraseProgram_failure (program : Program) (context : EvalContext)
    (parameters : List WitnessParameter) (arguments : List RuntimeValue) :
    coerceArguments (Noctium.Witness.eraseProgram program) context parameters arguments =
      coerceArguments program context parameters arguments := by
  rfl

private theorem executeWitnessCallAfterSignature_failureSim (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (site name : String) (signature : WitnessSignature) (arguments : List RuntimeValue)
    (signatureName : signature.name = name) :
    FailureSim
      (executeWitnessCallAfterSignature program context grants sourceProvider site name signature arguments)
      (executeWitnessCallAfterSignature (Noctium.Witness.eraseProgram program) context grants
        replayProvider site name signature arguments) := by
  unfold executeWitnessCallAfterSignature
  rw [coerceArguments_eraseProgram_failure]
  simp only [validateWitnessArguments_eraseProgram]
  cases allowed : authorizedProvider grants signature with
  | false =>
      simp only [authorizeSignature, allowed, Bool.false_eq_true, ite_false]
      change FailureSim (fail "host provider capability was not granted")
        (fail "host provider capability was not granted")
      exact failureSim_fail _
  | true =>
      simp only [authorizeSignature, allowed, ite_true]
      cases argumentResult : coerceArguments program context signature.parameters arguments with
      | error message =>
          change FailureSim (fail message) (fail message)
          exact failureSim_fail _
      | ok coerced =>
          cases valid : validateWitnessArguments program context signature coerced with
          | false =>
              simp only [liftResult, fail,
                Pure.pure, Bind.bind, valid, Bool.false_eq_true, ite_false]
              change FailureSim (fail "typed witness argument binding mismatch")
                (fail "typed witness argument binding mismatch")
              exact failureSim_fail _
          | true =>
              simpa [liftResult, fail, machineMMonad, Monad.toApplicative, Applicative.toPure, Pure.pure, Bind.bind, valid] using
                (executeWitnessCallMode_failureSim program (Noctium.Witness.eraseProgram program)
                  context sourceProvider replayProvider site name signature coerced signatureName)

private theorem executeWitnessCall_failureSim (program : Program) (context : EvalContext)
    (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (site name : String) (arguments : List RuntimeValue) :
    FailureSim
      (executeWitnessCall program context grants sourceProvider site name arguments)
      (executeWitnessCall (Noctium.Witness.eraseProgram program) context grants replayProvider site name arguments) := by
  change FailureSim
    (liftResult ((Helpers.witnessSignature program name).mapError (·.message)) >>= fun signature =>
      executeWitnessCallAfterSignature program context grants sourceProvider site name signature arguments)
    (liftResult ((Helpers.witnessSignature (Noctium.Witness.eraseProgram program) name).mapError (·.message)) >>= fun signature =>
      executeWitnessCallAfterSignature (Noctium.Witness.eraseProgram program) context grants replayProvider
        site name signature arguments)
  have sameLookup : Helpers.witnessSignature (Noctium.Witness.eraseProgram program) name =
      Helpers.witnessSignature program name := rfl
  rw [sameLookup]
  cases lookup : Helpers.witnessSignature program name with
  | error diagnostic =>
      change FailureSim (fail diagnostic.message) (fail diagnostic.message)
      exact failureSim_fail _
  | ok signature =>
      change FailureSim
        (executeWitnessCallAfterSignature program context grants sourceProvider site name signature arguments)
        (executeWitnessCallAfterSignature (Noctium.Witness.eraseProgram program) context grants
          replayProvider site name signature arguments)
      exact executeWitnessCallAfterSignature_failureSim program context grants sourceProvider replayProvider
        site name signature arguments (witnessSignature_name program name signature lookup)

theorem evalTerm_witnessCall_failureSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (scope : Nat) (environment : List (String × RuntimeValue)) (site name : String)
    (arguments : List Term)
    (termsSafe : RecordSafe (evalTerms fuel program context grants sourceProvider scope environment arguments))
    (termsSuccess : SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment arguments)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment arguments))
    (termsFailure : FailureSim
      (evalTerms fuel program context grants sourceProvider scope environment arguments)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment arguments)) :
    FailureSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.witnessCall site name arguments))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment
        (.witnessCall site name arguments)) := by
  simp only [evalTerm]
  apply failureSim_bind
  · exact termsSafe
  · intro values
    exact recordSafe_executeWitnessCall program context grants sourceProvider site name values
  · exact termsFailure
  · exact termsSuccess
  · intro values
    exact executeWitnessCall_failureSim program context grants sourceProvider replayProvider site name values

end Noctium.Witness.Semantics.Internal
