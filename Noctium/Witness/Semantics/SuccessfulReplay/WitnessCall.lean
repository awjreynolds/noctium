import Noctium.Witness.Semantics.ErasedProgram

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem executeWitnessCall_eraseProgram (program : Program) (context : EvalContext)
    (grants : HostGrants) (provider : Provider) (site name : String)
    (arguments : List RuntimeValue) :
    executeWitnessCall (Noctium.Witness.eraseProgram program) context grants provider site name arguments =
      executeWitnessCall program context grants provider site name arguments := by
  rfl

private theorem executeWitnessCallMode_eraseProgram (program : Program) (context : EvalContext)
    (provider : Provider) (site name : String) (signature : WitnessSignature)
    (arguments : List RuntimeValue) :
    executeWitnessCallMode (Noctium.Witness.eraseProgram program) context provider site name signature arguments =
      executeWitnessCallMode program context provider site name signature arguments := by
  rfl

end Noctium.Witness.Semantics.Internal

namespace Noctium.Witness.Semantics
open Helpers Internal

deriving instance ReflBEq for Foreign.Curve, Foreign.Kind, Foreign.Point

deriving instance ReflBEq for Ty, Noctium.Value, Helpers.DeclarationId, Helpers.ResultType, RuntimeValue

end Noctium.Witness.Semantics

namespace Noctium.Witness.Semantics.Internal
open Helpers

private theorem sameRuntimeValues_refl (arguments : List RuntimeValue) :
    sameRuntimeValues arguments arguments = true := by
  induction arguments with
  | nil => rfl
  | cons head tail ih => simpa [sameRuntimeValues] using ih

theorem sameInvocation_record (ordinal : Nat) (path : List DeclarationId)
    (site : String) (signature : WitnessSignature) (arguments : List RuntimeValue)
    (reply : WitnessReply) :
    sameInvocation ordinal path site signature arguments {
      ordinal, site, name := signature.name, path, operation := signature.operation,
      capability := signature.capability, privateKey := signature.privateKey,
      resultType := signature.result, arguments, reply} = true := by
  simp [sameInvocation, sameRuntimeValues_refl]

theorem frozen_recorded_event_lookup (source : MachineState)
    (event : WitnessInvocation) (tail frozen : List WitnessInvocation)
    (cursor : source.cursor = source.tape.length)
    (hfrozen : frozen = (source.tape ++ [event]) ++ tail) :
    frozen[source.cursor]? = some event := by
  rw [hfrozen, cursor, List.append_assoc]
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem witnessSignature_name (program : Program) (name : String)
    (signature : WitnessSignature)
    (found : Helpers.witnessSignature program name = .ok signature) :
    signature.name = name := by
  unfold Helpers.witnessSignature at found
  cases lookup : program.witnesses.find? (fun candidate => candidate.name == name) with
  | none =>
    simp only [lookup] at found
    change (Except.error _ : Except Diagnostic WitnessSignature) = .ok signature at found
    cases found
  | some candidate =>
    simp only [lookup] at found
    change Except.ok candidate = Except.ok signature at found
    cases found
    have matched : (signature.name == name) = true :=
      List.find?_some (p := fun (candidate : WitnessSignature) => candidate.name == name) lookup
    exact eq_of_beq matched

private theorem sameInvocation_actual_record (program : Program)
    (name : String) (signature : WitnessSignature)
    (found : Helpers.witnessSignature program name = .ok signature)
    (ordinal : Nat) (path : List DeclarationId) (site : String)
    (arguments : List RuntimeValue) (reply : WitnessReply) :
    sameInvocation ordinal path site signature arguments {
      ordinal, site, name, path, operation := signature.operation,
      capability := signature.capability, privateKey := signature.privateKey,
      resultType := signature.result, arguments, reply} = true := by
  have matchingName := witnessSignature_name program name signature found
  subst name
  exact sameInvocation_record ordinal path site signature arguments reply

private theorem recordWitnessCall_success (program : Program) (context : EvalContext)
    (provider : Provider) (site name : String) (signature : WitnessSignature)
    (arguments : List RuntimeValue) (state : MachineState) (rawReply : WitnessReply)
    (providerOk : providerReply provider signature {
      name := signature.name, operation := signature.operation, capability := signature.capability,
      privateKey := signature.privateKey, stagedState := state.stagedState, arguments} = .ok rawReply)
    (providerValid : ∀ value, rawReply = .value value →
      runtimeMatches program context signature.result value = true) :
    let event : WitnessInvocation := WitnessInvocation.mk state.cursor site name state.path
      signature.operation signature.capability signature.privateKey signature.result arguments
      (normalizedReply program context signature rawReply);
    (recordWitnessCall program context provider site name signature arguments state) state =
      (witnessValue program context signature (normalizedReply program context signature rawReply))
        {state with tape := state.tape ++ [event], cursor := state.cursor + 1} := by
  cases rawReply with
  | failure message =>
      simp [recordWitnessCall, sourceProviderReply, providerReplyState, providerOk,
        recordEvent, modify, witnessValue, Bind.bind]
  | value value =>
      have valid := providerValid value rfl
      simp [recordWitnessCall, sourceProviderReply, providerReplyState, providerOk, valid,
        recordEvent, modify, witnessValue, Bind.bind]

theorem review_relation_consume (frozen : List WitnessInvocation)
    (source replay : MachineState) (event : WitnessInvocation)
    (relation : ReplayStateRelation frozen source replay)
    (frozenPrefix : ∃ tail, frozen = (source.tape ++ [event]) ++ tail) :
    ReplayStateRelation frozen
      {source with tape := source.tape ++ [event], cursor := source.cursor + 1}
      {replay with cursor := replay.cursor + 1} := by
  rcases relation with ⟨sourceMode, replayMode, sourceCursor, replayCursor,
    path, replayTape, _⟩
  exact ⟨sourceMode, replayMode, by simp [sourceCursor], congrArg (fun cursor => cursor + 1) replayCursor,
    path, replayTape, frozenPrefix⟩

private theorem executeWitnessCallMode_successSim (program : Program) (context : EvalContext)
    (sourceProvider replayProvider : Provider) (site name : String)
    (signature : WitnessSignature) (arguments : List RuntimeValue)
    (signatureName : signature.name = name) :
    SuccessSim
      (executeWitnessCallMode program context sourceProvider site name signature arguments)
      (executeWitnessCallMode program context replayProvider site name signature arguments) := by
  intro source replay value sourceFinal frozen relation sourceRun finalPrefix
  have relationOriginal := relation
  rcases relation with ⟨sourceMode, replayMode, sourceCursor, replayCursor,
    path, replayTape, initialPrefix⟩
  have sourceRunRecord :
      (recordWitnessCall program context sourceProvider site name signature arguments source) source =
        (.ok value, sourceFinal) := by
    simpa [executeWitnessCallMode, get, sourceMode, machineMMonad, Monad.toBind, Bind.bind] using sourceRun
  let request : ProviderRequest := {
    name := signature.name, operation := signature.operation, capability := signature.capability,
    privateKey := signature.privateKey, stagedState := source.stagedState, arguments}
  cases providerResult : providerReply sourceProvider signature request with
  | error providerError =>
      have impossible : False := by
        have resultEq := congrArg Prod.fst sourceRunRecord
        simp [recordWitnessCall, sourceProviderReply, providerResult, request, Bind.bind] at resultEq
      exact impossible.elim
  | ok rawReply =>
      let normalized := normalizedReply program context signature rawReply
      let event : WitnessInvocation := WitnessInvocation.mk source.cursor site name source.path
        signature.operation signature.capability signature.privateKey signature.result arguments normalized
      let sourceAfter : MachineState := {
        source with tape := source.tape ++ [event], cursor := source.cursor + 1}
      have providerValid : ∀ value, rawReply = .value value →
          runtimeMatches program context signature.result value = true := by
        intro rawValue rawEq
        subst rawReply
        by_cases valid : runtimeMatches program context signature.result rawValue = true
        · exact valid
        · have impossible := congrArg Prod.fst sourceRunRecord
          simp [recordWitnessCall, sourceProviderReply, providerReplyState, providerResult,
            request, valid, normalizedReply, recordEvent, modify, witnessValue, Bind.bind] at impossible
          cases impossible
      have recordedStep := recordWitnessCall_success program context sourceProvider site name signature
        arguments source rawReply providerResult providerValid
      have normalizedRun :
          (witnessValue program context signature normalized) sourceAfter = (.ok value, sourceFinal) := by
        rw [recordedStep] at sourceRunRecord
        simpa [event, normalized, sourceAfter] using sourceRunRecord
      cases normalizedAgain : normalizedReply program context signature normalized with
      | failure message =>
          simp [witnessValue, normalizedAgain, fail] at normalizedRun
      | value normalizedValue =>
          simp [witnessValue, normalizedAgain] at normalizedRun
          have pairEq := Prod.mk.inj normalizedRun
          have outputEq : normalizedValue = value := by injection pairEq.1
          subst normalizedValue
          have finalStateEq : sourceFinal = sourceAfter := pairEq.2.symm
          subst sourceFinal
          rcases finalPrefix with ⟨tail, frozenAppend⟩
          have frozenEvent : frozen = (source.tape ++ [event]) ++ tail := by
            simpa [sourceAfter] using frozenAppend
          have eventAtCursor := frozen_recorded_event_lookup source event tail frozen sourceCursor frozenEvent
          have eventAtReplayCursor : replay.tape[replay.cursor]? = some event := by
            rw [replayTape, replayCursor]
            exact eventAtCursor
          have invocationMatches :
              sameInvocation replay.cursor replay.path site signature arguments event = true := by
            rw [replayCursor, path]
            subst name
            simpa [event, normalized] using
              sameInvocation_record source.cursor source.path site signature arguments normalized
          have replayRun :
              (executeWitnessCallMode program context replayProvider site name signature arguments) replay =
                (.ok value, {replay with cursor := replay.cursor + 1}) := by
            simp [executeWitnessCallMode, replayWitnessCall, get, replayMode,
              eventAtReplayCursor, invocationMatches, modify, witnessValue, normalizedAgain,
              event, normalized, Bind.bind] <;> rfl
          have finalRelation := review_relation_consume frozen source replay event relationOriginal ⟨tail, frozenEvent⟩
          exact ⟨{replay with cursor := replay.cursor + 1}, by simpa [event, normalized, normalizedAgain] using replayRun,
            finalRelation, rfl, rfl⟩

private theorem authorizeSignature_successSim (grants : HostGrants)
    (signature : WitnessSignature) :
    SuccessSim (authorizeSignature grants signature) (authorizeSignature grants signature) := by
  intro source replay value sourceFinal frozen relation sourceRun _
  cases authorized : authorizedProvider grants signature with
  | false => simp [authorizeSignature, authorized, fail] at sourceRun
  | true =>
      simp [authorizeSignature, authorized] at sourceRun
      cases sourceRun
      cases value
      exact ⟨replay, by simp [authorizeSignature, authorized, Pure.pure],
        relation, rfl, rfl⟩

def executeWitnessCallAfterSignature (program : Program) (context : EvalContext)
    (grants : HostGrants) (provider : Provider) (site name : String)
    (signature : WitnessSignature) (arguments : List RuntimeValue) : MachineM RuntimeValue := do
  authorizeSignature grants signature
  let coerced ← liftResult (coerceArguments program context signature.parameters arguments)
  unless validateWitnessArguments program context signature coerced do
    fail "typed witness argument binding mismatch"
  executeWitnessCallMode program context provider site name signature coerced

private def witnessSignatureBinding (name : String)
    (source replay : WitnessSignature) : Prop := source = replay ∧ source.name = name

private theorem witnessSignatureLookup_relSim (program : Program) (name : String) :
    SuccessRelSim (witnessSignatureBinding name)
      (liftResult ((Helpers.witnessSignature program name).mapError (·.message)))
      (liftResult ((Helpers.witnessSignature (Noctium.Witness.eraseProgram program) name).mapError (·.message))) := by
  intro source replay value sourceFinal frozen relation sourceRun _
  cases found : Helpers.witnessSignature program name with
  | error diagnostic =>
      unfold liftResult at sourceRun
      rw [found] at sourceRun
      simp [Except.mapError] at sourceRun
  | ok signature =>
      unfold liftResult at sourceRun
      rw [found] at sourceRun
      simp [Except.mapError] at sourceRun
      have signatureEq : signature = value := by
        exact sourceRun.1
      have finalEq : source = sourceFinal := by
        exact sourceRun.2
      subst value
      subst sourceFinal
      have signatureName := witnessSignature_name program name signature found
      refine ⟨signature, replay, ⟨rfl, signatureName⟩, ?_, relation, rfl, rfl⟩
      have sameLookup : Helpers.witnessSignature (Noctium.Witness.eraseProgram program) name =
          Helpers.witnessSignature program name := rfl
      rw [sameLookup, found]
      simp [liftResult, Except.mapError]

private theorem recordSafe_executeWitnessCallAfterSignature (program : Program)
    (context : EvalContext) (grants : HostGrants) (provider : Provider)
    (site name : String) (signature : WitnessSignature) (arguments : List RuntimeValue) :
    RecordSafe (executeWitnessCallAfterSignature program context grants provider site name signature arguments) := by
  unfold executeWitnessCallAfterSignature
  apply recordSafe_bind
  · exact recordSafe_authorizeSignature grants signature
  · intro _
    apply recordSafe_bind
    · exact recordSafe_liftResult (coerceArguments program context signature.parameters arguments)
    · intro coerced
      cases hvalid : validateWitnessArguments program context signature coerced with
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          change RecordSafe (fail "typed witness argument binding mismatch")
          exact recordSafe_fail _
      | true =>
          simp only
          exact recordSafe_executeWitnessCallMode program context provider site name signature coerced

private theorem executeWitnessCallAfterSignature_successSim (program : Program)
    (context : EvalContext) (grants : HostGrants)
    (sourceProvider replayProvider : Provider) (site name : String)
    (signature : WitnessSignature) (arguments : List RuntimeValue)
    (signatureName : signature.name = name) :
    SuccessSim
      (executeWitnessCallAfterSignature program context grants sourceProvider site name signature arguments)
      (executeWitnessCallAfterSignature (Noctium.Witness.eraseProgram program) context grants replayProvider site name signature arguments) := by
  unfold executeWitnessCallAfterSignature
  simp only [validateWitnessArguments_eraseProgram]
  apply successSim_bind
  · exact recordSafe_authorizeSignature grants signature
  · intro _
    apply recordSafe_bind
    · exact recordSafe_liftResult (coerceArguments program context signature.parameters arguments)
    · intro coerced
      cases valid : validateWitnessArguments program context signature coerced with
      | false =>
          change RecordSafe (fail "typed witness argument binding mismatch")
          exact recordSafe_fail _
      | true =>
          simp
          exact recordSafe_executeWitnessCallMode program context sourceProvider site name signature coerced
  · exact authorizeSignature_successSim grants signature
  · intro _
    apply successSim_bind
    · exact recordSafe_liftResult (coerceArguments program context signature.parameters arguments)
    · intro coerced
      cases valid : validateWitnessArguments program context signature coerced with
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          apply recordSafe_bind
          · exact recordSafe_fail _
          · intro _
            exact recordSafe_executeWitnessCallMode program context sourceProvider site name signature coerced
      | true =>
          simp only
          exact recordSafe_executeWitnessCallMode program context sourceProvider site name signature coerced
    · change SuccessSim
        (liftResult (coerceArguments program context signature.parameters arguments))
        (liftResult (coerceArguments program context signature.parameters arguments))
      exact successSim_liftResult _
    · intro coerced
      cases valid : validateWitnessArguments program context signature coerced with
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          apply successSim_bind
          · exact recordSafe_fail _
          · intro _
            exact recordSafe_executeWitnessCallMode program context sourceProvider site name signature coerced
          · exact successSim_fail _
          · intro _
            simpa only [executeWitnessCallMode_eraseProgram] using
              executeWitnessCallMode_successSim program context sourceProvider replayProvider site name
                signature coerced signatureName
      | true =>
          simp
          simpa only [executeWitnessCallMode_eraseProgram] using
            executeWitnessCallMode_successSim program context sourceProvider replayProvider site name
              signature coerced signatureName

private theorem executeWitnessCall_successSim (program : Program) (context : EvalContext)
    (grants : HostGrants) (sourceProvider replayProvider : Provider)
    (site name : String) (arguments : List RuntimeValue) :
    SuccessSim
      (executeWitnessCall program context grants sourceProvider site name arguments)
      (executeWitnessCall (Noctium.Witness.eraseProgram program) context grants replayProvider site name arguments) := by
  change SuccessSim
    (liftResult ((Helpers.witnessSignature program name).mapError (·.message)) >>= fun signature =>
      executeWitnessCallAfterSignature program context grants sourceProvider site name signature arguments)
    (liftResult ((Helpers.witnessSignature (Noctium.Witness.eraseProgram program) name).mapError (·.message)) >>= fun signature =>
      executeWitnessCallAfterSignature (Noctium.Witness.eraseProgram program) context grants replayProvider site name signature arguments)
  apply successRelSim_bind (witnessSignatureBinding name)
  · exact recordSafe_liftResult _
  · intro signature
    exact recordSafe_executeWitnessCallAfterSignature program context grants sourceProvider site name signature arguments
  · exact witnessSignatureLookup_relSim program name
  · intro signature replaySignature related
    rcases related with ⟨rfl, signatureName⟩
    exact executeWitnessCallAfterSignature_successSim program context grants sourceProvider replayProvider
      site name signature arguments signatureName

theorem evalTerm_witnessCall_successSim_step (fuel : Nat) (program : Program)
    (context : EvalContext) (grants : HostGrants)
    (sourceProvider replayProvider : Provider) (scope : Nat)
    (environment : List (String × RuntimeValue)) (site name : String)
    (arguments : List Term)
    (termsSafe : ∀ terms, RecordSafe (evalTerms fuel program context grants sourceProvider scope environment terms))
    (termsSim : ∀ terms, SuccessSim
      (evalTerms fuel program context grants sourceProvider scope environment terms)
      (evalTerms fuel (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment terms)) :
    SuccessSim
      (evalTerm (fuel + 1) program context grants sourceProvider scope environment (.witnessCall site name arguments))
      (evalTerm (fuel + 1) (Noctium.Witness.eraseProgram program) context grants replayProvider scope environment (.witnessCall site name arguments)) := by
  simp only [evalTerm]
  apply successSim_bind
  · exact termsSafe arguments
  · intro values
    exact recordSafe_executeWitnessCall program context grants sourceProvider site name values
  · exact termsSim arguments
  · intro values
    exact executeWitnessCall_successSim program context grants sourceProvider replayProvider site name values

end Noctium.Witness.Semantics.Internal
