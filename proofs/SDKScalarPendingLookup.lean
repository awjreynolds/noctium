import proofs.SDKScalarStagedRefusal

/-! Replay the two acknowledged ScalarWitness cache replies when the first
lookup has no reply. The host owns cancellation. The synchronous Lean
recorder has no pending result, so the interrupted snapshot below is a
projection for replay, not a record emitted by the host. -/
namespace Noctium.SDKScalarPendingLookup

open Helpers Witness.Semantics SDKScalarRecording
open SDKScalarRefusal (exhausted refusal rawFailure)
open SDKScalarReplay (callsOK)

open Lean in
local macro:max "rec% " n:ident : term =>
  return mkIdent (mkPrivateNameCore `proofs.SDKScalarRecording (`Noctium.SDKScalarRecording ++ n.getId))

open Lean in
local macro:max "replay% " n:ident : term =>
  return mkIdent (mkPrivateNameCore `proofs.SDKScalarReplay (`Noctium.SDKScalarReplay ++ n.getId))

open Lean in
local macro:max "refusal% " n:ident : term =>
  return mkIdent (mkPrivateNameCore `proofs.SDKScalarRefusal (`Noctium.SDKScalarRefusal ++ n.getId))

private abbrev claim := rec% claim
private abbrev fetch := rec% fetch
private abbrev caller := rec% caller
private abbrev helper := rec% helper
private abbrev erased := Witness.eraseProgram TypedWitness.scalarProgram
private abbrev erasedClaim := {claim with body := Witness.eraseStages claim.body}
private abbrev replayProvider : Provider := fun _ => .failure "replay attempted to rerun a host provider"

/-- Only the two accepted cache replies reached the tape. The lookup has
no terminal event. -/
def acknowledged : List WitnessInvocation :=
  [rec% firstEvent, event 1 helper "read-cache" cacheRequest 1]

theorem first_lookup_after_two_cache_reads :
    (SDKScalarElaboration.extract TypedWitness.scalarProgram).map
      (fun schedule => (schedule.1.filter fun step => match step with
        | .ask .. => Bool.true
        | _ => Bool.false).take 3) =
    some [.ask caller "read-after-stage" "cache" [], .ask helper "read-cache" "cache" [],
      .ask helper "fetch-value" "lookup" [.seed]] := by
  rw [SDKScalarElaboration.expanded]
  rfl

theorem acknowledged_prefix (x seed : Fin 256) (reason : String) :
    (tape x seed).take 2 = acknowledged ∧
    SDKScalarStagedRefusal.failureTape seed reason =
      acknowledged ++ [{event 2 helper "fetch-value" (lookupRequest seed) 0 with reply := .failure reason}] := by
  exact ⟨rfl, rfl⟩

/-- Supply an interrupted snapshot to replay with the host cancellation
label and the acknowledged prefix. -/
def interrupted (x seed : Fin 256) : RecordedInvocation :=
  refusal x seed "cancelled" acknowledged

private theorem selected (bindings : List WitnessCallBinding) (layout : callsOK bindings = Bool.true)
    (x seed : Fin 256) (requireComplete : _root_.Bool) :
    Witness.Semantics.Internal.selectGuardedCalls TypedWitness.scalarProgram ctx (inputs x seed) bindings acknowledged requireComplete =
      .ok (bindings, []) := by
  unfold callsOK at layout
  split at layout
  · rfl
  · contradiction

private theorem incompleteInputs (bindings : List WitnessCallBinding)
    (layout : callsOK bindings = Bool.true) (x seed : Fin 256) :
    Witness.Semantics.Internal.replayTapeInputs TypedWitness.scalarProgram ctx (inputs x seed) bindings acknowledged Bool.false =
      .ok [] := by
  rw [Witness.Semantics.Internal.replayTapeInputs.eq_def]
  simp only [selected _ layout, Bind.bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
  unfold callsOK at layout
  split at layout
  · rfl
  · contradiction

abbrev missingBindings : String := "successful source execution did not consume every native witness binding"

private theorem completeInputsRejected (bindings : List WitnessCallBinding)
    (layout : callsOK bindings = Bool.true) (x seed : Fin 256) :
    Witness.Semantics.Internal.replayTapeInputs TypedWitness.scalarProgram ctx (inputs x seed) bindings acknowledged Bool.true =
      .error missingBindings := by
  rw [Witness.Semantics.Internal.replayTapeInputs.eq_def]
  simp only [selected _ layout, Bind.bind, Except.bind, ↓reduceIte]
  unfold callsOK at layout
  split at layout
  · rfl
  · contradiction

private def replayState (path : List DeclarationId) (cursor : Nat) : MachineState :=
  {mode := .replay, path, cursor, tape := acknowledged}

set_option maxRecDepth 4096

private theorem fetchBody : fetch.body = [
    .bind "previous" (.scalar (.uint 255)) (.witnessCall "read-cache" "cache" []),
    .assert (.eq (.ref "previous") (.uint 255 1)),
    .return (some (.witnessCall "fetch-value" "lookup" [.ref "seed"]))] := rfl

private theorem fetchExhausts (seed : Fin 256) :
    Witness.Semantics.Internal.evalBody (4081 + 10) erased ctx grants replayProvider fetch
      [("seed", value seed)] fetch.body (replayState helper 1) =
        (.error exhausted, replayState helper 2) := by
  rw [fetchBody]
  have cache : Witness.Semantics.Internal.executeWitnessCall erased ctx grants replayProvider "read-cache" "cache" []
      (replayState helper 1) = (.ok (value 1), replayState helper 2) := rfl
  have lookup : Witness.Semantics.Internal.executeWitnessCall erased ctx grants replayProvider "fetch-value" "lookup" [value seed]
      (replayState helper 2) = (.error exhausted, replayState helper 2) := by
    have signature : witnessSignature erased "lookup" = .ok (rec% lookupSig) := rfl
    have coerce : Witness.Semantics.Internal.coerceArguments erased ctx (rec% lookupSig).parameters [value seed] =
        .ok [value seed] := by
      rw [Witness.Semantics.Internal.coerceArguments_eraseProgram_failure]
      exact rec% coerceArgs seed
    have valid : Witness.Semantics.Internal.validateWitnessArguments erased ctx (rec% lookupSig) [value seed] = Bool.true := by
      rw [Witness.Semantics.Internal.validateWitnessArguments_eraseProgram]
      exact rec% validateArgs seed
    simp only [Witness.Semantics.Internal.executeWitnessCall.eq_def, signature, coerce, valid, Except.mapError, Bind.bind,
      Witness.Semantics.Internal.liftResult.eq_def, ↓reduceIte]
    rfl
  have equal : Witness.Semantics.Internal.equalityPost erased.composites ctx
      [value 1, .scalar (.uint 255 1)] (replayState helper 2) =
      (.ok (.scalar (.bool Bool.true)), replayState helper 2) := rfl
  simp only [Witness.Semantics.Internal.evalBody.eq_6, Witness.Semantics.Internal.evalBody.eq_5, Witness.Semantics.Internal.evalBody.eq_8, Witness.Semantics.Internal.evalTerm.eq_16,
    Witness.Semantics.Internal.evalTerm.eq_6, Witness.Semantics.Internal.evalTerm.eq_9, Witness.Semantics.Internal.evalTerm.eq_5, Witness.Semantics.Internal.evalTerms.eq_4, Witness.Semantics.Internal.evalTerms.eq_3,
    Bind.bind, Pure.pure, cache, rec% coerce, Witness.Semantics.Internal.liftResult.eq_def, List.lookup_cons, beq_self_eq_true,
    show ("seed" == "previous") = Bool.false from rfl,
    show Witness.Semantics.Internal.canonicalScalar ctx (.uint 255 1) = Bool.true from rfl, ↓reduceIte, equal,
    Witness.Semantics.Internal.runtimeScalar.eq_def, Except.pure, lookup]

private theorem claimExhausts (x seed : Fin 256)
    (preflight : syntacticPreflight {} TypedWitness.scalarProgram = .ok ())
    (erasedPreflight : syntacticPreflight {} erased = .ok ()) :
    Witness.Semantics.Internal.evalBody 4096 erased ctx grants replayProvider erasedClaim (inputs x seed)
      erasedClaim.body (replayState caller 0) =
        (.error exhausted, replayState caller 2) := by
  have code : erasedClaim.body =
      .evaluate (.uint 255 1) ::
      .bind "afterStage" (.scalar (.uint 255)) (.witnessCall "read-after-stage" "cache" []) ::
      .assert (.eq (.ref "afterStage") (.uint 255 1)) ::
      .bind "first" (.scalar (.uint 255)) (.call "fetch" [.ref "seed"]) ::
      Witness.eraseStages (claim.body.drop 4) := by
    change Witness.eraseStages claim.body = _
    conv => lhs; rw [show claim.body =
      .stage "private" "cache/last" (.scalar (.uint 255)) (.uint 255 1) ::
      .bind "afterStage" (.scalar (.uint 255)) (.witnessCall "read-after-stage" "cache" []) ::
      .assert (.eq (.ref "afterStage") (.uint 255 1)) ::
      .bind "first" (.scalar (.uint 255)) (.call "fetch" [.ref "seed"]) ::
      claim.body.drop 4 from rfl]
    simp only [Witness.eraseStages]
  have cache : Witness.Semantics.Internal.executeWitnessCall erased ctx grants replayProvider "read-after-stage" "cache" []
      (replayState caller 0) = (.ok (value 1), replayState caller 1) := rfl
  have equal : Witness.Semantics.Internal.equalityPost erased.composites ctx
      [value 1, .scalar (.uint 255 1)] (replayState caller 1) =
      (.ok (.scalar (.bool Bool.true)), replayState caller 1) := rfl
  have call : Witness.Semantics.Internal.evalTerm 4092 erased ctx grants replayProvider
      claim.id.scope (("afterStage", value 1) :: inputs x seed)
      (.call "fetch" [.ref "seed"]) (replayState caller 1) =
      (.error exhausted, replayState caller 2) := by
    have target : (Helpers.resolve erased erasedClaim.id.scope "fetch"
        [Witness.Semantics.Internal.resultTypeOfRuntime (value seed)]).mapError (·.message) = .ok fetch := by
      change (Helpers.resolve erased claim.id.scope "fetch" [.scalar (.uint 255)]).mapError _ = _
      have erasedResolve := Witness.Semantics.Internal.resolve_eraseProgram {} TypedWitness.scalarProgram
        claim.id.scope "fetch" [.scalar (.uint 255)] {} preflight erasedPreflight
      unfold Helpers.resolve at *
      rw [erasedResolve]
      change ((Helpers.resolve TypedWitness.scalarProgram claim.id.scope "fetch" [.scalar (.uint 255)]).map
        (fun declaration => {declaration with body := Witness.eraseStages declaration.body})).mapError _ = _
      rw [rec% resolveFetch preflight]
      have body : Witness.eraseStages fetch.body = fetch.body := by
        rw [fetchBody]
        simp only [Witness.eraseStages]
      change Except.ok {fetch with body := Witness.eraseStages fetch.body} = Except.ok fetch
      rw [body]
    have env : Witness.Semantics.Internal.helperEnvironment erased ctx fetch [value seed] = .ok [("seed", value seed)] := by
      change Witness.Semantics.Internal.helperEnvironment erased ctx {fetch with body := Witness.eraseStages fetch.body} [value seed] = _
      rw [Witness.Semantics.Internal.helperEnvironment_eraseProgram]
      exact rec% fetchEnv seed
    simp only [Witness.Semantics.Internal.evalTerm.eq_17, Witness.Semantics.Internal.evalTerm.eq_6, Witness.Semantics.Internal.evalTerms.eq_4, Witness.Semantics.Internal.evalTerms.eq_3,
      Bind.bind, Pure.pure,
      show (("afterStage", value 1) :: inputs x seed).lookup "seed" = some (value seed) from rfl,
      List.map_cons, List.map_nil, Witness.Semantics.Internal.liftResult.eq_def, target, env, Witness.Semantics.Internal.get.eq_def]
    change Witness.Semantics.Internal.withCallPath helper (Witness.Semantics.Internal.evalBody (4081 + 10) erased ctx grants replayProvider
      fetch [("seed", value seed)] fetch.body) (replayState caller 1) = _
    simp only [Witness.Semantics.Internal.withCallPath.eq_def, show {(replayState caller 1) with path := helper} =
      replayState helper 1 from rfl, fetchExhausts seed]
    rfl
  have evaluated : Witness.Semantics.Internal.evalBody 4096 erased ctx grants replayProvider erasedClaim (inputs x seed)
      erasedClaim.body (replayState caller 0) =
    Witness.Semantics.Internal.evalBody 4095 erased ctx grants replayProvider erasedClaim (inputs x seed)
      (erasedClaim.body.drop 1) (replayState caller 0) := by
    rw [code, Witness.Semantics.Internal.evalBody.eq_7, Witness.Semantics.Internal.evalTerm.eq_5]
    rfl
  rw [evaluated, code, List.drop_succ_cons, List.drop_zero]
  simp only [Bind.bind, Pure.pure, Witness.Semantics.Internal.evalBody.eq_6, Witness.Semantics.Internal.evalTerm.eq_16, Witness.Semantics.Internal.evalTerms.eq_3,
    cache, rec% coerce, Witness.Semantics.Internal.liftResult.eq_def, Witness.Semantics.Internal.evalBody.eq_8, Witness.Semantics.Internal.evalTerm.eq_9,
    Witness.Semantics.Internal.evalTerms.eq_4, Witness.Semantics.Internal.evalTerm.eq_6, List.lookup_cons, beq_self_eq_true,
    Witness.Semantics.Internal.evalTerm.eq_5, show Witness.Semantics.Internal.canonicalScalar ctx (.uint 255 1) = Bool.true from rfl,
    ↓reduceIte, equal, Witness.Semantics.Internal.runtimeScalar.eq_def, Except.pure, call]

/-- The production replay consumes the cache replies and exhausts the tape
before receiving a lookup reply. The erased report has no inputs, staged
state or journal. Its error differs from the host cancellation label. -/
theorem interrupted_replay (gates : SDKScalarReplay.checked = Bool.true) (x seed : Fin 256) :
    Witness.Semantics.Internal.runReplay {} 4096 ctx (interrupted x seed) (inputs x seed) =
      .ok (rawFailure exhausted acknowledged) ∧
    replayInvocation {} 4096 ctx (interrupted x seed) (inputs x seed) = .error differingReplay := by
  obtain ⟨ready, erasedPreflight, a, ha, layout⟩ := refusal% gates_cases gates
  have run : Witness.Semantics.Internal.runReplay {} 4096 ctx (interrupted x seed) (inputs x seed) =
      .ok (rawFailure exhausted acknowledged) := by
    simp only [Witness.Semantics.Internal.runReplay, interrupted, refusal, recordFor, ha,
      show (ctx.modulus == Field.modulus) = Bool.true from rfl,
      show ¬ (4096 > ({} : Helpers.Limits).maxExecutionSteps) from by decide,
      rec% schemaOfAdmission a ha, rec% normalize, replay% identical,
      incompleteInputs _ layout x seed, Witness.Semantics.Internal.entrypoint_eraseProgram, Witness.Semantics.Internal.entryEnvironment_eraseProgram,
      rec% entered, rec% environment, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure,
      ↓reduceIte]
    simp only [show Witness.Semantics.Internal.evalBody 4096 erased ctx grants replayProvider erasedClaim (inputs x seed)
        erasedClaim.body {mode := .replay, tape := acknowledged, path := [claim.id]} =
        (.error exhausted, replayState caller 2) from
        claimExhausts x seed (refusal% preflight ready) erasedPreflight]
    rfl
  refine ⟨run, ?_⟩
  rw [replayInvocation, run]
  rfl

/-- A claimed successful source result cannot turn the same two cache
replies into a completed witness input map. -/
theorem premature_completion_rejected (gates : SDKScalarReplay.checked = Bool.true)
    (x seed : Fin 256) (result : RuntimeValue) :
    let inv := interrupted x seed
    replayInvocation {} 4096 ctx {inv with observation := {inv.observation with result := .success result}}
      (inputs x seed) = .error missingBindings := by
  obtain ⟨_, _, a, ha, layout⟩ := refusal% gates_cases gates
  simp only [replayInvocation, Witness.Semantics.Internal.runReplay, interrupted, refusal, recordFor, ha,
    show (ctx.modulus == Field.modulus) = Bool.true from rfl,
    show ¬ (4096 > ({} : Helpers.Limits).maxExecutionSteps) from by decide,
    rec% schemaOfAdmission a ha, rec% normalize, replay% identical, completeInputsRejected _ layout x seed,
    Bind.bind, Except.bind, ↓reduceIte]

theorem interrupted_no_frame (gates : SDKScalarReplay.checked = Bool.true) (x seed : Fin 256) :
    ((replayInvocation {} 4096 ctx (interrupted x seed) (inputs x seed)).toOption.bind
      (SDKScalarElaborationJoin.frame? x seed)) = none := by
  rw [(interrupted_replay gates x seed).2]
  rfl

end Noctium.SDKScalarPendingLookup
