import proofs.SDKScalarElaborationJoin
import proofs.SDKScalarFinality

/-! The first lookup of ScalarWitness.claim can fail after both cache reads
observe the initial stage. This is a terminal provider reply, so recording
keeps the failing event and the diagnostic stage. Erased replay consumes that
prefix but supplies no inputs for the quoted entry. The final continuation
models the preparation boundary. Host tests exercise the actual callbacks. -/
namespace Noctium.SDKScalarStagedRefusal

open Helpers Witness.Semantics SDKScalarRecording
open SDKScalarRefusal (boundary record refusal replayFailure)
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
private abbrev active := rec% active
private abbrev first := rec% firstEvent
private abbrev second := event 1 helper "read-cache" cacheRequest 1
private abbrev runFrom := rec% runFrom

def failureTape (seed : Fin 256) (reason : String) : List WitnessInvocation :=
  [first, second, {event 2 helper "fetch-value" (lookupRequest seed) 0 with reply := .failure reason}]

private theorem lookupFailure (p : Provider) (seed : Fin 256) (reason : String)
    (failed : p (lookupRequest seed) = .failure reason) :
    Witness.Semantics.Internal.executeWitnessCall TypedWitness.scalarProgram ctx grants p "fetch-value" "lookup" [value seed]
      (active helper [first, second]) = (.error reason, active helper (failureTape seed reason)) := by
  have signature : witnessSignature TypedWitness.scalarProgram "lookup" = .ok (rec% lookupSig) := rfl
  simp only [Witness.Semantics.Internal.executeWitnessCall.eq_def, signature, Except.mapError, rec% coerceArgs, rec% validateArgs,
    Bind.bind, Witness.Semantics.Internal.liftResult.eq_def, ↓reduceIte]
  change Witness.Semantics.Internal.recordWitnessCall TypedWitness.scalarProgram ctx p "fetch-value" "lookup" (rec% lookupSig)
    [value seed] (active helper [first, second]) (active helper [first, second]) = _
  have reply : Witness.Semantics.Internal.providerReply p (rec% lookupSig) (lookupRequest seed) = .ok (.failure reason) := by
    simp only [Witness.Semantics.Internal.providerReply.eq_def]
    exact failed ▸ rfl
  simp only [Witness.Semantics.Internal.recordWitnessCall.eq_def, Witness.Semantics.Internal.sourceProviderReply.eq_def, Bind.bind,
    show (⟨(rec% lookupSig).name, (rec% lookupSig).operation, (rec% lookupSig).capability,
      (rec% lookupSig).privateKey, (active helper [first, second]).stagedState, [value seed]⟩ :
      ProviderRequest) = lookupRequest seed from rfl, reply]
  rfl

private theorem fetchFailure (p : Provider) (seed : Fin 256) (reason : String)
    (cached : p cacheRequest = .value (value 1))
    (failed : p (lookupRequest seed) = .failure reason) :
    Witness.Semantics.Internal.evalBody (4081 + 10) TypedWitness.scalarProgram ctx grants p fetch
      [("seed", value seed)] fetch.body (active helper [first]) =
      (.error reason, active helper (failureTape seed reason)) := by
  rw [show fetch.body = [
    .bind "previous" (.scalar (.uint 255)) (.witnessCall "read-cache" "cache" []),
    .assert (.eq (.ref "previous") (.uint 255 1)),
    .return (some (.witnessCall "fetch-value" "lookup" [.ref "seed"]))] from rfl]
  simp only [Witness.Semantics.Internal.evalBody.eq_6, Witness.Semantics.Internal.evalBody.eq_5, Witness.Semantics.Internal.evalBody.eq_8, Witness.Semantics.Internal.evalTerm.eq_16,
    Witness.Semantics.Internal.evalTerm.eq_6, Witness.Semantics.Internal.evalTerm.eq_9, Witness.Semantics.Internal.evalTerm.eq_5, Witness.Semantics.Internal.evalTerms.eq_4, Witness.Semantics.Internal.evalTerms.eq_3,
    Bind.bind, Pure.pure, rec% cache p "read-cache" helper [first] cached, rec% coerce,
    Witness.Semantics.Internal.liftResult.eq_def, List.lookup_cons, beq_self_eq_true,
    show ("seed" == "previous") = Bool.false from rfl,
    show Witness.Semantics.Internal.canonicalScalar ctx (.uint 255 1) = Bool.true from rfl, ↓reduceIte, rec% eqOne,
    Witness.Semantics.Internal.runtimeScalar.eq_def, Except.pure,
    show rec% push (active helper [first]) (event [first].length helper "read-cache" cacheRequest 1) =
      active helper [first, second] from rfl, lookupFailure p seed reason failed]

set_option maxRecDepth 4096

private theorem claimFailure (p : Provider) (x seed : Fin 256) (reason : String)
    (preflight : syntacticPreflight {} TypedWitness.scalarProgram = .ok ())
    (cached : p cacheRequest = .value (value 1))
    (failed : p (lookupRequest seed) = .failure reason) :
    runFrom p 0 (inputs x seed) {path := caller} =
      (.error reason, active caller (failureTape seed reason)) := by
  unfold runFrom caller
  rw [rec% beginStage, rec% readStage p x seed cached, rec% checkStage]
  change Witness.Semantics.Internal.evalBody (4096 - 3) TypedWitness.scalarProgram ctx grants p claim
    (rec% env1 x seed) (claim.body.drop 3) (active caller [first]) = _
  rw [show claim.body.drop 3 = .bind "first" (.scalar (.uint 255)) (.call "fetch" [.ref "seed"]) ::
    claim.body.drop 4 from rfl, Witness.Semantics.Internal.evalBody.eq_6]
  have callFailed : Witness.Semantics.Internal.evalTerm (4081 + 11) TypedWitness.scalarProgram ctx grants p
      claim.id.scope (rec% env1 x seed) (.call "fetch" [.ref "seed"]) (active caller [first]) =
      (.error reason, active caller (failureTape seed reason)) := by
    have target : (Helpers.resolve TypedWitness.scalarProgram claim.id.scope "fetch"
        [Witness.Semantics.Internal.resultTypeOfRuntime (value seed)]).mapError (·.message) = .ok fetch := by
      change (Helpers.resolve TypedWitness.scalarProgram claim.id.scope "fetch"
        [.scalar (.uint 255)]).mapError _ = _
      rw [rec% resolveFetch preflight]
      rfl
    simp only [Witness.Semantics.Internal.evalTerm.eq_17, Witness.Semantics.Internal.evalTerm.eq_6, Witness.Semantics.Internal.evalTerms.eq_4, Witness.Semantics.Internal.evalTerms.eq_3,
      Bind.bind, Pure.pure, show (rec% env1 x seed).lookup "seed" = some (value seed) from rfl,
      List.map_cons, List.map_nil, Witness.Semantics.Internal.liftResult.eq_def, target, rec% fetchEnv, Witness.Semantics.Internal.get.eq_def]
    change Witness.Semantics.Internal.withCallPath helper (Witness.Semantics.Internal.evalBody (4081 + 10) TypedWitness.scalarProgram ctx
      grants p fetch [("seed", value seed)] fetch.body) (active caller [first]) = _
    simp only [Witness.Semantics.Internal.withCallPath.eq_def, show {(active caller [first]) with path := helper} =
      active helper [first] from rfl, fetchFailure p seed reason cached failed]
    rfl
  simp only [Bind.bind, callFailed]

private theorem validateFailureTape (bindings : List WitnessCallBinding)
    (layout : callsOK bindings = Bool.true) (x seed : Fin 256) (reason : String) :
    Witness.Semantics.Internal.replayTapeInputs TypedWitness.scalarProgram ctx (inputs x seed)
      bindings (failureTape seed reason) Bool.false = .ok [] := by
  have selected : Witness.Semantics.Internal.selectGuardedCalls TypedWitness.scalarProgram ctx (inputs x seed)
      bindings (failureTape seed reason) Bool.false = .ok (bindings, []) := by
    unfold callsOK at layout
    split at layout
    · rfl
    · contradiction
  rw [Witness.Semantics.Internal.replayTapeInputs.eq_def]
  simp only [selected, Bind.bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
  have cache : witnessSignature TypedWitness.scalarProgram "cache" = .ok (rec% cacheSig) := rfl
  have lookup : witnessSignature TypedWitness.scalarProgram "lookup" = .ok (rec% lookupSig) := rfl
  unfold callsOK at layout
  split at layout
  · simp only [failureTape, Witness.Semantics.Internal.validateCallTape.eq_def, List.zipIdx_cons, List.zipIdx_nil,
      List.forIn_cons, List.forIn_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.reduceAdd,
      cache, lookup, Except.mapError, Bind.bind, Except.bind, event, cacheRequest, lookupRequest,
      Witness.Semantics.Internal.sameInvocation.eq_def, Witness.Semantics.Internal.sameRuntimeValues_refl, rec% validateArgs, ↓reduceIte]
    rfl
  · contradiction

private theorem replayExists (a : NativeAdmission)
    (ha : admitNativeReplay {} TypedWitness.scalarProgram "scalar" = .ok a)
    (layout : callsOK a.host.calls = Bool.true) (x seed : Fin 256) (reason : String) :
    ∃ report, Witness.Semantics.Internal.runReplay {} 4096 ctx (refusal x seed reason (failureTape seed reason))
      (inputs x seed) = .ok report ∧ report.completeInputs = [] := by
  simp only [Witness.Semantics.Internal.runReplay, refusal, recordFor, ha,
    show (ctx.modulus == Field.modulus) = Bool.true from rfl,
    show ¬ (4096 > ({} : Helpers.Limits).maxExecutionSteps) from by decide,
    rec% schemaOfAdmission a ha, rec% normalize, replay% identical,
    validateFailureTape _ layout x seed reason,
    Witness.Semantics.Internal.entrypoint_eraseProgram, Witness.Semantics.Internal.entryEnvironment_eraseProgram, rec% entered,
    rec% environment, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

/-- A terminal provider failure after the two staged reads stays inside the
replay boundary. Replay retains the failed event and drops both the diagnostic
stage and all circuit inputs. -/
theorem lookup_failure (gates : SDKScalarReplay.checked = Bool.true)
    (p : Provider) (x seed : Fin 256) (reason : String)
    (cached : p cacheRequest = .value (value 1))
    (failed : p (lookupRequest seed) = .failure reason) :
    record p x seed = .ok (refusal x seed reason (failureTape seed reason)) ∧
    boundary p x seed ∧
    SDKScalarElaborationJoin.replay p x seed =
      .ok (replayFailure x seed reason (failureTape seed reason)) := by
  obtain ⟨ready, erased, a, ha, layout⟩ := refusal% gates_cases gates
  have preflight := refusal% preflight ready
  have body := claimFailure p x seed reason preflight cached failed
  have recorded := refusal% recordedFailure ready p x seed reason (failureTape seed reason) [] body
  have admitted : boundary p x seed := by
    apply (refusal% admit_iff ready p x seed).mpr
    change (runFrom p 0 (inputs x seed) {path := caller}).2.boundaryRejections = []
    rw [body]
    rfl
  obtain ⟨raw, run, empty⟩ := replayExists a ha layout x seed reason
  obtain ⟨accepted, identify⟩ := recordInvocation_replayInvocation_matches _ _ _ _ _ (inputs x seed) _ _ _ _
    _ preflight erased admitted recorded
  obtain ⟨report, replayed, _, inputs, source⟩ := replayInvocation_of_run accepted run
  rw [empty] at inputs
  have same := identify report replayed
  refine ⟨recorded, admitted, ?_⟩
  rw [SDKScalarElaborationJoin.replay, recorded]
  obtain ⟨⟨result, cursor, tape, journal, staged⟩, slots, original, _, _, _⟩ := report
  dsimp only at inputs source same
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same
  subst slots original
  exact replayed

/-- The transaction preparation continuation requires a successful evaluation
of the quoted entry on the replay's circuit inputs. -/
def afterWitness (p : Provider) (x seed old : Fin 256) (advance : EvalEnv × LedgerState → α) : Option α :=
  (SDKScalarElaborationJoin.evaluate p x seed old).map advance

/-- A matching failed replay still prevents every preparation continuation
and leaves the finality store untouched even with a supplied candidate. -/
theorem lookup_failure_before_handoff (gates : SDKScalarReplay.checked = Bool.true)
    (p : Provider) (x seed old : Fin 256) (reason : String)
    (cached : p cacheRequest = .value (value 1))
    (failed : p (lookupRequest seed) = .failure reason)
    (advance : EvalEnv × LedgerState → α)
    (control : Lean.Json) (r : SDKScalarVerification.Request)
    (candidate : SDKFinality.Candidate) (store : SDKJournal.Store) :
    SDKScalarElaborationJoin.evaluate p x seed old = none ∧
    afterWitness p x seed old advance = none ∧
    (afterWitness p x seed old (fun _ => SDKScalarFinality.handoff control r candidate store)).getD
      ⟨store, none, Bool.false⟩ = ⟨store, none, Bool.false⟩ := by
  have replay := (lookup_failure gates p x seed reason cached failed).2.2
  have noEntry : SDKScalarElaborationJoin.evaluate p x seed old = none := by
    rw [SDKScalarElaborationJoin.evaluate, replay]
    rfl
  simp [afterWitness, noEntry]

end Noctium.SDKScalarStagedRefusal
