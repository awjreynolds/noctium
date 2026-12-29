import proofs.SDKScalarReplay
import proofs.SDKScalarControlElaboration

/-! Production recorder failure paths for ScalarWitness. A pure provider
returns the same typed byte for each identical request. The first cache
mismatch stops recording before an event. A wrong lookup reaches the first
assertion after all five events. Both recorder failures retain the initial
stage as diagnostic data. The checked control's pending and failed outcomes
expose different invocation writes. No retry, network or durable store is
part of the comparison. -/
namespace Noctium.SDKScalarRefusal

open Helpers Witness.Semantics SDKScalarRecording
open SDKScalarVerification (Request)

-- Name existing evaluator equations and the proved prefixes of the
-- successful execution. These macros introduce no extra evaluation rules.
open Lean in
local macro:max "rec% " helper:ident : term =>
  return mkIdent (mkPrivateNameCore `proofs.SDKScalarRecording (`Noctium.SDKScalarRecording ++ helper.getId))

private abbrev claim := rec% claim
private abbrev caller := rec% caller
private abbrev active := rec% active
private abbrev env1 := rec% env1
private abbrev first := rec% firstEvent
private abbrev half := rec% half
private abbrev runFrom := rec% runFrom

def cacheError := "private state provider result does not match staged state"
def lookupError := "helper assertion failed"

private theorem different (x y : Fin 256) (ne : x ≠ y) : (value x == value y) = Bool.false := by
  change (Bool.true && (x.val == y.val)) = _
  simp [show x.val ≠ y.val from fun h => ne (Fin.ext h)]

private theorem cacheBoundary (p : Provider) (v : Fin 256)
    (answer : p cacheRequest = .value (value v)) (bad : v ≠ 1) :
    Witness.Semantics.Internal.executeWitnessCall TypedWitness.scalarProgram ctx grants p "read-after-stage" "cache" []
      (active caller []) =
    (.error cacheError, {(active caller []) with boundaryRejections := [.providerCallback]}) := by
  have rejected : Witness.Semantics.Internal.providerReply p (rec% cacheSig) cacheRequest = .error cacheError := by
    simp only [Witness.Semantics.Internal.providerReply.eq_def, answer]
    change (if (value v == value 1) then _ else _) = _
    rw [different v 1 bad]
    rfl
  change Witness.Semantics.Internal.recordWitnessCall TypedWitness.scalarProgram ctx p "read-after-stage" "cache"
    (rec% cacheSig) [] (active caller []) (active caller []) = _
  simp only [Witness.Semantics.Internal.recordWitnessCall.eq_def, Bind.bind, Witness.Semantics.Internal.sourceProviderReply.eq_def,
    show (⟨(rec% cacheSig).name, (rec% cacheSig).operation, (rec% cacheSig).capability,
      (rec% cacheSig).privateKey, (active caller []).stagedState, []⟩ : ProviderRequest) = cacheRequest
      from rfl, rejected]
  rfl

set_option maxRecDepth 4096

private theorem cacheBody (p : Provider) (x seed v : Fin 256)
    (answer : p cacheRequest = .value (value v)) (bad : v ≠ 1) :
    runFrom p 0 (inputs x seed) {path := caller} =
      (.error cacheError, {(active caller []) with boundaryRejections := [.providerCallback]}) := by
  unfold runFrom caller
  rw [rec% beginStage]
  change Witness.Semantics.Internal.evalBody (4096 - 1) TypedWitness.scalarProgram ctx grants p claim
    (inputs x seed) (claim.body.drop 1) (active caller []) = _
  rw [show claim.body.drop 1 = .bind "afterStage" (.scalar (.uint 255))
    (.witnessCall "read-after-stage" "cache" []) :: claim.body.drop 2 from rfl,
    Witness.Semantics.Internal.evalBody.eq_6, Witness.Semantics.Internal.evalTerm.eq_16, Witness.Semantics.Internal.evalTerms.eq_3]
  simp only [Bind.bind, Pure.pure, cacheBoundary p v answer bad]

private theorem equalityFalse (x y : Fin 256) (ne : x ≠ y) (s : MachineState) :
    Witness.Semantics.Internal.equalityPost TypedWitness.scalarProgram.composites ctx [value x, value y] s =
      (.ok (.scalar (.bool Bool.false)), s) := by
  have common : Witness.Semantics.Internal.commonScalarType (.uint 255) (.uint 255) = .ok (.uint 255) := by rfl
  have typed : Witness.Semantics.Internal.runtimeEquality TypedWitness.scalarProgram.composites ctx (value x) (value y) =
      .ok Bool.false := by
    change (do
      let ty ← Witness.Semantics.Internal.commonScalarType (.uint 255) (.uint 255)
      let left ← Witness.Semantics.Internal.castRuntime ctx ty (value x)
      let right ← Witness.Semantics.Internal.castRuntime ctx ty (value y)
      pure (left == right)) = _
    rw [common]
    simp only [Bind.bind, Except.bind, rec% castByte, different x y ne]
    rfl
  simp only [Witness.Semantics.Internal.equalityPost.eq_def, typed, List.getElem?_cons_zero, List.getElem?_cons_succ]
  rfl

private def env2 (x seed answer : Fin 256) := ("first", value answer) :: env1 x seed
private def env3 (x seed answer : Fin 256) := ("second", value answer) :: env2 x seed answer

private theorem lookupBody (admitted : syntacticPreflight {} TypedWitness.scalarProgram = .ok ())
    (p : Provider) (x seed v : Fin 256) (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest seed) = .value (value v)) (bad : v ≠ x) :
    runFrom p 0 (inputs x seed) {path := caller} =
      (.error lookupError, active caller (tape v seed)) := by
  have one : runFrom p 3 (env1 x seed) (active caller [first]) =
      runFrom p 4 (env2 x seed v) (active caller (half v seed)) := by
    change Witness.Semantics.Internal.evalBody (4096 - 3) TypedWitness.scalarProgram ctx grants p claim
      (env1 x seed) (claim.body.drop 3) (active caller [first]) = _
    rw [show claim.body.drop 3 = .bind "first" (.scalar (.uint 255)) (.call "fetch" [.ref "seed"]) ::
      claim.body.drop 4 from rfl, Witness.Semantics.Internal.evalBody.eq_6]
    simp only [Bind.bind, rec% fetchCall admitted p v seed cached found 4081 [first] (env1 x seed) rfl,
      Witness.Semantics.Internal.liftResult.eq_def, rec% coerce]
    rfl
  have two : runFrom p 4 (env2 x seed v) (active caller (half v seed)) =
      runFrom p 5 (env3 x seed v) (active caller (tape v seed)) := by
    change Witness.Semantics.Internal.evalBody (4096 - 4) TypedWitness.scalarProgram ctx grants p claim
      (env2 x seed v) (claim.body.drop 4) (active caller (half v seed)) = _
    rw [show claim.body.drop 4 = .bind "second" (.scalar (.uint 255)) (.call "fetch" [.ref "seed"]) ::
      claim.body.drop 5 from rfl, Witness.Semantics.Internal.evalBody.eq_6]
    simp only [Bind.bind, rec% fetchCall admitted p v seed cached found 4080 (half v seed) (env2 x seed v) rfl,
      Witness.Semantics.Internal.liftResult.eq_def, rec% coerce]
    rfl
  unfold runFrom caller at one two ⊢
  rw [rec% beginStage, rec% readStage p x seed cached, rec% checkStage, one, two]
  change Witness.Semantics.Internal.evalBody (4096 - 5) TypedWitness.scalarProgram ctx grants p claim
    (env3 x seed v) (claim.body.drop 5) (active caller (tape v seed)) = _
  rw [show claim.body.drop 5 = .assert (.eq (.ref "first") (.ref "expected")) ::
    claim.body.drop 6 from rfl, Witness.Semantics.Internal.evalBody.eq_8, Witness.Semantics.Internal.evalTerm.eq_9]
  simp only [Witness.Semantics.Internal.evalTerms.eq_4, Witness.Semantics.Internal.evalTerms.eq_3, Witness.Semantics.Internal.evalTerm.eq_6,
    show (env3 x seed v).lookup "first" = some (value v) from rfl,
    show (env3 x seed v).lookup "expected" = some (value x) from rfl, Bind.bind, Pure.pure,
    equalityFalse v x bad, Witness.Semantics.Internal.liftResult.eq_def, Witness.Semantics.Internal.runtimeScalar.eq_def, Except.pure]
  rfl

def refusal (x seed : Fin 256) (reason : String) (events : List WitnessInvocation) : RecordedInvocation :=
  {recordFor x seed with observation := {
    result := .failure reason, cursor := events.length, tape := events,
    journal := [("cache/last", value 1)], stagedState := [("cache/last", value 1)] }}

abbrev record (p : Provider) (x seed : Fin 256) :=
  recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar" (inputs x seed) [] grants p

abbrev boundary (p : Provider) (x seed : Fin 256) :=
  InvocationBoundaryAdmission {} 4096 ctx TypedWitness.scalarProgram "scalar" (inputs x seed) [] grants p

private theorem preflight (checked : ready = Bool.true) :
    syntacticPreflight {} TypedWitness.scalarProgram = .ok () := by
  cases h : syntacticPreflight {} TypedWitness.scalarProgram with
  | error e => simp [ready, h, Except.isOk, Except.toBool] at checked
  | ok u => rfl

/-- Admission checks the actual body's boundary flags, which are absent
from the public execution observation. -/
private theorem admit_iff (checked : ready = Bool.true) (p : Provider) (x seed : Fin 256) :
    boundary p x seed ↔ (runFrom p 0 (inputs x seed) {path := caller}).2.boundaryRejections = [] := by
  constructor
  · intro admitted
    cases h : admitNativeReplay {} TypedWitness.scalarProgram "scalar" with
    | error reason => simp [ready, h, Except.isOk, Except.toBool] at checked
    | ok a =>
      apply admitted a (inputs x seed) _ _ _ h _ (rec% entered) (rec% environment x seed)
      rw [rec% schemaOfAdmission a h]
      exact rec% normalize x seed
  · intro flags a normalized spec decl env admission norm specOk envOk
    rw [rec% schemaOfAdmission a admission, rec% normalize] at norm
    cases norm
    rw [rec% entered] at specOk
    cases specOk
    rw [rec% environment] at envOk
    cases envOk
    exact flags

private theorem recordedFailure (checked : ready = Bool.true) (p : Provider) (x seed : Fin 256)
    (reason : String) (events : List WitnessInvocation) (flags : List HostBoundaryRejection)
    (failed : runFrom p 0 (inputs x seed) {path := caller} =
      (.error reason, {(active caller events) with boundaryRejections := flags})) :
    record p x seed = .ok (refusal x seed reason events) := by
  change Witness.Semantics.Internal.evalBody 4096 TypedWitness.scalarProgram ctx grants p (rec% claim) (inputs x seed)
    (rec% claim).body {path := (rec% claim).id :: []} = _ at failed
  cases ha : admitNativeReplay {} TypedWitness.scalarProgram "scalar" with
  | error e => simp [ready, ha, Except.isOk, Except.toBool] at checked
  | ok a =>
    simp only [record, recordInvocation, ha, Bind.bind, Except.bind, Pure.pure, Except.pure,
      rec% schemaOfAdmission a ha, rec% normalize, rec% entered, rec% environment, failed]
    rfl

open SDKScalarControlElaboration (calls)
open SDKScalarControl (afterFirstStage)

def answers (x seed cache lookup : Fin 256) : Request :=
  ⟨x, seed, cache, cache, lookup, cache, lookup⟩

/-- A pure typed provider has only two independent responses on this
program. All three reads see the same overlay and both lookups use seed. -/
theorem cache_refusal (checked : ready = Bool.true) (control : Lean.Json)
    (ok : SDKScalarControl.checked control = Bool.true)
    (p : Provider) (x seed cache lookup : Fin 256)
    (bad : cache ≠ 1) (cached : p cacheRequest = .value (value cache)) :
    let r := answers x seed cache lookup
    record p x seed = .ok (refusal x seed cacheError []) ∧
    ¬ boundary p x seed ∧
    SDKScalarControl.run control r =
      some (.waiting ((calls r).take 1) afterFirstStage "read-after-stage") ∧
    SDKScalarElaboration.run TypedWitness.scalarProgram r = none := by
  let r := answers x seed cache lookup
  have body := cacheBody p x seed cache cached bad
  have pending : SDKScalarControl.run control r =
      some (.waiting ((calls r).take 1) afterFirstStage "read-after-stage") :=
    (SDKScalarControlElaboration.waiting_iff control ok r _ _ _).mpr
      ⟨.inl ⟨bad, rfl, rfl⟩, rfl⟩
  refine ⟨recordedFailure checked p x seed _ _ _ body, ?_, pending,
    (SDKScalarControlElaboration.refused_iff control ok r).mpr (.inl ⟨_, _, pending⟩)⟩
  rw [admit_iff checked, body]
  simp

/-- A refused lookup assertion consumes both calls. The real source
observation contains the first stage. The failed control has no writes. -/
theorem lookup_refusal (checked : ready = Bool.true) (control : Lean.Json)
    (ok : SDKScalarControl.checked control = Bool.true)
    (p : Provider) (x seed lookup : Fin 256)
    (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest seed) = .value (value lookup)) (bad : lookup ≠ x) :
    let r := answers x seed 1 lookup
    record p x seed = .ok (refusal x seed lookupError (tape lookup seed)) ∧
    boundary p x seed ∧
    SDKScalarControl.run control r = some (.failed (calls r)) ∧
    (SDKScalarControl.run control r).map SDKScalarControl.Outcome.invocationWrites = some [] ∧
    SDKScalarElaboration.run TypedWitness.scalarProgram r = none := by
  let r := answers x seed 1 lookup
  have body := lookupBody (preflight checked) p x seed lookup cached found bad
  have failed : SDKScalarControl.run control r = some (.failed (calls r)) :=
    (SDKScalarControlElaboration.failed_iff control ok r _).mpr
      ⟨⟨rfl, rfl, rfl, .inl bad⟩, rfl⟩
  have empty : (SDKScalarControl.run control r).map SDKScalarControl.Outcome.invocationWrites = some [] := by
    rw [failed]
    rfl
  refine ⟨recordedFailure checked p x seed _ _ [] body, ?_, failed, empty,
    (SDKScalarControlElaboration.refused_iff control ok r).mpr (.inr ⟨failed, empty⟩)⟩
  rw [admit_iff checked, body]
  rfl

/-- A source boundary rejection and a failed assertion have distinct replay
premises. The latter is admitted for any typed lookup reply. -/
theorem boundary_iff (checked : ready = Bool.true) (p : Provider)
    (x seed cache lookup : Fin 256) (cached : p cacheRequest = .value (value cache))
    (found : p (lookupRequest seed) = .value (value lookup)) :
    boundary p x seed ↔ cache = 1 := by
  rw [admit_iff checked]
  by_cases good : cache = 1
  · subst cache
    have accepted : (runFrom p 0 (inputs x seed) {path := caller}).2.boundaryRejections = [] := by
      by_cases same : lookup = x
      · subst lookup
        have body : runFrom p 0 (inputs x seed) {path := caller} = (.ok (value x), rec% finalState x seed) :=
          rec% bodyRun (preflight checked) p x seed cached found
        rw [body]
        rfl
      · rw [lookupBody (preflight checked) p x seed lookup cached found same]
        rfl
    exact iff_of_true accepted rfl
  · rw [cacheBody p x seed cache cached good]
    simp [good]

/-- A successful production recording fixes the complete invocation, and
exists exactly when the checked control completes on the same responses. -/
theorem success_iff (checked : ready = Bool.true) (control : Lean.Json)
    (ok : SDKScalarControl.checked control = Bool.true)
    (p : Provider) (x seed cache lookup : Fin 256)
    (cached : p cacheRequest = .value (value cache))
    (found : p (lookupRequest seed) = .value (value lookup)) (inv : RecordedInvocation) :
    (record p x seed = .ok inv ∧ ∃ result, inv.observation.result = .success result) ↔
      SDKScalarControl.successful control (answers x seed cache lookup) = Bool.true ∧
      inv = recordFor x seed := by
  rw [SDKScalarControl.success_iff control ok]
  by_cases overlay : cache = 1
  · subst cache
    by_cases same : lookup = x
    · subst lookup
      have exactRecord : record p x seed = .ok (recordFor x seed) :=
        recorded checked p x seed cached found
      rw [exactRecord, Except.ok.injEq]
      constructor
      · rintro ⟨rfl, _⟩
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      · rintro ⟨_, rfl⟩
        exact ⟨rfl, _, rfl⟩
    · rw [(lookup_refusal checked control ok p x seed lookup cached found same).1]
      simp [Except.ok.injEq, answers, Request.valid, same]
      rintro rfl result
      simp [refusal]
  · rw [(cache_refusal checked control ok p x seed cache lookup overlay cached).1]
    simp [Except.ok.injEq, answers, Request.valid, overlay]
    rintro rfl result
    simp [refusal]

/-- On an admitted failed assertion, any returned production replay report
reproduces the error and tape but carries no staged value or journal. -/
private theorem lookup_replayed (checked : ready = Bool.true)
    (erased : syntacticPreflight {} (Witness.eraseProgram TypedWitness.scalarProgram) = .ok ())
    (p : Provider) (x seed lookup : Fin 256)
    (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest seed) = .value (value lookup)) (bad : lookup ≠ x) :
    let source := refusal x seed lookupError (tape lookup seed)
    ((∃ report, replayInvocation {} 4096 ctx source (inputs x seed) = .ok report) ↔
      ∃ raw, Witness.Semantics.Internal.runReplay {} 4096 ctx source (inputs x seed) = .ok raw) ∧
    ∀ report, replayInvocation {} 4096 ctx source (inputs x seed) = .ok report →
      report.execution.result = .failure lookupError ∧
      report.execution.cursor = 5 ∧ report.execution.tape = tape lookup seed ∧
      report.execution.stagedState = [] ∧ report.execution.journal = [] := by
  have failed := recordedFailure checked p x seed lookupError (tape lookup seed) []
    (lookupBody (preflight checked) p x seed lookup cached found bad)
  have admitted := (boundary_iff checked p x seed 1 lookup cached found).mpr rfl
  exact recordInvocation_replayInvocation_matches _ _ _ _ _ _ _ _ _ _ _
    (preflight checked) erased admitted failed

open SDKScalarReplay (callsOK)

open Lean in
local macro:max "replay% " helper:ident : term =>
  return mkIdent (mkPrivateNameCore `proofs.SDKScalarReplay (`Noctium.SDKScalarReplay ++ helper.getId))

/-- A failed invocation validates only the recorded prefix and publishes no
complete input map. A full five-event tape still needs all five signatures. -/
private theorem failedTape (bindings : List WitnessCallBinding) (layout : callsOK bindings = Bool.true)
    (x seed lookup : Fin 256) (events : List WitnessInvocation)
    (shape : events = [] ∨ events = tape lookup seed) :
    Witness.Semantics.Internal.replayTapeInputs TypedWitness.scalarProgram ctx (inputs x seed) bindings events Bool.false =
      .ok [] := by
  have selected : Witness.Semantics.Internal.selectGuardedCalls TypedWitness.scalarProgram ctx (inputs x seed)
      bindings events Bool.false = .ok (bindings, []) := by
    unfold callsOK at layout
    split at layout
    · rfl
    · contradiction
  rw [Witness.Semantics.Internal.replayTapeInputs.eq_def]
  simp only [selected, Bind.bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
  have cache : witnessSignature TypedWitness.scalarProgram "cache" = .ok (rec% cacheSig) := rfl
  have provider : witnessSignature TypedWitness.scalarProgram "lookup" = .ok (rec% lookupSig) := rfl
  unfold callsOK at layout
  split at layout
  · rcases shape with rfl | rfl
    · rfl
    · rw [show tape lookup seed = [
        event 0 [⟨0, 1⟩] "read-after-stage" cacheRequest 1,
        event 1 [⟨0, 1⟩, ⟨0, 0⟩] "read-cache" cacheRequest 1,
        event 2 [⟨0, 1⟩, ⟨0, 0⟩] "fetch-value" (lookupRequest seed) lookup,
        event 3 [⟨0, 1⟩, ⟨0, 0⟩] "read-cache" cacheRequest 1,
        event 4 [⟨0, 1⟩, ⟨0, 0⟩] "fetch-value" (lookupRequest seed) lookup] from rfl]
      simp only [Witness.Semantics.Internal.validateCallTape.eq_def, List.zipIdx_cons, List.zipIdx_nil,
        List.forIn_cons, List.forIn_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Nat.reduceAdd, cache, provider, Except.mapError, Bind.bind, Except.bind, event, cacheRequest,
        lookupRequest, Witness.Semantics.Internal.sameInvocation.eq_def, Witness.Semantics.Internal.sameRuntimeValues_refl, rec% validateArgs,
        show (rec% lookupSig).result = .scalar (.uint 255) from rfl, rec% matchesByte]
      rfl
  · contradiction

def rawFailure (reason : String) (events : List WitnessInvocation) : Witness.Semantics.Internal.RawReplay :=
  ⟨⟨.failure reason, events.length, events, [], []⟩, []⟩

def replayFailure (x seed : Fin 256) (reason : String) (events : List WitnessInvocation) : ReplayReport :=
  {rawFailure reason events with
    recorded := (refusal x seed reason events).observation
    sameResult := rfl, sameCursor := rfl, sameTape := rfl}

def exhausted := "typed witness replay exhausted its recorded invocation tape"

private theorem emptyReplay (x seed : Fin 256) :
    Witness.Semantics.Internal.evalBody 4096 (Witness.eraseProgram TypedWitness.scalarProgram) ctx grants
      (fun _ => .failure "replay attempted to rerun a host provider")
      {claim with body := Witness.eraseStages claim.body} (inputs x seed) (Witness.eraseStages claim.body)
      {mode := .replay, path := [claim.id]} =
        (.error exhausted, {mode := .replay, path := [claim.id]}) := by
  have code : Witness.eraseStages claim.body =
      .evaluate (.uint 255 1) :: .bind "afterStage" (.scalar (.uint 255))
      (.witnessCall "read-after-stage" "cache" []) :: Witness.eraseStages (claim.body.drop 2) := by
    conv => lhs; rw [show claim.body = .stage "private" "cache/last" (.scalar (.uint 255)) (.uint 255 1) ::
      .bind "afterStage" (.scalar (.uint 255)) (.witnessCall "read-after-stage" "cache" []) ::
      claim.body.drop 2 from rfl]
    simp only [Witness.eraseStages]
  rw [code, Witness.Semantics.Internal.evalBody.eq_7, Witness.Semantics.Internal.evalTerm.eq_5]
  simp only [show Witness.Semantics.Internal.canonicalScalar ctx (.uint 255 1) = Bool.true from rfl, ↓reduceIte,
    discard, Bind.bind, Pure.pure, Witness.Semantics.Internal.evalBody.eq_6, Witness.Semantics.Internal.evalTerm.eq_16, Witness.Semantics.Internal.evalTerms.eq_3]
  rfl

private theorem replayCases (a : NativeAdmission)
    (ha : admitNativeReplay {} TypedWitness.scalarProgram "scalar" = .ok a)
    (layout : callsOK a.host.calls = Bool.true) (x seed lookup : Fin 256) :
    Witness.Semantics.Internal.runReplay {} 4096 ctx (refusal x seed cacheError []) (inputs x seed) =
      .ok (rawFailure exhausted []) ∧
    ∃ report, Witness.Semantics.Internal.runReplay {} 4096 ctx (refusal x seed lookupError (tape lookup seed)) (inputs x seed) =
      .ok report ∧ report.completeInputs = [] := by
  simp only [Witness.Semantics.Internal.runReplay, refusal, recordFor, ha,
    show (ctx.modulus == Field.modulus) = Bool.true from rfl,
    show ¬ (4096 > ({} : Helpers.Limits).maxExecutionSteps) from by decide,
    rec% schemaOfAdmission a ha, rec% normalize, replay% identical,
    failedTape _ layout x seed lookup [] (.inl rfl),
    failedTape _ layout x seed lookup (tape lookup seed) (.inr rfl),
    Witness.Semantics.Internal.entrypoint_eraseProgram, Witness.Semantics.Internal.entryEnvironment_eraseProgram, rec% entered,
    rec% environment, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure, ↓reduceIte]
  refine ⟨?_, _, rfl, rfl⟩
  simp only [emptyReplay]
  rfl

private theorem gates_cases (gates : SDKScalarReplay.checked = Bool.true) :
    ready = Bool.true ∧ syntacticPreflight {} (Witness.eraseProgram TypedWitness.scalarProgram) = .ok () ∧
      ∃ a, admitNativeReplay {} TypedWitness.scalarProgram "scalar" = .ok a ∧
        callsOK a.host.calls = Bool.true := by
  simp only [SDKScalarReplay.checked, Bool.and_eq_true] at gates
  obtain ⟨⟨ok, erased⟩, layout⟩ := gates
  refine ⟨ok, ?_, ?_⟩
  · cases h : syntacticPreflight {} (Witness.eraseProgram TypedWitness.scalarProgram) with
    | error e => simp [h, Except.isOk, Except.toBool] at erased
    | ok u => rfl
  · cases ha : admitNativeReplay {} TypedWitness.scalarProgram "scalar" with
    | error e => simp [ha] at layout
    | ok a =>
      simp only [ha, Bool.and_eq_true] at layout
      exact ⟨_, rfl, layout.1⟩

/-- The source did not record the rejected reply. Erased evaluation
exhausts its empty tape, so replay refuses the difference. -/
theorem cache_replay (gates : SDKScalarReplay.checked = Bool.true)
    (p : Provider) (x seed cache : Fin 256) (bad : cache ≠ 1)
    (cached : p cacheRequest = .value (value cache)) :
    (do
      let inv ← record p x seed
      Witness.Semantics.Internal.runReplay {} 4096 ctx inv (inputs x seed)) =
      .ok (rawFailure exhausted []) ∧
    (do
      let inv ← record p x seed
      replayInvocation {} 4096 ctx inv (inputs x seed)) = .error differingReplay := by
  obtain ⟨ok, _, a, ha, layout⟩ := gates_cases gates
  rw [recordedFailure ok p x seed _ _ _ (cacheBody p x seed cache cached bad)]
  have run := (replayCases a ha layout x seed 0).1
  refine ⟨run, ?_⟩
  change replayInvocation {} 4096 ctx (refusal x seed cacheError []) (inputs x seed) = _
  rw [replayInvocation, run]
  rfl

/-- A failed assertion replays all five events and the same error. Even a complete tape supplies no circuit inputs on failure. -/
theorem lookup_replay (gates : SDKScalarReplay.checked = Bool.true)
    (p : Provider) (x seed lookup : Fin 256)
    (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest seed) = .value (value lookup)) (bad : lookup ≠ x) :
    (do
      let inv ← record p x seed
      replayInvocation {} 4096 ctx inv (inputs x seed)) =
      .ok (replayFailure x seed lookupError (tape lookup seed)) := by
  obtain ⟨ready, erased, a, ha, layout⟩ := gates_cases gates
  obtain ⟨raw, run, empty⟩ := (replayCases a ha layout x seed lookup).2
  obtain ⟨accepted, identify⟩ := lookup_replayed ready erased p x seed lookup cached found bad
  obtain ⟨report, replay, _, inputs, recorded⟩ := replayInvocation_of_run accepted run
  rw [empty] at inputs
  have same := identify report replay
  rw [recordedFailure ready p x seed lookupError (tape lookup seed) []
    (lookupBody (preflight ready) p x seed lookup cached found bad)]
  obtain ⟨⟨result, cursor, events, journal, staged⟩, values, source, _, _, _⟩ := report
  dsimp only at inputs recorded same
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same
  subst values source
  exact replay

end Noctium.SDKScalarRefusal
