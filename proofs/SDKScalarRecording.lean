import proofs.SDKScalarElaboration
import Noctium.Witness.RecordReplay
import Lean

/-! Execute the production ScalarWitness recorder on the successful byte path.
The two closed compiler checks in ready are executable premises. No evaluator,
input schema, tape or observation is assumed. A pure provider sees the same
staged cache in all five requests, so its three reads and two lookups have
only two independent answers. The success comparison below tests the five
symbolic slots against those answers. It excludes failed provider histories,
native retries, journal persistence and ledger settlement. -/
namespace Noctium.SDKScalarRecording
open Helpers Witness.Semantics SDKScalarVerification

-- These local macros name the imported definitions and their generated
-- equation theorems directly. They add no evaluator rules or assumptions.
open Lean in
local macro:max "evaluator% " helper:ident : term => do
  let name := mkPrivateNameCore `Noctium.Witness.Semantics (`Noctium.Witness.Semantics ++ helper.getId)
  return mkIdent name

open Lean in
local macro:max "helper% " name:ident : term =>
  return mkIdent (mkPrivateNameCore `Noctium.Helpers (`Noctium.Helpers ++ name.getId))

def ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
def grants : HostGrants := {
  providers := [
    ⟨"cache", "private_state.read.v1", "private", some "cache/last"⟩,
    ⟨"lookup", "noctium.lookup.v1", "lookup", none⟩]
  stateWrites := [("private", "cache/last")] }

def value (n : Fin 256) : RuntimeValue := .scalar (.uint 255 n.val)
def inputs (x seed : Fin 256) : List (String × RuntimeValue) := [("expected", value x), ("seed", value seed)]
private def schema : List Input := [{name := "expected", ty := .uint 255, visibility := .public},
  {name := "seed", ty := .uint 255, visibility := .private}]

private theorem canonical (x : Fin 256) :
    evaluator% canonicalScalar ctx (.uint 255 x.val) = Bool.true := by
  have bounded : x.val ≤ 255 := Nat.le_of_lt_succ x.isLt
  have field : x.val < ctx.modulus := Nat.lt_of_le_of_lt bounded (by decide)
  change (Bool.true && decide (x.val ≤ 255) && decide (x.val < ctx.modulus)) = _
  simp [bounded, field]

private theorem matchesByte (p : Program) (x : Fin 256) :
    evaluator% runtimeMatches p ctx (.scalar (.uint 255)) (value x) = Bool.true := by
  change (Bool.true && evaluator% canonicalScalar ctx (.uint 255 x.val)) = _
  rw [canonical]; rfl

private theorem policy (x : Fin 256) :
    ScalarPolicy.cast ⟨.uint 255, x.val⟩ (.uint 255) = .ok ⟨.uint 255, x.val⟩ := by
  have accepted : ScalarPolicy.accepts (.uint 255) x.val = Bool.true := by
    change (Bool.true && decide (x.val ≤ 255)) = _
    simp [show x.val ≤ 255 from Nat.le_of_lt_succ x.isLt]
  have other : (ScalarPolicy.Kind.uint 255 == ScalarPolicy.Kind.bool) = Bool.false := rfl
  have validated : ScalarPolicy.validate (.uint 255) = .ok () := by rfl
  simp only [ScalarPolicy.cast, ScalarPolicy.Value.validate, validated, accepted, other, Bool.false_eq_true,
    Bind.bind, Except.bind, Pure.pure, Except.pure, ↓reduceIte]
  rfl

private theorem castByte (x : Fin 256) :
    evaluator% castRuntime ctx (.uint 255) (value x) = .ok (value x) := by
  simp only [evaluator% castRuntime.eq_def, value, evaluator% runtimeScalar.eq_def, evaluator% scalarPolicyValue.eq_def,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Ty.scalarKind, policy, evaluator% runtimeScalarOfPolicy.eq_def,
    canonical, ↓reduceIte]

private theorem coerce (p : Program) (x : Fin 256) :
    evaluator% coerceRuntime p ctx (.scalar (.uint 255)) (value x) = .ok (value x) := by
  change evaluator% castRuntime ctx (.uint 255) (value x) = _
  exact castByte x

private theorem normalize (x seed : Fin 256) :
    evaluator% normalizeExternalInputs ctx schema (inputs x seed) = .ok (inputs x seed) := by
  simp only [evaluator% normalizeExternalInputs.eq_def, inputs, schema, List.forIn_cons, List.forIn_nil,
    List.lookup_cons, beq_self_eq_true, show ("seed" == "expected") = Bool.false from rfl,
    Bind.bind, Except.bind, Pure.pure, Except.pure, matchesByte, ↓reduceIte]
  rfl

private def claim := TypedWitness.scalarProgram.declarations[1]'(by decide)
private def fetch := TypedWitness.scalarProgram.declarations[0]'(by decide)
private def exportSpec := TypedWitness.scalarProgram.exports[0]'(by decide)
private theorem entered : evaluator% entrypoint TypedWitness.scalarProgram "scalar" = .ok (exportSpec, claim) := by rfl

private theorem environment (x seed : Fin 256) :
    evaluator% entryEnvironment TypedWitness.scalarProgram ctx "scalar" (inputs x seed) = .ok (inputs x seed) := by
  have param (name : String) : claim.parameterType {name, ty := .uint 255} = .scalar (.uint 255) := rfl
  simp only [evaluator% entryEnvironment.eq_def, entered, param, inputs, List.forIn_cons, List.forIn_nil,
    show claim.parameters = [{name := "expected", ty := .uint 255}, {name := "seed", ty := .uint 255}] from rfl,
    show exportSpec.inputs = schema from rfl, schema, List.head?_cons, List.drop_succ_cons, List.drop_zero,
    List.lookup_cons, beq_self_eq_true, show ("seed" == "expected") = Bool.false from rfl,
    Bind.bind, Except.bind, Pure.pure, Except.pure, castByte]
  rfl

def cacheRequest : ProviderRequest :=
  ⟨"cache", "private_state.read.v1", "private", some "cache/last", [("cache/last", value 1)], []⟩
def lookupRequest (seed : Fin 256) : ProviderRequest :=
  ⟨"lookup", "noctium.lookup.v1", "lookup", none, [("cache/last", value 1)], [value seed]⟩

def event (ordinal : Nat) (path : List DeclarationId) (site : String) (req : ProviderRequest)
    (n : Fin 256) : WitnessInvocation :=
  ⟨ordinal, site, req.name, path, req.operation, req.capability, req.privateKey,
    .scalar (.uint 255), req.arguments, .value (value n)⟩

private def push (s : MachineState) (e : WitnessInvocation) : MachineState :=
  {s with tape := s.tape ++ [e], cursor := s.cursor + 1}

private theorem record (p : Provider) (sig : WitnessSignature) (site : String) (args : List RuntimeValue)
    (s : MachineState) (x : Fin 256) (ty : sig.result = .scalar (.uint 255))
    (answer : evaluator% providerReply p sig
       ⟨sig.name, sig.operation, sig.capability, sig.privateKey, s.stagedState, args⟩ = .ok (.value (value x))) :
    evaluator% recordWitnessCall TypedWitness.scalarProgram ctx p site sig.name sig args s s =
      (.ok (value x), push s (event s.cursor s.path site
        ⟨sig.name, sig.operation, sig.capability, sig.privateKey, s.stagedState, args⟩ x)) := by
  simp only [evaluator% recordWitnessCall.eq_def, Bind.bind, evaluator% sourceProviderReply.eq_def,
    answer, evaluator% providerReplyState.eq_def, evaluator% normalizedReply.eq_def, ty, matchesByte, ↓reduceIte,
    evaluator% witnessValue.eq_def]
  rfl

private def active (path : List DeclarationId) (tape : List WitnessInvocation) : MachineState :=
  {path, tape, cursor := tape.length, stagedState := cacheRequest.stagedState, journal := cacheRequest.stagedState}
private def cacheSig := TypedWitness.scalarProgram.witnesses[1]'(by decide)
private def lookupSig := TypedWitness.scalarProgram.witnesses[0]'(by decide)

private theorem cache (p : Provider) (site : String) (path : List DeclarationId) (tape : List WitnessInvocation)
    (cached : p cacheRequest = .value (value 1)) :
    evaluator% executeWitnessCall TypedWitness.scalarProgram ctx grants p site "cache" [] (active path tape) =
    (.ok (value 1), push (active path tape) (event tape.length path site cacheRequest 1)) := by
  have answer : evaluator% providerReply p cacheSig cacheRequest = .ok (.value (value 1)) := by
    simp only [evaluator% providerReply.eq_def, cached]
    rfl
  exact record p cacheSig site [] (active path tape) 1 rfl answer

private theorem coerceArgs (seed : Fin 256) :
    evaluator% coerceArguments TypedWitness.scalarProgram ctx lookupSig.parameters [value seed] =
      .ok [value seed] := by
  simp only [evaluator% coerceArguments.eq_def,
    show lookupSig.parameters = [{name := "seed", type := .scalar (.uint 255)}] from rfl,
    List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil, coerce, Bind.bind, Except.bind]
  rfl

private theorem validateArgs (seed : Fin 256) :
    evaluator% validateWitnessArguments TypedWitness.scalarProgram ctx lookupSig [value seed] = Bool.true := by
  simp only [evaluator% validateWitnessArguments.eq_def,
    show lookupSig.parameters = [{name := "seed", type := .scalar (.uint 255)}] from rfl,
    List.zip_cons_cons, List.zip_nil_left, List.forIn_cons, matchesByte]
  rfl

private theorem lookup (p : Provider) (site : String) (path : List DeclarationId) (tape : List WitnessInvocation)
    (x seed : Fin 256) (found : p (lookupRequest seed) = .value (value x)) :
    evaluator% executeWitnessCall TypedWitness.scalarProgram ctx grants p site "lookup" [value seed] (active path tape) =
    (.ok (value x), push (active path tape) (event tape.length path site (lookupRequest seed) x)) := by
  have answer : evaluator% providerReply p lookupSig (lookupRequest seed) = .ok (.value (value x)) := by
    simp only [evaluator% providerReply.eq_def, found]
    rfl
  have signature : witnessSignature TypedWitness.scalarProgram "lookup" = .ok lookupSig := by rfl
  simp only [evaluator% executeWitnessCall.eq_def, signature, Except.mapError, coerceArgs, validateArgs,
    Bind.bind, evaluator% liftResult.eq_def, ↓reduceIte]
  exact record p lookupSig site [value seed] (active path tape) x rfl answer

private def caller : List DeclarationId := [claim.id]
private def helper : List DeclarationId := caller ++ [fetch.id]
private def fetchEvents (k : Nat) (x seed : Fin 256) :=
  [event k helper "read-cache" cacheRequest 1, event (k + 1) helper "fetch-value" (lookupRequest seed) x]

private theorem push_active (path : List DeclarationId) (tape : List WitnessInvocation) (e : WitnessInvocation) :
    push (active path tape) e = active path (tape ++ [e]) := by simp [active, push]

private theorem eqOne (s : MachineState) : evaluator% equalityPost TypedWitness.scalarProgram.composites ctx
    [value 1, .scalar (.uint 255 1)] s = (.ok (.scalar (.bool Bool.true)), s) := by rfl

-- The actual helper runs twice with the same seed but different tape prefixes.
private theorem fetchRun (p : Provider) (tape : List WitnessInvocation) (x seed : Fin 256) (fuel : Nat)
    (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest seed) = .value (value x)) :
    evaluator% evalBody (fuel + 10) TypedWitness.scalarProgram ctx grants p fetch
        [("seed", value seed)] fetch.body (active helper tape) =
      (.ok (value x), active helper (tape ++ fetchEvents tape.length x seed)) := by
  have body : fetch.body = [
        .bind "previous" (.scalar (.uint 255)) (.witnessCall "read-cache" "cache" []),
        .assert (.eq (.ref "previous") (.uint 255 1)),
        .return (some (.witnessCall "fetch-value" "lookup" [.ref "seed"]))] := by rfl
  rw [body]
  simp only [evaluator% evalBody.eq_6, evaluator% evalBody.eq_5, evaluator% evalBody.eq_8,
    evaluator% evalTerm.eq_16, evaluator% evalTerm.eq_6, evaluator% evalTerm.eq_9, evaluator% evalTerm.eq_5,
    evaluator% evalTerms.eq_4, evaluator% evalTerms.eq_3, Bind.bind, Pure.pure,
    cache p "read-cache" helper tape cached, coerce, evaluator% liftResult.eq_def, List.lookup_cons, beq_self_eq_true,
    show ("seed" == "previous") = Bool.false from rfl,
    show evaluator% canonicalScalar ctx (.uint 255 1) = Bool.true from rfl, ↓reduceIte, eqOne,
    evaluator% runtimeScalar.eq_def, Except.pure, push_active, (fun t => lookup p "fetch-value" helper t x seed found),
    show fetch.result = .scalar (.uint 255) from rfl, List.length_append, List.length_cons,
    List.length_nil, List.append_assoc]
  rfl

private theorem fetchEnv (seed : Fin 256) :
    evaluator% helperEnvironment TypedWitness.scalarProgram ctx fetch [value seed] =
      .ok [("seed", value seed)] := by
  simp only [evaluator% helperEnvironment.eq_def,
    show fetch.parameters = [{name := "seed", ty := .uint 255}] from rfl,
    show fetch.parameterType {name := "seed", ty := .uint 255} = .scalar (.uint 255) from rfl,
    List.zip_cons_cons, List.zip_nil_left, List.forIn_cons, List.forIn_nil, coerce, Bind.bind, Except.bind]
  rfl

private theorem resolveFetch (admitted : syntacticPreflight {} TypedWitness.scalarProgram = .ok ()) :
    Helpers.resolve TypedWitness.scalarProgram claim.id.scope "fetch" [.scalar (.uint 255)] = .ok fetch := by
  obtain ⟨_, pre⟩ := helper% sourcePreflight_result_of_admitted _ _ admitted
  unfold Helpers.resolve Helpers.resolveWithLimits
  rw [pre]
  rfl

private theorem fetchCall (admitted : syntacticPreflight {} TypedWitness.scalarProgram = .ok ())
    (p : Provider) (x seed : Fin 256) (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest seed) = .value (value x)) (fuel : Nat) (tape : List WitnessInvocation)
    (env : List (String × RuntimeValue)) (arg : env.lookup "seed" = some (value seed)) :
    evaluator% evalTerm (fuel + 11) TypedWitness.scalarProgram ctx grants p claim.id.scope env
      (.call "fetch" [.ref "seed"]) (active caller tape) =
      (.ok (value x), active caller (tape ++ fetchEvents tape.length x seed)) := by
  have target : (Helpers.resolve TypedWitness.scalarProgram claim.id.scope "fetch"
        [evaluator% resultTypeOfRuntime (value seed)]).mapError (·.message) = .ok fetch := by
    change (Helpers.resolve TypedWitness.scalarProgram claim.id.scope "fetch"
      [.scalar (.uint 255)]).mapError _ = _
    rw [resolveFetch admitted]; rfl
  simp only [evaluator% evalTerm.eq_17, evaluator% evalTerm.eq_6, evaluator% evalTerms.eq_4,
    evaluator% evalTerms.eq_3, Bind.bind, Pure.pure, arg, List.map_cons, List.map_nil,
    evaluator% liftResult.eq_def, target, fetchEnv, evaluator% get.eq_def]
  change evaluator% withCallPath helper (evaluator% evalBody (fuel + 10) TypedWitness.scalarProgram
    ctx grants p fetch [("seed", value seed)] fetch.body) (active caller tape) = _
  simp only [evaluator% withCallPath.eq_def, show {(active caller tape) with path := helper} =
    active helper tape from rfl, fetchRun p tape x seed fuel cached found]
  rfl

private theorem eqSelf (x : Fin 256) (s : MachineState) :
    evaluator% equalityPost TypedWitness.scalarProgram.composites ctx [value x, value x] s =
      (.ok (.scalar (.bool Bool.true)), s) := by
  have eq : (value x == value x) = Bool.true := by
    change (Bool.true && (x.val == x.val)) = _
    rw [beq_self_eq_true]; rfl
  have common : evaluator% commonScalarType (.uint 255) (.uint 255) = .ok (.uint 255) := by rfl
  have typed : evaluator% runtimeEquality TypedWitness.scalarProgram.composites ctx (value x) (value x) =
      .ok Bool.true := by
    change (do
      let ty ← evaluator% commonScalarType (.uint 255) (.uint 255)
      let left ← evaluator% castRuntime ctx ty (value x)
      let right ← evaluator% castRuntime ctx ty (value x)
      pure (left == right)) = _
    rw [common]; simp only [Bind.bind, Except.bind, castByte, eq]; rfl
  simp only [evaluator% equalityPost.eq_def, typed, List.getElem?_cons_zero, List.getElem?_cons_succ]
  rfl

private theorem stageByte (x : Fin 256) :
    evaluator% stageCast TypedWitness.scalarProgram ctx (.scalar (.uint 255)) (value x) = pure (value x) := by
  simp only [evaluator% stageCast.eq_def, evaluator% stageConversion.eq_def, castByte]

-- Unfold one statement at a time. The suffix always comes from the real
-- declaration. The index also fixes the remaining production fuel.
private def runFrom (p : Provider) (n : Nat) (env : List (String × RuntimeValue)) (s : MachineState) :=
  evaluator% evalBody (4096 - n) TypedWitness.scalarProgram ctx grants p claim env (claim.body.drop n) s

section
set_option maxRecDepth 4096
private theorem beginStage (p : Provider) (x seed : Fin 256) :
    runFrom p 0 (inputs x seed) {path := caller} = runFrom p 1 (inputs x seed) (active caller []) := by
  unfold runFrom
  rw [show claim.body.drop 0 = .stage "private" "cache/last" (.scalar (.uint 255)) (.uint 255 1) ::
      claim.body.drop 1 from rfl, evaluator% evalBody.eq_9, evaluator% evalTerm.eq_5]
  rfl

private def firstEvent := event 0 caller "read-after-stage" cacheRequest 1
private def env1 (x seed : Fin 256) := ("afterStage", value 1) :: inputs x seed

private theorem readStage (p : Provider) (x seed : Fin 256) (cached : p cacheRequest = .value (value 1)) :
    runFrom p 1 (inputs x seed) (active caller []) =
      runFrom p 2 (env1 x seed) (active caller [firstEvent]) := by
  unfold runFrom
  rw [show claim.body.drop 1 = .bind "afterStage" (.scalar (.uint 255))
    (.witnessCall "read-after-stage" "cache" []) :: claim.body.drop 2 from rfl,
    evaluator% evalBody.eq_6, evaluator% evalTerm.eq_16, evaluator% evalTerms.eq_3]
  simp only [Bind.bind, Pure.pure, cache p "read-after-stage" caller [] cached, coerce,
    evaluator% liftResult.eq_def]
  rfl

private theorem checkStage (p : Provider) (x seed : Fin 256) :
    runFrom p 2 (env1 x seed) (active caller [firstEvent]) =
      runFrom p 3 (env1 x seed) (active caller [firstEvent]) := by
  unfold runFrom
  rw [show claim.body.drop 2 = .assert (.eq (.ref "afterStage") (.uint 255 1)) ::
      claim.body.drop 3 from rfl, evaluator% evalBody.eq_8, evaluator% evalTerm.eq_9]
  simp only [evaluator% evalTerms.eq_4, evaluator% evalTerms.eq_3, evaluator% evalTerm.eq_6,
    evaluator% evalTerm.eq_5, show (env1 x seed).lookup "afterStage" = some (value 1) from rfl,
    show evaluator% canonicalScalar ctx (.uint 255 1) = Bool.true from rfl, ↓reduceIte,
    Bind.bind, Pure.pure, eqOne, evaluator% liftResult.eq_def, evaluator% runtimeScalar.eq_def, Except.pure]

private def env2 (x seed : Fin 256) := ("first", value x) :: env1 x seed
private def env3 (x seed : Fin 256) := ("second", value x) :: env2 x seed
private def half (x seed : Fin 256) := [firstEvent] ++ fetchEvents 1 x seed
def tape (x seed : Fin 256) := half x seed ++ fetchEvents 3 x seed

private theorem firstFetch (admitted : syntacticPreflight {} TypedWitness.scalarProgram = .ok ())
    (p : Provider) (x seed : Fin 256) (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest seed) = .value (value x)) :
    runFrom p 3 (env1 x seed) (active caller [firstEvent]) =
      runFrom p 4 (env2 x seed) (active caller (half x seed)) := by
  unfold runFrom
  rw [show claim.body.drop 3 = .bind "first" (.scalar (.uint 255)) (.call "fetch" [.ref "seed"]) ::
      claim.body.drop 4 from rfl, evaluator% evalBody.eq_6]
  simp only [Bind.bind, fetchCall admitted p x seed cached found 4081 [firstEvent] (env1 x seed) rfl,
    evaluator% liftResult.eq_def, coerce]
  rfl

private theorem secondFetch (admitted : syntacticPreflight {} TypedWitness.scalarProgram = .ok ())
    (p : Provider) (x seed : Fin 256) (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest seed) = .value (value x)) :
    runFrom p 4 (env2 x seed) (active caller (half x seed)) =
      runFrom p 5 (env3 x seed) (active caller (tape x seed)) := by
  unfold runFrom
  rw [show claim.body.drop 4 = .bind "second" (.scalar (.uint 255)) (.call "fetch" [.ref "seed"]) ::
      claim.body.drop 5 from rfl, evaluator% evalBody.eq_6]
  simp only [Bind.bind, fetchCall admitted p x seed cached found 4080 (half x seed) (env2 x seed) rfl,
    evaluator% liftResult.eq_def, coerce]
  rfl

private theorem checkExpected (p : Provider) (x seed : Fin 256) (n : Nat) (name : String)
    (index : n = 5 ∨ n = 6)
    (body : claim.body.drop n = .assert (.eq (.ref name) (.ref "expected")) :: claim.body.drop (n + 1))
    (arg : (env3 x seed).lookup name = some (value x)) :
    runFrom p n (env3 x seed) (active caller (tape x seed)) =
      runFrom p (n + 1) (env3 x seed) (active caller (tape x seed)) := by
  unfold runFrom
  have fuel : 4096 - n = 4096 - (n + 5) + 5 := by omega
  rw [body, fuel, evaluator% evalBody.eq_8, evaluator% evalTerm.eq_9]
  simp only [evaluator% evalTerms.eq_4, evaluator% evalTerms.eq_3, evaluator% evalTerm.eq_6,
    arg, show (env3 x seed).lookup "expected" = some (value x) from rfl,
    Bind.bind, Pure.pure, eqSelf, evaluator% liftResult.eq_def, evaluator% runtimeScalar.eq_def, Except.pure]
  rw [show 4096 - (n + 5) + 4 = 4096 - (n + 1) from by omega]

def observation (x seed : Fin 256) : ExecutionObservation := {
  result := .success (value x), cursor := 5, tape := tape x seed
  journal := [("cache/last", value 1), ("cache/last", value x)]
  stagedState := [("cache/last", value x)] }

private def finalState (x seed : Fin 256) : MachineState := {
  path := caller, tape := tape x seed, cursor := 5
  journal := (observation x seed).journal
  stagedState := (observation x seed).stagedState }

private theorem finish (p : Provider) (x seed : Fin 256) :
    runFrom p 7 (env3 x seed) (active caller (tape x seed)) = (.ok (value x), finalState x seed) := by
  unfold runFrom
  rw [show claim.body.drop 7 =
      [.stage "private" "cache/last" (.scalar (.uint 255)) (.ref "second"),
       .return (some (.ref "expected"))] from rfl, evaluator% evalBody.eq_9, evaluator% evalTerm.eq_6]
  simp only [evaluator% evalBody.eq_5, evaluator% evalTerm.eq_6,
    show (env3 x seed).lookup "second" = some (value x) from rfl,
    show (env3 x seed).lookup "expected" = some (value x) from rfl,
    show claim.result = .scalar (.uint 255) from rfl,
    Bind.bind, Pure.pure, evaluator% liftResult.eq_def, coerce, stageByte]
  rfl

private theorem bodyRun (admitted : syntacticPreflight {} TypedWitness.scalarProgram = .ok ())
    (p : Provider) (x seed : Fin 256) (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest seed) = .value (value x)) :
    evaluator% evalBody 4096 TypedWitness.scalarProgram ctx grants p claim (inputs x seed)
      claim.body {path := caller} = (.ok (value x), finalState x seed) := by
  change runFrom p 0 (inputs x seed) {path := caller} = _
  rw [beginStage, readStage p x seed cached, checkStage, firstFetch admitted p x seed cached found,
    secondFetch admitted p x seed cached found,
    checkExpected p x seed 5 "first" (.inl rfl) rfl rfl,
    checkExpected p x seed 6 "second" (.inr rfl) rfl rfl, finish]

end

private theorem schemaOfAdmission (a : NativeAdmission)
    (ok : admitNativeReplay {} TypedWitness.scalarProgram "scalar" = .ok a) :
    a.externalInputs = schema := by
  have original : evaluator% externalInputSchema TypedWitness.scalarProgram "scalar" = .ok schema := by rfl
  simp only [admitNativeReplay, original, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; rfl

def recordFor (x seed : Fin 256) : RecordedInvocation :=
  ⟨TypedWitness.scalarProgram, "scalar", inputs x seed, [], grants, observation x seed⟩

/-- Closed compiler preconditions tested by the recording driver. -/
def ready : _root_.Bool :=
  (syntacticPreflight {} TypedWitness.scalarProgram).isOk &&
  (admitNativeReplay {} TypedWitness.scalarProgram "scalar").isOk

/-- An exact result of the production interpreter, including every event field,
both journal writes and the final provider-visible value of the staged key. -/
theorem recorded (checked : ready = Bool.true)
    (p : Provider) (x seed : Fin 256) (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest seed) = .value (value x)) :
    recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar" (inputs x seed) [] grants p =
      .ok (recordFor x seed) := by
  unfold ready at checked
  cases hp : syntacticPreflight {} TypedWitness.scalarProgram with
  | error e => simp [hp, Except.isOk, Except.toBool] at checked
  | ok u =>
    cases ha : admitNativeReplay {} TypedWitness.scalarProgram "scalar" with
    | error e => simp [ha, Except.isOk, Except.toBool] at checked
    | ok a =>
      have pre : syntacticPreflight {} TypedWitness.scalarProgram = .ok () := hp
      simp only [recordInvocation, ha, Bind.bind, Except.bind, Pure.pure, Except.pure,
        schemaOfAdmission a ha, normalize, environment, entered,
        show [claim.id] = caller from rfl, bodyRun pre p x seed cached found]
      rfl

open SDKScalarElaboration (Step writes)
def request (x seed : Fin 256) : Request := ⟨x, seed, 1, 1, x, 1, x⟩

private def call (r : Request) : Step → Option (List DeclarationId × String × String × List RuntimeValue)
  | .ask path site name args => some (path, site, name, args.map fun arg => value (arg.value r))
  | _ => none

def projects (r : Request) (obs : ExecutionObservation) : Prop :=
  obs.result = .success (value r.expected) ∧ obs.cursor = 5 ∧
  obs.tape.map (·.ordinal) = [0, 1, 2, 3, 4] ∧
  (SDKScalarElaboration.extract TypedWitness.scalarProgram).map (fun s => s.1.filterMap (call r)) =
    some (obs.tape.map fun e => (e.path, e.site, e.name, e.arguments)) ∧
  obs.tape.map (·.reply) =
    [.value (value r.staged), .value (value r.firstRead), .value (value r.firstLookup),
      .value (value r.secondRead), .value (value r.secondLookup)] ∧
  obs.journal = (writes r.expected).map (fun (_, k, v) => (k, value v)) ∧
  obs.stagedState = [("cache/last", value r.expected)]

theorem projection (r : Request) :
    projects r (observation r.expected r.seed) ↔ r.valid := by
  constructor
  · intro h
    have replies : [WitnessReply.value (value 1), .value (value 1), .value (value r.expected),
          .value (value 1), .value (value r.expected)] = _ := h.2.2.2.2.1
    simp only [List.cons.injEq, WitnessReply.value.injEq, value, RuntimeValue.scalar.injEq,
      Value.uint.injEq, ← Fin.ext_iff] at replies
    simp only [Request.valid]
    grind
  · intro valid
    unfold projects
    rw [SDKScalarElaboration.expanded, valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1, valid.2.2.2.2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A symbolic request describes this recording exactly when its five
candidate replies pass the extracted schedule. -/
theorem successful (checked : ready = Bool.true) (r : Request) (p : Provider)
    (cached : p cacheRequest = .value (value 1))
    (found : p (lookupRequest r.seed) = .value (value r.expected)) :
    SDKScalarElaboration.run TypedWitness.scalarProgram r = some (r.expected, writes r.expected) ↔
      ∃ inv, recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar"
        (inputs r.expected r.seed) [] grants p = .ok inv ∧ projects r inv.observation := by
  rw [recorded checked p _ _ cached found, SDKScalarElaboration.source_iff]
  simp only [Except.ok.injEq, exists_eq_left', and_true]
  exact (projection r).symm

def oracle (x : Fin 256) : Provider := fun req =>
  if req.name == "cache" then .value (value 1)
  else if req.name == "lookup" then .value (value x)
  else .failure "unknown callback"

/-- For every expected byte and seed, exhibit a concrete provider and
a matching invocation without assuming any callback answers. -/
theorem realizable (checked : ready = Bool.true) (x seed : Fin 256) :
    recordInvocation {} 4096 ctx TypedWitness.scalarProgram "scalar" (inputs x seed) [] grants (oracle x) =
      .ok (recordFor x seed) ∧
    projects (request x seed) (recordFor x seed).observation ∧
    SDKScalarElaboration.run TypedWitness.scalarProgram (request x seed) = some (x, writes x) := by
  have valid : (request x seed).valid := ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨recorded checked _ _ _ rfl rfl, (projection _).mpr valid,
    (SDKScalarElaboration.source_iff _ _ _).mpr ⟨valid, rfl, rfl⟩⟩

/-- Conditional on erased preflight and a returned replay report. The
source run itself establishes absence of rejected host boundaries. -/
theorem replayed (checked : ready = Bool.true)
    (erased : syntacticPreflight {} (Witness.eraseProgram TypedWitness.scalarProgram) = .ok ())
    (x seed : Fin 256) (report : ReplayReport)
    (replay : replayInvocation {} 4096 ctx (recordFor x seed) (inputs x seed) = .ok report) :
    report.matchesRecordedSource = Bool.true ∧
    report.execution.result = .success (value x) ∧ report.execution.cursor = 5 ∧
    report.execution.tape = tape x seed ∧ report.execution.stagedState = [] ∧
    report.execution.journal = [] := by
  have pre : syntacticPreflight {} TypedWitness.scalarProgram = .ok () := by
    cases he : syntacticPreflight {} TypedWitness.scalarProgram with
    | error e => simp [ready, he, Except.isOk, Except.toBool] at checked
    | ok u => rfl
  have admitted : InvocationBoundaryAdmission {} 4096 ctx TypedWitness.scalarProgram "scalar"
      (inputs x seed) [] grants (oracle x) := by
    intro a normalized spec decl env admission norm specOk envOk
    rw [schemaOfAdmission a admission, normalize] at norm
    cases norm
    rw [entered] at specOk
    cases specOk
    rw [environment] at envOk
    cases envOk
    change (evaluator% evalBody 4096 TypedWitness.scalarProgram ctx grants (oracle x) claim
      (inputs x seed) claim.body {path := caller}).2.boundaryRejections = []
    rw [bodyRun pre (oracle x) x seed rfl rfl]
    rfl
  exact recordInvocation_replayInvocation_matches _ _ _ _ _ _ _ _ _ _ _ _
    pre erased admitted (realizable checked x seed).1 replay

end Noctium.SDKScalarRecording
