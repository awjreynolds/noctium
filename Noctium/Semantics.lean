import Noctium.Semantics.EffectStep

namespace Noctium

def evaluationCapabilities (ctx : EvalContext) : Capabilities :=
  {nativeModulus := ctx.modulus, typedBoolean := true, poseidon2 := true, persistentHash32 := true,
    persistentHashVector32 := true, persistentHashNative := true,
    sha512 := true, keccak256 := true,
    bytes32Conversions := true, hashToCurve := true,
    jubjub := true, foreignValues := true,
    foreignArithmetic := true, foreignByteConversions := true}

def Circuit.run (ctx : EvalContext) (c : Circuit) (env : EvalEnv)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String EvalEnv := do
  match c.validate (evaluationCapabilities ctx) with
  | .error diagnostic => throw diagnostic.message
  | .ok _ => pure ()
  if !uniqueNames (env.map Prod.fst) then throw "duplicate input value"
  for (name, _) in env do
    if !(c.inputs.any (·.name == name)) then throw s!"undeclared input value '{name}'"
  for input in c.inputs do
    let some raw := env.lookup input.name | throw (report (.missingInput input.name))
    let some value := raw.as input.ty | throw s!"input type mismatch for '{input.name}'"
    if !canonical ctx input.ty value then throw s!"noncanonical input '{input.name}'"
  runConstraints ctx env c.constraints report
  c.outputs.mapM fun output => do
    pure (output.name, Value.pack output.ty (← output.value.eval ctx env))

/-- A single Bytes32-keyed List reset updates only that map entry. Keep this
equation named and explicit so source proofs can project the changed tree
without expanding the private recursive tree writer globally. -/
theorem runEffectWithEnv_listReset_bytes32
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name : String) (span : SourceSpan) (bytes : List Nat)
    (entries : List (Value × LedgerValue))
    (accountIdBinding : env.lookup "accountId" = some (.bytes 32 bytes))
    (bytesLength : bytes.length = 32)
    (bytesInRange : ∀ byte ∈ bytes, byte ≤ 255)
    (rootLookup : state.trees.lookup name = some (.map entries)) :
    runEffectWithEnv ctx (.listReset name
      [.mk (.bytes 32) (.disclose span (.ref "accountId"))]) env state =
      .ok (env, {state with trees := updateAssoc name (.map (updateAssoc
        (.bytes 32 bytes) (.list []) entries)) state.trees}) := by
  have noOutOfRange : ¬ ∃ byte, byte ∈ bytes ∧ 255 < byte := by
    rintro ⟨byte, member, tooLarge⟩
    exact (Nat.not_lt_of_ge (bytesInRange byte member)) tooLarge
  have allBytes : bytes.all (· ≤ 255) = true := by
    apply List.all_eq_true.mpr
    intro byte member
    simp [bytesInRange byte member]
  have keyEval : (Expr.disclose span (.ref "accountId") : Expr (.bytes 32)).eval ctx env =
      .ok bytes := by
    simp [Expr.eval, Value.as, canonical, accountIdBinding, bytesLength, allBytes]
    have pureBytes : (pure bytes : Except String (List Nat)) = .ok bytes := rfl
    exact pureBytes
  have pathEval : evaluatePath ctx env
      [.mk (.bytes 32) (.disclose span (.ref "accountId"))] =
      .ok [.bytes 32 bytes] := by
    have packed : (pure (Value.pack (.bytes 32) bytes) : Except String Value) =
        .ok (.bytes 32 bytes) := rfl
    simp [evaluatePath, keyEval, bytesLength, canonical, noOutOfRange, packed,
      List.mapM_cons, List.mapM_nil, Except.bind, Bind.bind]
    have empty : (pure ([] : List Value) : Except String (List Value)) = .ok [] := rfl
    rw [empty]
    have one : (pure ([Value.bytes 32 bytes] : List Value) : Except String (List Value)) =
        .ok [Value.bytes 32 bytes] := rfl
    change (pure ([Value.bytes 32 bytes] : List Value) : Except String (List Value)) =
      .ok [Value.bytes 32 bytes]
    exact one
  have treeUpdate : treeSet (.map entries) [.bytes 32 bytes] (.list []) =
      some (.map (updateAssoc (.bytes 32 bytes) (.list []) entries)) := by
    simp [treeSet, updateAssoc]
  simp [runEffectWithEnv,
    pathEval, rootLookup, treeUpdate, updateAssoc,
    Except.bind, Bind.bind]
  rfl

theorem recipientTag_eval (ctx : EvalContext) (env : EvalEnv) (isContract : Expr .bool)
    (field : 1 < ctx.modulus) :
    (Wire.recipientTag isContract).eval ctx env =
      (Wire.selectedRecipientTag isContract).eval ctx env := by
  have positive : 0 < ctx.modulus := by omega
  have width : 1 ≤ maxByteLiteralLength := by decide
  unfold Wire.recipientTag
  split
  · rename_i literal
    cases literal <;>
      simp [Wire.selectedRecipientTag, Expr.eval, bind, Except.bind, pure, Except.pure,
        field, positive, width, nativeFieldBytesLE, nativeFieldBytesLE.go]
  · rfl

/-- A receive, a spend or a payment fails when the call has already claimed that coin in the same
way, whichever effect recorded the claim. -/
theorem runEffectsWithEnv_repeated_coin (ctx : EvalContext) (before after : List Effect)
    (env reachedEnv : EvalEnv) (state reached : LedgerState) (action : ShieldedAction)
    (nonce color : Expr (.bytes 32)) (amount : Expr (.uint (2 ^ 128 - 1)))
    (address : Expr (.bytes 32)) (value : List Nat)
    (ran : runEffectsWithEnv ctx before env state = .ok (reachedEnv, reached))
    (evaluated : (Wire.shieldedActionDigest action nonce color amount address).eval ctx
      reachedEnv = .ok value)
    (claimed : (action.kind, value) ∈ reached.shieldedClaims) :
    runEffectsWithEnv ctx (before ++ .shielded action nonce color amount address :: after) env
      state = .error "shielded claim repeated in one call" := by
  have failed := runEffectsWithEnv_repeated_claim ctx before after env reachedEnv state reached
    _ _ value ran evaluated claimed
  simp only [runEffectsWithEnv] at ran failed ⊢
  rw [List.foldlM_append, ran] at failed ⊢
  exact failed

/-- Execute ordered effects while preserving the historical state-only result. -/
def runEffects (ctx : EvalContext) (effects : List Effect) (env : EvalEnv)
    (state : LedgerState) : Except String LedgerState := do
  let (_, next) ← runEffectsWithEnv ctx effects env state
  pure next

/-- A top-level Counter increment succeeds when its stored UInt64 value is
canonical and has room for one more count. This equation keeps the evaluator's
private tree and overflow helpers behind the public ordered-effect interface. -/
theorem runEffectWithEnv_counterAdjust_top_increment
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (current : Nat)
    (lookup : state.trees.lookup name =
      some (.scalar (.uint (2 ^ 64 - 1) current)))
    (canonicalCurrent : current < ctx.modulus)
    (room : current < 2 ^ 64 - 1)
    (canonicalOne : 1 < ctx.modulus) :
    runEffectWithEnv ctx
      (.counterAdjust name [] false (.uint (2 ^ 32 - 1) 1)) env state =
    .ok (env, {state with trees := updateAssoc name (.scalar (.uint (2 ^ 64 - 1) (current + 1))) state.trees}) := by
  have currentBound : current ≤ 2 ^ 64 - 1 := by omega
  have currentNotTooLarge : ¬ (2 ^ 64 - 1) < current := by omega
  have noOverflow : ¬ (2 ^ 64 - 1 - 1) < current := by omega
  have uint64Policy : 2 ^ 64 - 1 ≤ ScalarPolicy.maxUint := by decide
  have uint32Policy : 2 ^ 32 - 1 ≤ ScalarPolicy.maxUint := by decide
  simp [runEffectWithEnv,
    evaluatePath, counterValueAt, canonical_eq,
    Expr.eval, Value.as, adjustCounter, treeSet, treeLookup, lookup,
    uint64Policy, uint32Policy,
    currentNotTooLarge, noOverflow, Nat.not_le_of_gt canonicalCurrent,
    canonicalOne]
  rfl

/-- Execute source effects with optional scalar read/write and require guards.
Inactive reads bind their canonical zero without touching state or keys.
Retain the resulting environment for returns and source-level proofs. -/
def runEffectsWithGuardsAndEnv (ctx : EvalContext) (effects : List Effect)
    (guards : List (Option (Expr .bool))) (env : EvalEnv)
    (state : LedgerState)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String (EvalEnv × LedgerState) := do
  unless guards.isEmpty || guards.length == effects.length do
    throw "effect guard metadata length mismatch"
  if guards.all Option.isNone then
    runEffectsWithEnv ctx effects env state report
  else do
    let mut env := env
    let mut next := state
    for (effect, index) in effects.zipIdx do
      let guard := guards[index]?.getD none
      let (updatedEnv, updatedState) ← runGuardedEffectStep ctx env next effect guard report
      env := updatedEnv
      next := updatedState
    pure (env, next)

/-- A failed guard is returned before a guarded require effect runs. -/
theorem runEffectsWithGuardsAndEnv_singleton_guard_error_require
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition required : Expr .bool) (message : String)
    (failed : condition.eval ctx env = .error message) :
    runEffectsWithGuardsAndEnv ctx [.require required] [some condition] env state =
      .error message := by
  have stepFailed : runGuardedEffectStep ctx env state (.require required)
      (some condition) = .error message := by
    dsimp only [runGuardedEffectStep, Option.isSome_some]
    simp [failed, Except.bind, Bind.bind]
  simp [runEffectsWithGuardsAndEnv, stepFailed]

/-- A failed guard is returned before a guarded Cell read runs. -/
theorem runEffectsWithGuardsAndEnv_singleton_guard_error_readCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition : Expr .bool) (name destination : String) (ty : Ty)
    (message : String)
    (failed : condition.eval ctx env = .error message) :
    runEffectsWithGuardsAndEnv ctx [.readCell name destination ty]
      [some condition] env state = .error message := by
  have stepFailed : runGuardedEffectStep ctx env state
      (.readCell name destination ty) (some condition) = .error message := by
    dsimp only [runGuardedEffectStep, Option.isSome_some]
    simp [failed, Except.bind, Bind.bind]
  simp [runEffectsWithGuardsAndEnv, stepFailed]

/-- A failed guard is returned before a guarded Map read runs. -/
theorem runEffectsWithGuardsAndEnv_singleton_guard_error_readMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition : Expr .bool) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (message : String)
    (failed : condition.eval ctx env = .error message) :
    runEffectsWithGuardsAndEnv ctx
      [.readMap name destination keyTy valueTy key] [some condition] env state =
        .error message := by
  have stepFailed : runGuardedEffectStep ctx env state
      (.readMap name destination keyTy valueTy key) (some condition) =
        .error message := by
    dsimp only [runGuardedEffectStep, Option.isSome_some]
    simp [failed, Except.bind, Bind.bind]
  simp [runEffectsWithGuardsAndEnv, stepFailed]

/-- A failed guard is returned before a guarded Cell write runs. -/
theorem runEffectsWithGuardsAndEnv_singleton_guard_error_writeCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition : Expr .bool) (name : String) (ty : Ty) (value : Expr ty)
    (message : String)
    (failed : condition.eval ctx env = .error message) :
    runEffectsWithGuardsAndEnv ctx [.writeCell name ty value]
      [some condition] env state = .error message := by
  have stepFailed : runGuardedEffectStep ctx env state
      (.writeCell name ty value) (some condition) = .error message := by
    dsimp only [runGuardedEffectStep, Option.isSome_some]
    simp [failed, Except.bind, Bind.bind]
  simp [runEffectsWithGuardsAndEnv, stepFailed]

/-- A failed guard is returned before a guarded Map write runs. -/
theorem runEffectsWithGuardsAndEnv_singleton_guard_error_writeMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition : Expr .bool) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (message : String)
    (failed : condition.eval ctx env = .error message) :
    runEffectsWithGuardsAndEnv ctx
      [.writeMap name keyTy valueTy key value] [some condition] env state =
        .error message := by
  have stepFailed : runGuardedEffectStep ctx env state
      (.writeMap name keyTy valueTy key value) (some condition) =
        .error message := by
    dsimp only [runGuardedEffectStep, Option.isSome_some]
    simp [failed, Except.bind, Bind.bind]
  simp [runEffectsWithGuardsAndEnv, stepFailed]

private theorem runGuardedActiveEffect_writeCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) :
    runGuardedActiveEffect ctx env state (.writeCell name ty value) =
      runEffectWithEnv ctx (.writeCell name ty value) env state := rfl

private theorem runGuardedActiveEffect_writeMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy) :
    runGuardedActiveEffect ctx env state
      (.writeMap name keyTy valueTy key value) =
      runEffectWithEnv ctx (.writeMap name keyTy valueTy key value) env state := rfl

theorem runGuardedActiveEffect_readCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String) (ty : Ty) :
    runGuardedActiveEffect ctx env state (.readCell name destination ty) =
      runEffectWithEnv ctx (.readCell name destination ty) env state := rfl

private theorem runGuardedActiveEffect_readMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) :
    runGuardedActiveEffect ctx env state
      (.readMap name destination keyTy valueTy key) =
      runEffectWithEnv ctx (.readMap name destination keyTy valueTy key) env state := rfl

theorem runGuardedActiveEffect_require (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (condition : Expr .bool) :
    runGuardedActiveEffect ctx env state (.require condition) =
      runEffectWithEnv ctx (.require condition) env state := rfl

/-- An unguarded Cell read in a guarded fold has the ordinary source effect. -/
theorem runGuardedEffectStep_unguarded_readCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String) (ty : Ty) :
    runGuardedEffectStep ctx env state (.readCell name destination ty) none =
      runEffectsWithEnv ctx [.readCell name destination ty] env state := by
  rw [runGuardedEffectStep_unguarded, runGuardedActiveEffect_readCell]
  exact (runEffectsWithEnv_singleton ctx (.readCell name destination ty) env state).symm

/-- An unguarded Map read in a guarded fold has the ordinary source effect. -/
theorem runGuardedEffectStep_unguarded_readMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) :
    runGuardedEffectStep ctx env state
      (.readMap name destination keyTy valueTy key) none =
        runEffectsWithEnv ctx [.readMap name destination keyTy valueTy key] env state := by
  rw [runGuardedEffectStep_unguarded, runGuardedActiveEffect_readMap]
  exact (runEffectsWithEnv_singleton ctx (.readMap name destination keyTy valueTy key) env state).symm

/-- An unguarded absent-key requirement in a guarded fold has the ordinary
source effect. -/
theorem runGuardedEffectStep_unguarded_requireAbsent (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (keyTy : Ty)
    (key : Expr keyTy) :
    runGuardedEffectStep ctx env state (.requireAbsent name keyTy key) none =
      runEffectsWithEnv ctx [.requireAbsent name keyTy key] env state := by
  rw [runGuardedEffectStep_unguarded]
  exact runGuardedActiveEffect_eq_runEffectsWithEnv ctx env state _

/-- An unguarded require in a guarded fold has the ordinary source effect. -/
theorem runGuardedEffectStep_unguarded_require (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (condition : Expr .bool) :
    runGuardedEffectStep ctx env state (.require condition) none =
      runEffectsWithEnv ctx [.require condition] env state := by
  rw [runGuardedEffectStep_unguarded, runGuardedActiveEffect_require]
  exact (runEffectsWithEnv_singleton ctx (.require condition) env state).symm

/-- An unguarded Cell write in a guarded fold has the ordinary source effect. -/
theorem runGuardedEffectStep_unguarded_writeCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) :
    runGuardedEffectStep ctx env state (.writeCell name ty value) none =
      runEffectsWithEnv ctx [.writeCell name ty value] env state := by
  rw [runGuardedEffectStep_unguarded, runGuardedActiveEffect_writeCell]
  exact (runEffectsWithEnv_singleton ctx (.writeCell name ty value) env state).symm

/-- An unguarded Map write in a guarded fold has the ordinary source effect. -/
theorem runGuardedEffectStep_unguarded_writeMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy) :
    runGuardedEffectStep ctx env state
      (.writeMap name keyTy valueTy key value) none =
        runEffectsWithEnv ctx [.writeMap name keyTy valueTy key value] env state := by
  rw [runGuardedEffectStep_unguarded, runGuardedActiveEffect_writeMap]
  exact (runEffectsWithEnv_singleton ctx (.writeMap name keyTy valueTy key value) env state).symm

private theorem runGuardedEffectStep_active_writeCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runGuardedEffectStep ctx env state (.writeCell name ty value) (some guard) =
      runGuardedActiveEffect ctx env state (.writeCell name ty value) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [active, Except.bind, Bind.bind]
  cases step : runGuardedActiveEffect ctx env state (.writeCell name ty value) with
  | error err => rfl
  | ok result => cases result <;> rfl

theorem runGuardedEffectStep_unguarded_readMember (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) :
    runGuardedEffectStep ctx env state (.readMember name destination keyTy valueTy key) none =
      runEffectWithEnv ctx (.readMember name destination keyTy valueTy key) env state := by
  exact runGuardedEffectStep_unguarded ctx env state _

theorem runGuardedEffectStep_writeCell_of_true (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) (guard : Expr .bool) (active : guard.eval ctx env = .ok true) :
    runGuardedEffectStep ctx env state (.writeCell name ty value) (some guard) =
      runEffectWithEnv ctx (.writeCell name ty value) env state := by
  rw [runGuardedEffectStep_active_writeCell _ _ _ _ _ _ _ active,
    runGuardedActiveEffect_writeCell]

private theorem runGuardedEffectStep_active_writeMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runGuardedEffectStep ctx env state
      (.writeMap name keyTy valueTy key value) (some guard) =
      runGuardedActiveEffect ctx env state (.writeMap name keyTy valueTy key value) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [active, Except.bind, Bind.bind]
  cases step : runGuardedActiveEffect ctx env state
      (.writeMap name keyTy valueTy key value) with
  | error err => rfl
  | ok result => cases result <;> rfl

theorem runGuardedEffectStep_active_readCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String) (ty : Ty)
    (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runGuardedEffectStep ctx env state (.readCell name destination ty) (some guard) =
      runGuardedActiveEffect ctx env state (.readCell name destination ty) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [active, Except.bind, Bind.bind]
  cases step : runGuardedActiveEffect ctx env state (.readCell name destination ty) with
  | error err => rfl
  | ok result => cases result <;> rfl

private theorem runGuardedEffectStep_active_readMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runGuardedEffectStep ctx env state
      (.readMap name destination keyTy valueTy key) (some guard) =
      runGuardedActiveEffect ctx env state (.readMap name destination keyTy valueTy key) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [active, Except.bind, Bind.bind]
  cases step : runGuardedActiveEffect ctx env state
      (.readMap name destination keyTy valueTy key) with
  | error err => rfl
  | ok result => cases result <;> rfl

theorem runGuardedEffectStep_active_require (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (condition guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runGuardedEffectStep ctx env state (.require condition) (some guard) =
      runGuardedActiveEffect ctx env state (.require condition) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [active, Except.bind, Bind.bind]
  cases step : runGuardedActiveEffect ctx env state (.require condition) with
  | error err => rfl
  | ok result => cases result <;> rfl

/-- An active guarded Cell write has the same transition as the unguarded write. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_writeCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String) (ty : Ty)
    (value : Expr ty) (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.writeCell name ty value] [some guard] env state =
      runEffectWithEnv ctx (.writeCell name ty value) env state := by
  simp [runEffectsWithGuardsAndEnv, active,
    runGuardedEffectStep_active_writeCell]
  exact runGuardedActiveEffect_writeCell ctx env state name ty value

/-- An active guarded Map write has the same transition as the unguarded write. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_writeMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.writeMap name keyTy valueTy key value] [some guard] env state =
      runEffectWithEnv ctx (.writeMap name keyTy valueTy key value) env state := by
  simp [runEffectsWithGuardsAndEnv, active,
    runGuardedEffectStep_active_writeMap]
  exact runGuardedActiveEffect_writeMap ctx env state name keyTy valueTy key value

/-- An active guarded Cell read follows the reference evaluator. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_readCell (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String) (ty : Ty)
    (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.readCell name destination ty] [some guard] env state =
      runEffectWithEnv ctx (.readCell name destination ty) env state := by
  simp [runEffectsWithGuardsAndEnv, active,
    runGuardedEffectStep_active_readCell]
  exact runGuardedActiveEffect_readCell ctx env state name destination ty

/-- An active guarded Map read follows the reference evaluator. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_readMap (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.readMap name destination keyTy valueTy key]
      [some guard] env state =
      runEffectWithEnv ctx (.readMap name destination keyTy valueTy key) env state := by
  simp [runEffectsWithGuardsAndEnv, active,
    runGuardedEffectStep_active_readMap]
  exact runGuardedActiveEffect_readMap ctx env state name destination keyTy valueTy key

/-- An active guarded require follows the reference evaluator. -/
theorem runEffectsWithGuardsAndEnv_singleton_active_require (ctx : EvalContext)
    (env : EvalEnv) (state : LedgerState) (condition guard : Expr .bool)
    (active : guard.eval ctx env = .ok true) :
    runEffectsWithGuardsAndEnv ctx [.require condition] [some guard] env state =
      runEffectWithEnv ctx (.require condition) env state := by
  simp [runEffectsWithGuardsAndEnv, active,
    runGuardedEffectStep_active_require]
  exact runGuardedActiveEffect_require ctx env state condition

private theorem runGuardedEffectStep_inactive_writeCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (ty : Ty) (value : Expr ty) (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false) :
    runGuardedEffectStep ctx env state (.writeCell name ty value) (some guard) =
      .ok (env, state) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [inactive, Except.bind, Bind.bind, Pure.pure, Except.pure]

private theorem runGuardedEffectStep_inactive_writeMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false) :
    runGuardedEffectStep ctx env state
      (.writeMap name keyTy valueTy key value) (some guard) = .ok (env, state) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [inactive, Except.bind, Bind.bind, Pure.pure, Except.pure]

private theorem runGuardedEffectStep_inactive_readCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name destination : String) (ty : Ty) (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false)
    (defaultValid : defaultValue ty = .ok (Value.pack ty (defaultDenote ty))) :
    runGuardedEffectStep ctx env state (.readCell name destination ty) (some guard) =
      .ok ((destination, Value.pack ty (defaultDenote ty)) :: env, state) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [inactive, defaultValid, Except.bind, Bind.bind, Pure.pure, Except.pure]

private theorem runGuardedEffectStep_inactive_readMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false)
    (defaultValid : defaultValue valueTy =
      .ok (Value.pack valueTy (defaultDenote valueTy))) :
    runGuardedEffectStep ctx env state
      (.readMap name destination keyTy valueTy key) (some guard) =
      .ok ((destination, Value.pack valueTy (defaultDenote valueTy)) :: env, state) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [inactive, defaultValid, Except.bind, Bind.bind, Pure.pure, Except.pure]

theorem runGuardedEffectStep_inactive_require
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false) :
    runGuardedEffectStep ctx env state (.require condition) (some guard) =
      .ok (env, state) := by
  dsimp only [runGuardedEffectStep, Option.isSome_some]
  simp [inactive, Except.bind, Bind.bind, Pure.pure, Except.pure]

/-- An inactive guarded require leaves the source frame unchanged without
evaluating its condition. -/
theorem runEffectsWithGuardsAndEnv_singleton_inactive_require
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (condition guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false) :
    runEffectsWithGuardsAndEnv ctx [.require condition] [some guard] env state =
      .ok (env, state) := by
  simp [runEffectsWithGuardsAndEnv,
    runGuardedEffectStep_inactive_require, inactive]

/-- An inactive guarded Cell write preserves the source frame. -/
theorem runEffectsWithGuardsAndEnv_singleton_inactive_writeCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (ty : Ty) (value : Expr ty) (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false) :
    runEffectsWithGuardsAndEnv ctx [.writeCell name ty value] [some guard] env state =
      .ok (env, state) := by
  simp [runEffectsWithGuardsAndEnv, inactive,
    runGuardedEffectStep_inactive_writeCell]

/-- An inactive guarded Map write preserves the source frame. -/
theorem runEffectsWithGuardsAndEnv_singleton_inactive_writeMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) (name : String)
    (keyTy valueTy : Ty) (key : Expr keyTy) (value : Expr valueTy)
    (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false) :
    runEffectsWithGuardsAndEnv ctx [.writeMap name keyTy valueTy key value]
      [some guard] env state = .ok (env, state) := by
  simp [runEffectsWithGuardsAndEnv, inactive,
    runGuardedEffectStep_inactive_writeMap]

/-- An inactive guarded Cell read binds its typed default without reading
state. `defaultValid` keeps oversized byte types' production error explicit. -/
theorem runEffectsWithGuardsAndEnv_singleton_inactive_readCell
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name destination : String) (ty : Ty) (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false)
    (defaultValid : defaultValue ty = .ok (Value.pack ty (defaultDenote ty))) :
    runEffectsWithGuardsAndEnv ctx [.readCell name destination ty] [some guard] env state =
      .ok ((destination, Value.pack ty (defaultDenote ty)) :: env, state) := by
  simp [runEffectsWithGuardsAndEnv, inactive, defaultValid,
    runGuardedEffectStep_inactive_readCell]

/-- An inactive guarded Map read binds its typed default without evaluating
the key or reading state. -/
theorem runEffectsWithGuardsAndEnv_singleton_inactive_readMap
    (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (guard : Expr .bool)
    (inactive : guard.eval ctx env = .ok false)
    (defaultValid : defaultValue valueTy =
      .ok (Value.pack valueTy (defaultDenote valueTy))) :
    runEffectsWithGuardsAndEnv ctx [.readMap name destination keyTy valueTy key]
      [some guard] env state =
        .ok ((destination, Value.pack valueTy (defaultDenote valueTy)) :: env, state) := by
  simp [runEffectsWithGuardsAndEnv, inactive, defaultValid,
    runGuardedEffectStep_inactive_readMap]

/-- Guarded state transition with the original state-only result type. -/
def runEffectsWithGuards (ctx : EvalContext) (effects : List Effect)
    (guards : List (Option (Expr .bool))) (env : EvalEnv)
    (state : LedgerState) : Except String LedgerState := do
  let (_, next) ← runEffectsWithGuardsAndEnv ctx effects guards env state
  pure next

def Constructor.defaults (fields : List StateDecl) : Except String LedgerState := do
  let mut state : LedgerState := {}
  for decl in fields do
    let name := decl.name
    match decl.kind with
    | .cell ty => state := { state with cells := (name, ← defaultValue ty) :: state.cells }
    | .map .. => state := { state with maps := (name, []) :: state.maps }
    | .tree schema =>
      let value ← match schema with
        | .set _ | .map .. => pure (LedgerValue.map [])
        | .counter => pure (.scalar (.uint (2 ^ 64 - 1) 0))
        | .list .. => pure (.list [])
        | .composite env ty => do
          let fields ← LedgerValueType.ledgerRecordFields env ty
          pure (.composite ty (← fields.mapM fun (_, t) => defaultValue t))
        | _ => throw s!"unsupported test state: {repr schema}"
      state := { state with trees := (name, value) :: state.trees }
    | _ => throw s!"unsupported test state: {repr decl.kind}"
  return state

def Constructor.initialize (ctx : EvalContext) (args : EvalEnv) (state : LedgerState)
    (init : ConstructorInitializer) : Except String LedgerState := do
  let .scalar (ty := ty) expr := init.value | throw "unsupported constructor: opaqueString"
  let value ← expr.eval ctx args
  return { state with cells := updateAssoc init.state (Value.pack ty value) state.cells }

def Constructor.runActions (ctor : Constructor) (ctx : EvalContext) (args : EvalEnv)
    (decls : List StateDecl) (initial : LedgerState)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String LedgerState := do
  let mut state := initial
  let mut env := args
  let mut actions := ctor.actions
  for row in ctor.mapInserts do
    actions := actions ++ [.mapInsert ⟨row.state, row.key, row.valueType, row.value, none⟩]
  for row in ctor.counterIncrements do
    actions := .counterIncrement row :: actions
  for row in ctor.setInserts do
    actions := actions ++ [.step (.setInsert row.name [row.key]) row.guard]
  for action in actions do
    let (effect, active) ← match action with
      | .step effect active => pure (effect, active)
      | .mapInsert row => do
        let .mk ty key := row.key
        pure (.writeMap row.state ty row.valueType key row.value, row.guard)
      | .counterIncrement row => pure (.counterAdjust row.state [] Bool.false row.amount, row.guard)
      | .initializeNestedMap name owner => pure (.emptyMapPath name [owner], none)
      | .insertNestedScalarMap name owner key ty value => pure (.writePath name [owner, key] ty value, none)
      | .initializeRecordCell name fields | .insertRecordMap name _ fields _ => do
        let some decl := decls.find? (·.name == name) | throw "constructor record state"
        match decl.kind, action with
        | .tree (.composite _ ty), .initializeRecordCell .. =>
          pure (.writeCompositePath name [] ty fields, none)
        | .tree (.map _ (.composite _ ty)), .insertRecordMap _ key _ guard =>
          pure (.writeCompositePath name [key] ty fields, guard)
        | _, _ => throw "constructor record schema"
      | _ => throw "unsupported constructor action"
    let (next, after) ← runEffectsWithGuardsAndEnv ctx [effect] [active] env state report
    env := next
    state := after
  return state

def Constructor.run (ctor : Constructor) (ctx : EvalContext) (args : EvalEnv)
    (fields : List StateDecl)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String LedgerState := do
  if ctor.witness.isSome then throw "unsupported constructor witness"
  let start ← Constructor.defaults fields
  let initialized ← ctor.initializers.foldlM (Constructor.initialize ctx args) start
  ctor.runActions ctx args fields initialized report

theorem Constructor.run_iff (ctor : Constructor) (ctx : EvalContext) (args : EvalEnv)
    (fields : List StateDecl) (after : LedgerState) :
    ctor.run ctx args fields = .ok after ↔
      ctor.witness = none ∧ ∃ start initialized,
        Constructor.defaults fields = .ok start ∧
        ctor.initializers.foldlM (Constructor.initialize ctx args) start = .ok initialized ∧
        ctor.runActions ctx args fields initialized = .ok after := by
  unfold Constructor.run
  cases witness : ctor.witness with
  | some =>
    simp
    intro impossible
    cases impossible
  | none =>
    cases start : Constructor.defaults fields with
    | error => simp [Bind.bind, Except.bind]
    | ok state =>
      cases written : ctor.initializers.foldlM (Constructor.initialize ctx args) state <;>
        simp [Bind.bind, Except.bind, *]

/-- Evaluate the source returns in order using the final effect environment. -/
def Entrypoint.evalReturns (ctx : EvalContext) (entry : Entrypoint)
    (finalEnv : EvalEnv) : Except String EvalEnv :=
  entry.returns.mapM fun output => do
    let value ← output.value.eval ctx finalEnv
    if !canonical ctx output.ty value then throw s!"noncanonical entrypoint return '{output.name}'"
    pure (output.name, Value.pack output.ty value)

def LedgerState.resetCallEffects (state : LedgerState) : LedgerState :=
  {state with
    shieldedClaims := []
    shieldedMints := []
    unshieldedMints := []
    unshieldedInputs := []
    unshieldedOutputs := []
    unshieldedSpendClaims := []}

/-- This is a specification evaluator, not a substitute for ledger proof checks. -/
def Entrypoint.run (ctx : EvalContext) (entry : Entrypoint) (env : EvalEnv)
    (state : LedgerState)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String (EvalEnv × LedgerState) := do
  match Disclosure.entrypoint entry with
  | .error diagnostic => throw diagnostic.message
  | .ok _ => pure ()
  let outputs ← entry.circuit.run ctx env report
  let state := state.resetCallEffects
  let (finalEnv, next) ←
    runEffectsWithGuardsAndEnv ctx entry.effects entry.effectGuards (outputs ++ env) state report
  let returned ← Entrypoint.evalReturns ctx entry finalEnv
  pure (outputs ++ returned, next)

structure PendingLedgerCall where
  outputs : EvalEnv
  candidate : LedgerState
  claims : Array PendingCallClaim

def Entrypoint.hasCallClaims (entry : Entrypoint) : Bool :=
  entry.effects.any fun effect => effect matches .claimContractCall ..

def Entrypoint.runPendingLedger (ctx : EvalContext) (entry : Entrypoint) (env : EvalEnv)
    (state : LedgerState)
    (report : EvaluationIssue → String := EvaluationIssue.message) : Except String PendingLedgerCall := do
  unless entry.hasCallClaims do
    let (outputs, next) ← entry.run ctx env state report
    return ⟨outputs, next, #[]⟩
  match Disclosure.entrypoint entry with
  | .error diagnostic => throw diagnostic.message
  | .ok _ => pure ()
  let outputs ← entry.circuit.run ctx env report
  let (finalEnv, next, claims) ← runEffectsPendingLedger ctx entry.effects entry.effectGuards
    (outputs ++ env) state.resetCallEffects report
  let returned ← Entrypoint.evalReturns ctx entry finalEnv
  return ⟨outputs ++ returned, next, claims⟩

theorem Entrypoint.runPendingLedger_without_claims (ctx : EvalContext) (entry : Entrypoint)
    (env : EvalEnv) (state : LedgerState) (absent : entry.hasCallClaims = false) :
    entry.runPendingLedger ctx env state =
      (entry.run ctx env state).map fun (outputs, next) => ⟨outputs, next, #[]⟩ := by
  unfold Entrypoint.runPendingLedger
  rw [absent]
  cases entry.run ctx env state <;> rfl

/-- A small optimization whose correctness does not depend on the backend or hash. -/
def pruneTrue : List (Expr .bool) → List (Expr .bool)
  | [] => []
  | .bool true :: rest => pruneTrue rest
  | condition :: rest => condition :: pruneTrue rest

def ConstraintsHold (ctx : EvalContext) (env : EvalEnv) : List (Expr .bool) → Prop
  | [] => True
  | condition :: rest => condition.eval ctx env = .ok true ∧ ConstraintsHold ctx env rest

theorem pruneTrue_preserves (ctx : EvalContext) (env : EvalEnv) (conditions : List (Expr .bool)) :
    ConstraintsHold ctx env (pruneTrue conditions) ↔ ConstraintsHold ctx env conditions := by
  induction conditions with
  | nil => rfl
  | cons condition rest ih =>
    cases condition with
    | bool b => cases b <;> simp [pruneTrue, ConstraintsHold, Expr.eval, ih]
    | boolAnd left right => simp [pruneTrue, ConstraintsHold, ih]
    | boolOr left right => simp [pruneTrue, ConstraintsHold, ih]
    | boolXor left right => simp [pruneTrue, ConstraintsHold, ih]
    | copyValue value => simp [pruneTrue, ConstraintsHold, ih]
    | ref name => simp [pruneTrue, ConstraintsHold, ih]
    | ult a b => simp [pruneTrue, ConstraintsHold, ih]
    | eq a b => simp [pruneTrue, ConstraintsHold, ih]
    | select condition a b => simp [pruneTrue, ConstraintsHold, ih]
    | cast target value => simp [pruneTrue, ConstraintsHold, ih]
    | letE name value body => simp [pruneTrue, ConstraintsHold, ih]
    | assertE condition body => simp [pruneTrue, ConstraintsHold, ih]
    | disclose span value => simp [pruneTrue, ConstraintsHold, ih]
    | inv value => simp [pruneTrue, ConstraintsHold, ih]
    | fromBytes32 value => simp [pruneTrue, ConstraintsHold, Expr.eval, ih]
    | fromBytes value => simp [pruneTrue, ConstraintsHold, Expr.eval, ih]

theorem unsigned_addition_no_wrap (a b m n : Nat) (ha : a ≤ m) (hb : b ≤ n)
    (hbound : m + n ≤ ScalarPolicy.maxUint) : (a + b) % Field.modulus = a + b :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.le_trans (ScalarPolicy.addition_range a b m n ha hb) hbound)
    ScalarPolicy.maxUint_lt_native)

theorem unsigned_multiplication_no_wrap (a b m n : Nat) (ha : a ≤ m) (hb : b ≤ n)
    (hbound : m * n ≤ ScalarPolicy.maxUint) : (a * b) % Field.modulus = a * b :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.le_trans (ScalarPolicy.multiplication_range a b m n ha hb) hbound)
    ScalarPolicy.maxUint_lt_native)

/-- An underflowed field subtraction lies above every supported unsigned bound. -/
theorem unsigned_underflow_outside_range (a b : Nat) (_hab : a < b)
    (hb : b ≤ ScalarPolicy.maxUint) : ScalarPolicy.maxUint < Field.modulus + a - b := by
  have hseparation : 2 * ScalarPolicy.maxUint < Field.modulus := by decide
  omega

theorem unsigned_underflow_modulo_rejected (a b : Nat) (hab : a < b)
    (hb : b ≤ ScalarPolicy.maxUint) :
    ScalarPolicy.maxUint < (Field.modulus + a - b) % Field.modulus := by
  have hfield := ScalarPolicy.maxUint_lt_native
  have hbelow : Field.modulus + a - b < Field.modulus := by omega
  rw [Nat.mod_eq_of_lt hbelow]
  exact unsigned_underflow_outside_range a b hab hb

end Noctium
