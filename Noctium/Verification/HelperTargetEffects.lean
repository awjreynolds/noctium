import Noctium.Verification.HelperTarget
import Noctium.Verification.SourceEffects

/-!
Run the ordered effects of a lowered entrypoint on terms. Each effect may have an
activity guard. An inactive read binds zero and leaves the ledger alone.
-/

namespace Noctium.Verification.HelperTarget

open Helpers HelperSource HelperSymbolic HelperSimulation

open_semantics canonical runGuardedActiveEffect runGuardedEffectStep
  runGuardedEffectStep_unguarded

/-- The effects this fragment runs. -/
def supported : Effect → Bool
  | .readCell _ _ ty | .writeCell _ ty _ => scalarTy ty
  | .readMap _ _ keyTy valueTy _ | .readMember _ _ keyTy valueTy _
  | .writeMap _ keyTy valueTy _ _ => scalarTy keyTy && scalarTy valueTy
  | .require _ => true
  | _ => false

def activeEffect (inputs : List (String × Ty)) (env : Env) : Effect → SymRun Env
  | .readCell name destination ty => do
    let value ← symbolic.readCell name ty
    pure ((destination, ty, value) :: env)
  | .readMap name destination keyTy valueTy key => do
    let key ← expression inputs env key
    let value ← symbolic.readMap name keyTy valueTy key
    pure ((destination, valueTy, value) :: env)
  | .readMember name destination keyTy valueTy key => do
    let key ← expression inputs env key
    let value ← symbolic.readMember name keyTy valueTy key
    pure ((destination, .bool, value) :: env)
  | .require condition => do
    require symbolic (← expression inputs env condition) "state transition guard failed"
    pure env
  | .writeCell name ty value => do
    symbolic.writeCell name ty (← expression inputs env value)
    pure env
  | .writeMap name keyTy valueTy key value => do
    let key ← expression inputs env key
    let value ← expression inputs env value
    symbolic.writeMap name keyTy valueTy key value
    pure env
  | _ => unsupported symbolic "effect is outside the scalar fragment"

def idleEffect (env : Env) : Effect → SymRun Env
  | .readCell _ destination ty | .readMap _ destination _ ty _ =>
    pure ((destination, ty, .const 0) :: env)
  | .readMember _ destination .. => pure ((destination, .bool, .const 0) :: env)
  | .require _ | .writeCell .. | .writeMap .. => pure env
  | _ => unsupported symbolic "effect is outside the scalar fragment"

def guardedEffect (inputs : List (String × Ty)) (env : Env) (effect : Effect) :
    Option (Expr .bool) → SymRun Env
  | none => activeEffect inputs env effect
  | some guard => do
    let guard ← expression inputs env guard
    if ← symbolic.choose guard then activeEffect inputs env effect else idleEffect env effect

/-- One effect of the production evaluator, as a run that carries the environment. -/
def ofStep (step : LedgerState → Except String (EvalEnv × LedgerState)) : Run EvalEnv :=
  fun state =>
  match step state with
  | .ok result => .ok result
  | .error message => .error (.failed message)

section

variable {model : Model} {path : Path} {ctx : EvalContext} {inputs : List (String × Ty)}

theorem pack_num {ty : Ty} (scalar : scalarTy ty = true) (value : ty.Denote) :
    Value.pack ty value = encode ty (num ty value) := by
  cases ty <;> first | rfl | (cases scalar; done) | skip
  cases value <;> rfl

theorem hasType_as {ty : Ty} (scalar : scalarTy ty = true) (value : Value) :
    hasType ty value = (value.as ty).isSome := by
  cases ty <;> first | (cases scalar; done) | skip
  all_goals cases value <;> try rfl
  next maximum found n =>
    simp only [hasType, Value.as]
    split <;> simp_all

/-- `decode` accepts what the evaluator reads back and finds canonical. -/
theorem decode_as (field : ctx.modulus = Field.modulus) {ty : Ty} (scalar : scalarTy ty = true)
    (value : Value) :
    decode ty value =
      (value.as ty).bind fun value =>
        if canonical ctx ty value then some (num ty value) else none := by
  have separate := ScalarPolicy.maxUint_lt_native
  cases ty <;> first | (cases scalar; done) | skip
  all_goals cases value <;> try rfl
  · next n => simp [decode, Value.as, canonical, field, num]
  · next maximum found n =>
    simp only [scalarTy, decide_eq_true_eq] at scalar
    by_cases same : maximum = found
    · by_cases small : n ≤ maximum
      · have fits : n < Field.modulus := by omega
        subst same
        simp [decode, Value.as, canonical, field, small, scalar, fits, num]
      · subst same
        simp [decode, Value.as, canonical, field, small, num]
    · simp [decode, Value.as, same]

/-- What a stored scalar reads back as, for the evaluator's checks and for `decode`. -/
theorem read_back (field : ctx.modulus = Field.modulus) {ty : Ty} (scalar : scalarTy ty = true)
    (raw : Value) :
    (raw.as ty = none ∧ decode ty raw = none) ∨
      (∃ value, raw.as ty = some value ∧ canonical ctx ty value = false ∧ decode ty raw = none) ∨
      ∃ value, raw.as ty = some value ∧ canonical ctx ty value = true ∧
        decode ty raw = some (num ty value) := by
  rw [decode_as field scalar raw]
  cases raw.as ty with
  | none => exact .inl ⟨rfl, rfl⟩
  | some value =>
    cases valid : canonical ctx ty value with
    | false => exact .inr (.inl ⟨value, rfl, valid, by simp [valid]⟩)
    | true => exact .inr (.inr ⟨value, rfl, valid, by simp [valid]⟩)

theorem orFail_bind {α β : Type} (value : Option α) (message : String) (next : α → Run β)
    (state : LedgerState) :
    (orFail value message >>= next) state = match value with
      | some value => next value state
      | none => .error (.failed message) := by
  cases value <;> rfl

theorem ok_bind {ε α β : Type} (value : α) (next : α → Except ε β) :
    (Except.ok value >>= next) = next value := rfl

theorem activeReadCell_sim (field : ctx.modulus = Field.modulus)
    (holds : Holds model path) (env : Env)
    (name destination : String) (ty : Ty) (scalar : scalarTy ty = true) :
    Sim model path (environment model)
      (ofStep fun state =>
        runGuardedActiveEffect ctx (environment model env) state (.readCell name destination ty))
      (activeEffect inputs env (.readCell name destination ty)) := by
  refine Sim.same (concrete' := (actual model).readCell name ty >>= fun value =>
    pure ((destination, encode ty value) :: environment model env)) (fun state => ?_)
    (Sim.bind (readCell_sim holds name ty) fun value => Sim.pure rfl)
  change Agrees _ ((orFail (cellValue state name ty) "missing or malformed cell" >>= fun value =>
    pure ((destination, encode ty value) :: environment model env) : Run EvalEnv) state)
  rw [orFail_bind, cellValue]
  simp only [ofStep, runGuardedActiveEffect]
  cases state.cells.lookup name with
  | none => exact .failed
  | some raw =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rcases read_back field scalar raw with ⟨missing, decoded⟩ | ⟨value, found, valid, decoded⟩ |
        ⟨value, found, valid, decoded⟩ <;> rw [decoded]
    · simp only [missing]
      exact .failed
    · simp only [found, valid]
      exact .failed
    · simp only [found, valid, pack_num scalar]
      exact .inl rfl

theorem activeReadMap_sim (field : ctx.modulus = Field.modulus)
    (hash : ctx.poseidon2 = model.hash) (holds : Holds model path)
    (declared : Declared inputs model.values) (env : Env)
    (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (keyScalar : scalarTy keyTy = true) (scalar : scalarTy valueTy = true) :
    Sim model path (environment model)
      (ofStep fun state => runGuardedActiveEffect ctx (environment model env) state
        (.readMap name destination keyTy valueTy key))
      (activeEffect inputs env (.readMap name destination keyTy valueTy key)) := by
  refine Sim.same (concrete' := evaluated ctx (environment model env) key >>= fun key =>
    (actual model).readMap name keyTy valueTy key >>= fun value =>
      pure ((destination, encode valueTy value) :: environment model env)) (fun state => ?_)
    (Sim.bind (expression_sim field hash holds declared env key) fun key =>
      Sim.bind (readMap_sim holds name keyTy valueTy key) fun value => Sim.pure rfl)
  simp only [ofStep, runGuardedActiveEffect, evaluated]
  cases key.eval ctx (environment model env) with
  | error => exact .failed
  | ok key =>
    change Agrees _ ((orFail (mapValue state name keyTy valueTy (num keyTy key))
      "missing key or malformed value" >>= fun value =>
        pure ((destination, encode valueTy value) :: environment model env) : Run EvalEnv) state)
    rw [orFail_bind, mapValue, ← pack_num keyScalar]
    simp only [ok_bind]
    cases state.maps.lookup name with
    | none => exact .failed
    | some entries =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases entries.lookup (Value.pack keyTy key) with
      | none => exact .failed
      | some raw =>
        simp only [Option.bind_some]
        rcases read_back field scalar raw with ⟨missing, decoded⟩ |
            ⟨value, found, valid, decoded⟩ | ⟨value, found, valid, decoded⟩ <;> rw [decoded]
        · simp only [missing]
          exact .failed
        · simp only [found, valid]
          exact .failed
        · simp only [found, valid, pack_num scalar]
          exact .inl rfl

/-- A loop that only checks its items succeeds exactly when every item passes. -/
theorem forIn_check {α : Type} {step : α → PUnit → Except String (ForInStep PUnit)}
    {items : List α} {result : Except String PUnit}
    (ran : forIn items PUnit.unit step = result) (good : α → Bool)
    (each : ∀ item ∈ items, (good item = true ∧ step item ⟨⟩ = .ok (.yield ⟨⟩)) ∨
      (good item = false ∧ ∃ message, step item ⟨⟩ = .error message)) :
    (items.all good = true ∧ result = .ok ⟨⟩) ∨
      (items.all good = false ∧ ∃ message, result = .error message) := by
  subst ran
  induction items with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons item rest ih =>
    rw [List.forIn_cons]
    rcases each item (by simp) with ⟨known, passed⟩ | ⟨known, message, stopped⟩
    · simp only [passed, List.all_cons, known, Bool.true_and]
      exact ih fun item inside => each item (by simp [inside])
    · rw [stopped]
      exact .inr ⟨by simp [known], message, rfl⟩

theorem activeRequire_sim (field : ctx.modulus = Field.modulus)
    (hash : ctx.poseidon2 = model.hash) (holds : Holds model path)
    (declared : Declared inputs model.values) (env : Env) (condition : Expr .bool) :
    Sim model path (environment model)
      (ofStep fun state => runGuardedActiveEffect ctx (environment model env) state
        (.require condition))
      (activeEffect inputs env (.require condition)) := by
  refine Sim.same (concrete' := evaluated ctx (environment model env) condition >>= fun answer =>
    require (actual model) answer "state transition guard failed" >>= fun _ =>
      pure (environment model env)) (fun state => ?_)
    (Sim.bind (expression_sim field hash holds declared env condition) fun answer =>
      Sim.bind (require_sim holds answer _) fun _ => Sim.pure rfl)
  simp only [ofStep, runGuardedActiveEffect, evaluated]
  cases condition.eval ctx (environment model env) with
  | error => exact .failed
  | ok answer => cases answer <;> exact .inl rfl

theorem activeWriteCell_sim (field : ctx.modulus = Field.modulus)
    (hash : ctx.poseidon2 = model.hash)
    (holds : Holds model path)
    (declared : Declared inputs model.values) (env : Env) (name : String) (ty : Ty)
    (value : Expr ty) (scalar : scalarTy ty = true) :
    Sim model path (environment model)
      (ofStep fun state => runGuardedActiveEffect ctx (environment model env) state
        (.writeCell name ty value))
      (activeEffect inputs env (.writeCell name ty value)) := by
  refine Sim.same (concrete' := evaluated ctx (environment model env) value >>= fun value =>
    (actual model).writeCell name ty value >>= fun _ => pure (environment model env))
    (fun state => ?_) (Sim.bind (expression_sim field hash holds declared env value) fun value =>
      Sim.bind (writeCell_sim holds name ty value) fun _ => Sim.pure rfl)
  change Agrees _ ((ofResult (num ty) (value.eval ctx (environment model env)) >>= fun number =>
    ((do
      if cellWritable (← get) name ty then modify (setCell · name ty number)
      else throw (.failed "missing or mistyped cell")) >>= fun _ =>
        pure (environment model env) : Run EvalEnv) : Run EvalEnv) state)
  simp only [ofStep, runGuardedActiveEffect, ok_bind]
  have writable (raw : Value) := hasType_as scalar raw
  cases value.eval ctx (environment model env) with
  | error =>
    cases state.cells.lookup name with
    | none => exact .failed
    | some raw => cases missing : (raw.as ty).isNone <;> simp only [missing] <;> exact .failed
  | ok number =>
    change Agrees _ ((if (state.cells.lookup name).any (hasType ty) = true then _ else _ :
      Run Unit) state |>.bind _)
    cases found : state.cells.lookup name with
    | none => exact .failed
    | some raw =>
      simp only [Option.any_some, writable raw, ok_bind]
      cases raw.as ty with
      | none => exact .failed
      | some =>
        simp only [Option.isNone_some, Option.isSome_some, ite_true, pack_num scalar]
        exact .inl rfl

theorem activeReadMember_sim (field : ctx.modulus = Field.modulus)
    (hash : ctx.poseidon2 = model.hash) (holds : Holds model path)
    (declared : Declared inputs model.values) (env : Env)
    (name destination : String) (keyTy valueTy : Ty) (key : Expr keyTy)
    (keyScalar : scalarTy keyTy = true) (scalar : scalarTy valueTy = true) :
    Sim model path (environment model)
      (ofStep fun state => runGuardedActiveEffect ctx (environment model env) state
        (.readMember name destination keyTy valueTy key))
      (activeEffect inputs env (.readMember name destination keyTy valueTy key)) := by
  refine Sim.same (concrete' := evaluated ctx (environment model env) key >>= fun key =>
    (actual model).readMember name keyTy valueTy key >>= fun value =>
      pure ((destination, encode .bool value) :: environment model env)) (fun state => ?_)
    (Sim.bind (expression_sim field hash holds declared env key) fun key =>
      Sim.bind (readMember_sim holds name keyTy valueTy key) fun value => Sim.pure rfl)
  simp only [ofStep, runGuardedActiveEffect, evaluated]
  cases key.eval ctx (environment model env) with
  | error => exact .failed
  | ok key =>
    change Agrees _ ((orFail (mapMember state name keyTy valueTy (num keyTy key))
      "missing or malformed map" >>= fun value =>
        pure ((destination, encode .bool value) :: environment model env) : Run EvalEnv) state)
    rw [orFail_bind, mapMember, ← pack_num keyScalar]
    simp only [ok_bind]
    cases state.maps.lookup name with
    | none => exact .failed
    | some entries =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      generalize ran : forIn (m := Except String) entries PUnit.unit _ = result
      rcases forIn_check ran (fun entry =>
          (decode keyTy entry.1).isSome && (decode valueTy entry.2).isSome) (fun entry _ => by
        rcases read_back field keyScalar entry.1 with ⟨missing, decoded⟩ |
            ⟨value, found, valid, decoded⟩ | ⟨value, found, valid, decoded⟩
        · exact .inr ⟨by simp [decoded], _, by rw [missing]; rfl⟩
        · rcases read_back field scalar entry.2 with ⟨missing, decoded'⟩ |
              ⟨value', found', valid', decoded'⟩ | ⟨value', found', valid', decoded'⟩
          · exact .inr ⟨by simp [decoded], _, by simp only [found, missing]; rfl⟩
          · exact .inr ⟨by simp [decoded], _, by simp only [found, found', valid]; rfl⟩
          · exact .inr ⟨by simp [decoded], _, by simp only [found, found', valid]; rfl⟩
        · rcases read_back field scalar entry.2 with ⟨missing, decoded'⟩ |
              ⟨value', found', valid', decoded'⟩ | ⟨value', found', valid', decoded'⟩
          · exact .inr ⟨by simp [decoded'], _, by simp only [found, missing]; rfl⟩
          · exact .inr ⟨by simp [decoded'], _, by simp only [found, found', valid, valid']; rfl⟩
          · exact .inl ⟨by simp [decoded, decoded'],
              by simp only [found, found', valid, valid']; rfl⟩) with
        ⟨valid, rfl⟩ | ⟨valid, message, rfl⟩
      · simp only [valid, ite_true, ok_bind]
        cases entries.lookup (Value.pack keyTy key) <;> exact .inl rfl
      · simp only [valid]
        exact .failed

theorem activeWriteMap_sim (field : ctx.modulus = Field.modulus)
    (hash : ctx.poseidon2 = model.hash)
    (holds : Holds model path)
    (declared : Declared inputs model.values) (env : Env) (name : String) (keyTy valueTy : Ty)
    (key : Expr keyTy) (value : Expr valueTy) (keyScalar : scalarTy keyTy = true)
    (scalar : scalarTy valueTy = true) :
    Sim model path (environment model)
      (ofStep fun state => runGuardedActiveEffect ctx (environment model env) state
        (.writeMap name keyTy valueTy key value))
      (activeEffect inputs env (.writeMap name keyTy valueTy key value)) := by
  refine Sim.same (concrete' := evaluated ctx (environment model env) key >>= fun key =>
    evaluated ctx (environment model env) value >>= fun value =>
      (actual model).writeMap name keyTy valueTy key value >>= fun _ =>
        pure (environment model env))
    (fun state => ?_) (Sim.bind (expression_sim field hash holds declared env key) fun key =>
      Sim.bind (expression_sim field hash holds declared env value) fun value =>
        Sim.bind (writeMap_sim holds name keyTy valueTy key value) fun _ => Sim.pure rfl)
  simp only [ofStep, runGuardedActiveEffect, ok_bind, evaluated]
  cases key.eval ctx (environment model env) with
  | error => exact .failed
  | ok key =>
    cases value.eval ctx (environment model env) with
    | error => exact .failed
    | ok value =>
      change Agrees _ ((if (state.maps.lookup name).any (fun entries =>
        entries.all fun entry => hasType keyTy entry.1 && hasType valueTy entry.2) = true
        then _ else _ : Run Unit) state |>.bind _)
      simp only [ok_bind]
      cases found : state.maps.lookup name with
      | none => exact .failed
      | some entries =>
        simp only [Option.any_some]
        generalize ran : forIn (m := Except String) entries PUnit.unit _ = result
        rcases forIn_check ran (fun entry =>
            hasType keyTy entry.1 && hasType valueTy entry.2) (fun entry _ => by
          rw [hasType_as keyScalar, hasType_as scalar]
          cases (entry.1.as keyTy) with
          | none => exact .inr ⟨rfl, _, rfl⟩
          | some =>
            cases (entry.2.as valueTy) with
            | none => exact .inr ⟨rfl, _, rfl⟩
            | some => exact .inl ⟨rfl, rfl⟩) with
          ⟨valid, rfl⟩ | ⟨valid, message, rfl⟩
        · simp only [valid, ite_true, ok_bind, pack_num scalar, pack_num keyScalar]
          left
          change _ = Except.ok (environment model env,
            setMap state name keyTy valueTy (num keyTy key) (num valueTy value))
          simp only [setMap, found, Option.getD_some]
          rfl
        · simp only [valid]
          exact .failed

theorem activeEffect_sim (field : ctx.modulus = Field.modulus) (hash : ctx.poseidon2 = model.hash)
    (holds : Holds model path) (declared : Declared inputs model.values) (env : Env)
    (effect : Effect) (known : supported effect = true) :
    Sim model path (environment model)
      (ofStep fun state => runGuardedActiveEffect ctx (environment model env) state effect)
      (activeEffect inputs env effect) := by
  cases effect <;> first | (cases known; done) | skip
  case readCell name destination ty =>
    exact activeReadCell_sim field holds env name destination ty known
  case readMap name destination keyTy valueTy key =>
    obtain ⟨keyScalar, scalar⟩ := Bool.and_eq_true_iff.mp known
    exact activeReadMap_sim field hash holds declared env name destination keyTy valueTy key
      keyScalar scalar
  case readMember name destination keyTy valueTy key =>
    obtain ⟨keyScalar, scalar⟩ := Bool.and_eq_true_iff.mp known
    exact activeReadMember_sim field hash holds declared env name destination keyTy valueTy key
      keyScalar scalar
  case require condition => exact activeRequire_sim field hash holds declared env condition
  case writeCell name ty value =>
    exact activeWriteCell_sim field hash holds declared env name ty value known
  case writeMap name keyTy valueTy key value =>
    obtain ⟨keyScalar, scalar⟩ := Bool.and_eq_true_iff.mp known
    exact activeWriteMap_sim field hash holds declared env name keyTy valueTy key
      value keyScalar scalar

theorem default_encode {ty : Ty} (scalar : scalarTy ty = true) :
    defaultValue ty = .ok (encode ty 0) := by
  cases ty <;> first | rfl | cases scalar

/-- The bindings an inactive effect leaves. -/
def idle (env : EvalEnv) : Effect → EvalEnv
  | .readCell _ destination ty | .readMap _ destination _ ty _ =>
    (destination, encode ty 0) :: env
  | .readMember _ destination .. => (destination, .bool false) :: env
  | _ => env

theorem guarded_step (env : EvalEnv) (state : LedgerState) (effect : Effect) (guard : Expr .bool)
    (known : supported effect = true) :
    runGuardedEffectStep ctx env state effect (some guard) = (guard.eval ctx env).bind fun active =>
      if active then runGuardedActiveEffect ctx env state effect
      else .ok (idle env effect, state) := by
  cases effect <;> first | (cases known; done) | skip
  case readCell name destination ty =>
    dsimp only [runGuardedEffectStep, Option.isSome_some, idle]
    rw [default_encode known]
    cases guard.eval ctx env with
    | error => rfl
    | ok active =>
      cases active
      · rfl
      · simp only [ok_bind, Except.bind, ite_true]
        cases runGuardedActiveEffect ctx env state (.readCell name destination ty) <;> rfl
  case readMap name destination keyTy valueTy key =>
    dsimp only [runGuardedEffectStep, Option.isSome_some, idle]
    rw [default_encode (Bool.and_eq_true_iff.mp known).2]
    cases guard.eval ctx env with
    | error => rfl
    | ok active =>
      cases active
      · rfl
      · simp only [ok_bind, Except.bind, ite_true]
        cases runGuardedActiveEffect ctx env state (.readMap name destination keyTy valueTy key) <;>
          rfl
  all_goals
    dsimp only [runGuardedEffectStep, Option.isSome_some, idle]
    cases guard.eval ctx env with
    | error => rfl
    | ok active =>
      cases active
      · rfl
      · simp only [ok_bind, Except.bind, ite_true]
        generalize runGuardedActiveEffect ctx env state _ = result
        cases result <;> rfl

theorem guardedEffect_sim (field : ctx.modulus = Field.modulus)
    (hash : ctx.poseidon2 = model.hash)
    (holds : Holds model path)
    (declared : Declared inputs model.values) (env : Env) (effect : Effect)
    (guard : Option (Expr .bool)) (known : supported effect = true) :
    Sim model path (environment model)
      (ofStep fun state => runGuardedEffectStep ctx (environment model env) state effect guard)
      (guardedEffect inputs env effect guard) := by
  have active := activeEffect_sim field hash holds declared env effect known
  cases guard with
  | none =>
    simp only [runGuardedEffectStep_unguarded, guardedEffect]
    exact active
  | some guard =>
    have resting : Sim model path (environment model)
        (pure (idle (environment model env) effect)) (idleEffect env effect) := by
      cases effect <;> first | (cases known; done) | exact Sim.pure rfl
    refine Sim.same (concrete' := evaluated ctx (environment model env) guard >>= fun answer =>
      (actual model).choose answer >>= fun answer =>
        if answer then
          ofStep fun state => runGuardedActiveEffect ctx (environment model env) state effect
        else pure (idle (environment model env) effect)) (fun state => ?_)
      (Sim.bind (expression_sim field hash holds declared env guard) fun answer =>
        Sim.choose holds active resting)
    simp only [ofStep, evaluated, guarded_step _ _ _ _ known]
    cases guard.eval ctx (environment model env) with
    | error => exact .failed
    | ok answer => cases answer <;> exact .inl rfl

/-- Run the effects in order, each with its guard. -/
def effects (inputs : List (String × Ty)) (guards : List (Option (Expr .bool))) :
    List (Effect × Nat) → Env → SymRun Env
  | [], env => pure env
  | (effect, index) :: rest, env => do
    effects inputs guards rest (← guardedEffect inputs env effect (guards[index]?.getD none))

/-- The production steps in the same order. -/
def productionSteps (ctx : EvalContext) (guards : List (Option (Expr .bool))) :
    List (Effect × Nat) → EvalEnv → Run EvalEnv
  | [], env => pure env
  | (effect, index) :: rest, env => do
    let next ← ofStep fun state =>
      runGuardedEffectStep ctx env state effect (guards[index]?.getD none)
    productionSteps ctx guards rest next

theorem effects_sim (field : ctx.modulus = Field.modulus)
    (hash : ctx.poseidon2 = model.hash)
    (holds : Holds model path)
    (declared : Declared inputs model.values) (guards : List (Option (Expr .bool)))
    (items : List (Effect × Nat)) (known : ∀ item ∈ items, supported item.1 = true) (env : Env) :
    Sim model path (environment model) (productionSteps ctx guards items (environment model env))
      (effects inputs guards items env) := by
  induction items generalizing env with
  | nil => exact Sim.pure rfl
  | cons item rest ih =>
    obtain ⟨effect, index⟩ := item
    exact Sim.bind (guardedEffect_sim field hash holds declared env effect _
      (known (effect, index) (by simp))) fun env =>
        ih (fun item inside => known item (by simp [inside])) env

/-- Without a guard, one step is the ordinary effect. -/
theorem unguarded_step
    (env : EvalEnv) (state : LedgerState) (effect : Effect) (known : supported effect = true) :
    runGuardedEffectStep ctx env state effect none = runEffectWithEnv ctx effect env state := by
  rw [runGuardedEffectStep_unguarded]
  cases effect <;> first | (cases known; done) | skip
  all_goals
    simp only [runGuardedActiveEffect, runEffectWithEnv]

theorem productionSteps_unguarded
    (guards : List (Option (Expr .bool)))
    (absent : ∀ index : Nat, guards[index]?.getD none = none) (list : List Effect) (start : Nat)
    (known : ∀ effect ∈ list, supported effect = true) (env : EvalEnv) (state : LedgerState) :
    productionSteps ctx guards (list.zipIdx start) env state =
      match runEffectsWithEnv ctx list env state with
      | .ok result => .ok result
      | .error message => .error (.failed message) := by
  induction list generalizing start env state with
  | nil => rfl
  | cons effect rest ih =>
    rw [SourceEffects.runEffectsWithEnv_cons_step ctx]
    change ((ofStep fun state => runGuardedEffectStep ctx env state effect _) state).bind
      (fun result => productionSteps ctx guards (rest.zipIdx (start + 1)) result.1 result.2) = _
    simp only [absent, ofStep, unguarded_step env _ effect (known _ (by simp))]
    cases runEffectWithEnv ctx effect env state with
    | error => rfl
    | ok result => exact ih (start + 1) (fun item inside => known item (by simp [inside])) _ _

theorem forIn_steps (guards : List (Option (Expr .bool))) (items : List (Effect × Nat))
    (env : EvalEnv) (state : LedgerState) :
    (match (forIn items (env, state) fun item frame => (do
        let next ← runGuardedEffectStep ctx frame.1 frame.2 item.1 (guards[item.2]?.getD none)
        pure (.yield (next.1, next.2)) : Except String (ForInStep (EvalEnv × LedgerState)))) with
      | .ok result => .ok result
      | .error message => .error (.failed message)) =
      productionSteps ctx guards items env state := by
  induction items generalizing env state with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨effect, index⟩ := item
    rw [List.forIn_cons]
    change _ = ((ofStep fun state => runGuardedEffectStep ctx env state effect _) state).bind
      fun result => productionSteps ctx guards rest result.1 result.2
    simp only [ofStep]
    cases runGuardedEffectStep ctx env state effect (guards[index]?.getD none) with
    | error => rfl
    | ok next => exact ih next.1 next.2

/-- The production effect loop runs exactly these steps. -/
theorem effects_run
    (list : List Effect) (guards : List (Option (Expr .bool)))
    (aligned : (guards.isEmpty || guards.length == list.length) = true)
    (known : ∀ effect ∈ list, supported effect = true) (env : EvalEnv) :
    (ofStep fun state => runEffectsWithGuardsAndEnv ctx list guards env state) =
      productionSteps ctx guards list.zipIdx env := by
  funext state
  simp only [ofStep, runEffectsWithGuardsAndEnv, aligned, ite_true]
  cases plain : guards.all Option.isNone with
  | true =>
    have absent (index : Nat) : guards[index]?.getD none = none := by
      cases at' : guards[index]? with
      | none => rfl
      | some guard =>
        have := List.all_eq_true.mp plain guard (List.mem_of_getElem? at')
        simpa using this
    simp only [ite_true]
    exact (productionSteps_unguarded guards absent list 0 known env state).symm
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [← forIn_steps guards list.zipIdx env state]
    generalize forIn (m := Except String) list.zipIdx (env, state) _ = result
    cases result <;> rfl

end

end Noctium.Verification.HelperTarget
