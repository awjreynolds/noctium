import Noctium.Verification.EntryGuards
import Noctium.Verification.EntryKnown
import Noctium.Verification.GenericStateKeys

namespace Noctium.Verification.Entry
open Outcomes (bind_ok)

variable {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}

private theorem succeeded {error : Type} {result : Except error Unit} (good : result.isOk = true) :
    result = .ok () := by
  cases result with
  | error => cases good
  | ok => rfl

private theorem walks {α : Type} {items : List α}
    {step : α → PUnit.{1} → Except String (ForInStep PUnit.{1})}
    (each : ∀ item ∈ items, step item ⟨⟩ = .ok (.yield ⟨⟩)) :
    forIn items PUnit.unit step = .ok ⟨⟩ := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨first, each⟩ := List.forall_mem_cons.mp each
    rw [List.forIn_cons, first]
    exact ih each

private theorem holds {constraints : List (Expr .bool)}
    (held : ConstraintsHold ctx env constraints) : runConstraints ctx env constraints = .ok () := by
  induction constraints with
  | nil => rfl
  | cons condition rest ih =>
    rw [runConstraints, held.1]
    exact ih held.2

private theorem supplies {inputs : List Input} (given : Given ctx env inputs) :
    ∀ input ∈ inputs, ∃ value, env.lookup input.name = some (Value.pack input.ty value) ∧
      Fits ctx input.ty value := by
  induction inputs with
  | nil => nofun
  | cons input rest ih =>
    obtain ⟨⟨value, found, _⟩, given⟩ := given
    exact List.forall_mem_cons.mpr ⟨⟨value, ref_ok found⟩, ih given⟩

private theorem makes {step : Output → Except String (String × Value)} {outputs : List Output}
    {results : EvalEnv}
    (each : ∀ output value, output.value.eval ctx env = .ok value →
      step output = .ok (output.name, Value.pack output.ty value))
    (made : Yields ctx env outputs results) : outputs.mapM step = .ok results := by
  induction outputs generalizing results with
  | nil => cases made; rfl
  | cons output rest ih =>
    obtain ⟨value, later, evaluated, others, rfl⟩ := made
    rw [List.mapM_cons, each _ _ evaluated, ih others]
    rfl

def Answers (ctx : EvalContext) (env : EvalEnv) : List Output → EvalEnv → Prop
  | [], results => [] = results
  | output :: rest, results => ∃ value later, output.value.eval ctx env = .ok value ∧
      Fits ctx output.ty value ∧ Answers ctx env rest later ∧
      (output.name, Value.pack output.ty value) :: later = results

private theorem answers {step : Output → Except String (String × Value)} {outputs : List Output}
    {results : EvalEnv}
    (each : ∀ output value, output.value.eval ctx env = .ok value → Fits ctx output.ty value →
      step output = .ok (output.name, Value.pack output.ty value))
    (answered : Answers ctx env outputs results) : outputs.mapM step = .ok results := by
  induction outputs generalizing results with
  | nil => cases answered; rfl
  | cons output rest ih =>
    obtain ⟨value, later, evaluated, fits, others, rfl⟩ := answered
    rw [List.mapM_cons, each _ _ evaluated fits, ih others]
    rfl

theorem run_single {entry : Entrypoint} {name : String} {ty : Ty} {inputs : EvalEnv}
    {result : EvalEnv × LedgerState}
    (single : entry.circuit.inputs.map (fun input => (input.name, input.ty)) = [(name, ty)])
    (ran : entry.run ctx inputs state = .ok result) :
    ∃ value : ty.Denote, inputs = [(name, Value.pack ty value)] ∧ Fits ctx ty value := by
  obtain ⟨input, one, named⟩ := List.map_eq_singleton_iff.mp single
  cases named
  obtain ⟨unique, declared⟩ := run_named ran
  obtain ⟨_, _, _, given, _⟩ := run_ok (outputs := result.1) (after := result.2) ran
  rw [one] at declared given
  obtain ⟨⟨value, known, fits⟩, _⟩ := given
  have named : ∀ item ∈ inputs, item.1 = input.name := fun item inside => by
    have same := declared item inside
    simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at same
    exact same.symm
  have distinct := GenericStateKeys.nodup_of_eraseDups_length_eq _ (beq_iff_eq.mp unique)
  have found := (ref_ok known).1
  match inputs with
  | [] => cases found
  | [(name, held)] =>
    cases named _ List.mem_cons_self
    rw [List.lookup_cons_self] at found
    cases found
    exact ⟨value, rfl, fits⟩
  | (first, _) :: (second, _) :: _ =>
    cases named _ List.mem_cons_self
    cases named _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp at distinct

def fieldContext : EvalContext where
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "only the modulus is used"

theorem accept_run {entry : Entrypoint} {inputs published final returned : EvalEnv}
    {after : LedgerState}
    (field : ctx.modulus = Field.modulus)
    (disclosed : (Disclosure.entrypoint entry).isOk = true)
    (valid : (entry.circuit.validate (evaluationCapabilities fieldContext)).isOk = true)
    (unique : uniqueNames (inputs.map Prod.fst) = true)
    (declared : ∀ item ∈ inputs, entry.circuit.inputs.any (·.name == item.1) = true)
    (given : Given ctx inputs entry.circuit.inputs)
    (held : ConstraintsHold ctx inputs entry.circuit.constraints)
    (made : Yields ctx inputs entry.circuit.outputs published)
    (effects : runEffectsWithGuardsAndEnv ctx entry.effects entry.effectGuards
      (published ++ inputs) state.resetCallEffects = .ok (final, after))
    (answered : Answers ctx final entry.returns returned) :
    entry.run ctx inputs state = .ok (published ++ returned, after) := by
  have capable : evaluationCapabilities ctx = evaluationCapabilities fieldContext := by
    simp only [evaluationCapabilities, field, fieldContext]
  have circuit : entry.circuit.run ctx inputs = .ok published := by
    unfold Circuit.run
    dsimp only
    rw [capable, succeeded valid, unique, holds held, walks fun item inside => ?_,
      walks fun input inside => ?_, makes (fun output value evaluated => ?_) made]
    · rfl
    · rw [evaluated]
      rfl
    · obtain ⟨value, found, fits⟩ := supplies given input inside
      have good : (!Noctium.canonical ctx input.ty value) = false := by rw [fits]; rfl
      simp only [found, pack_typed fits, canonical_eq]
      change (if (!Noctium.canonical ctx input.ty value) = true then _ else _) = _
      rw [good]
      rfl
    · rw [declared item inside]
      rfl
  unfold Entrypoint.run
  rw [succeeded disclosed, circuit]
  change (do
    let frame ← runEffectsWithGuardsAndEnv ctx entry.effects entry.effectGuards
      (published ++ inputs) state.resetCallEffects
    let results ← entry.evalReturns ctx frame.1
    pure (published ++ results, frame.2)) = _
  rw [effects]
  change (do let results ← entry.evalReturns ctx final; pure (published ++ results, after)) = _
  unfold Entrypoint.evalReturns
  rw [answers (fun output value evaluated fits => ?_) answered]
  · rfl
  · have good : (!Noctium.canonical ctx output.ty value) = false := by rw [fits]; rfl
    simp only [evaluated, canonical_eq]
    change (if (!Noctium.canonical ctx output.ty value) = true then _ else _) = _
    rw [good]
    rfl

theorem accept_nil : runEffectsWithGuardsAndEnv ctx [] [] env state = .ok (env, state) := rfl

theorem accept_step {effect : Effect} {effects : List Effect} {guard : Option (Expr .bool)}
    {guards : List (Option (Expr .bool))} {middle : EvalEnv} {later : LedgerState}
    {result : EvalEnv × LedgerState}
    (first : runEffectsWithGuardsAndEnv ctx [effect] [guard] env state = .ok (middle, later))
    (rest : runEffectsWithGuardsAndEnv ctx effects guards middle later = .ok result)
    (long : guards.length = effects.length) :
    runEffectsWithGuardsAndEnv ctx (effect :: effects) (guard :: guards) env state =
      .ok result := by
  rw [run_step long, first]
  exact rest

theorem accept_unguarded {effects : List Effect} {result : EvalEnv × LedgerState}
    (ran : runEffectsWithGuardsAndEnv ctx effects (effects.map fun _ => none) env state =
      .ok result) : runEffectsWithGuardsAndEnv ctx effects [] env state = .ok result :=
  run_unguarded.trans ran

theorem accept_plain {effect : Effect} {result : EvalEnv × LedgerState}
    (ran : runEffectWithEnv ctx effect env state = .ok result) :
    runEffectsWithGuardsAndEnv ctx [effect] [none] env state = .ok result := by
  rw [← runEffectsWithEnv_singleton] at ran
  exact ran

theorem accept_readCell {name destination : String} {ty : Ty} {value : ty.Denote}
    (stored : state.cells.lookup name = some (Value.pack ty value)) (fits : Fits ctx ty value) :
    runEffectWithEnv ctx (.readCell name destination ty) env state =
      .ok ((destination, Value.pack ty value) :: env, state) := by
  have good : (!Noctium.canonical ctx ty value) = false := by rw [fits]; rfl
  simp only [runEffectWithEnv, stored, pack_typed fits, canonical_eq]
  change (if (!Noctium.canonical ctx ty value) = true then _ else _) = _
  rw [good]
  rfl

theorem accept_require {condition : Expr .bool} {value : Bool}
    (evaluated : condition.eval ctx env = .ok value) (good : value = true) :
    runEffectWithEnv ctx (.require condition) env state = .ok (env, state) := by
  subst good
  simp only [runEffectWithEnv, evaluated]
  rfl

theorem accept_writeCell {name : String} {ty : Ty} {written : Expr ty} {old value : ty.Denote}
    (stored : state.cells.lookup name = some (Value.pack ty old)) (fits : Fits ctx ty old)
    (evaluated : written.eval ctx env = .ok value) :
    runEffectWithEnv ctx (.writeCell name ty written) env state =
      .ok (env, setCell state name (Value.pack ty value)) := by
  simp only [runEffectWithEnv, stored, pack_typed fits, evaluated]
  rfl

theorem accept_readCell_when {condition : Expr .bool} {chosen : Bool} {name destination : String}
    {ty : Ty} {value : ty.Denote} (evaluated : condition.eval ctx env = .ok chosen)
    (stored : state.cells.lookup name = some (Value.pack ty value)) (fits : Fits ctx ty value)
    (small : defaultValue ty = .ok (Value.pack ty (defaultDenote ty))) :
    runEffectsWithGuardsAndEnv ctx [.readCell name destination ty] [some condition] env state =
      .ok ((destination, Value.pack ty (if chosen then value else defaultDenote ty)) :: env,
        state) := by
  cases chosen with
  | true =>
    rw [runEffectsWithGuardsAndEnv_singleton_active_readCell _ _ _ _ _ _ _ evaluated]
    exact accept_readCell stored fits
  | false =>
    exact runEffectsWithGuardsAndEnv_singleton_inactive_readCell _ _ _ _ _ _ _ evaluated small

section Maps

variable {name destination : String} {keyTy ty : Ty} {key : Expr keyTy} {place : keyTy.Denote}
  {entries : List (Value × Value)} {value : ty.Denote}

theorem accept_readMap (known : key.eval ctx env = .ok place)
    (stored : state.maps.lookup name = some entries)
    (found : entries.lookup (Value.pack keyTy place) = some (Value.pack ty value))
    (fits : Fits ctx ty value) :
    runEffectWithEnv ctx (.readMap name destination keyTy ty key) env state =
      .ok ((destination, Value.pack ty value) :: env, state) := by
  have good : (!Noctium.canonical ctx ty value) = false := by rw [fits]; rfl
  simp only [runEffectWithEnv, known, Bind.bind, Except.bind, stored, found, pack_typed fits,
    canonical_eq]
  change (if (!Noctium.canonical ctx ty value) = true then _ else _) = _
  rw [good]
  rfl

theorem accept_absent (known : key.eval ctx env = .ok place)
    (stored : state.maps.lookup name = some entries)
    (missing : entries.lookup (Value.pack keyTy place) = none) :
    runEffectWithEnv ctx (.requireAbsent name keyTy key) env state = .ok (env, state) := by
  simp only [runEffectWithEnv, known, Bind.bind, Except.bind, stored, missing]
  rfl

def TypedRows (ctx : EvalContext) (keyTy ty : Ty) (entries : List (Value × Value)) : Prop :=
  ∀ row ∈ entries, ∃ k v, row = (Value.pack keyTy k, Value.pack ty v) ∧
    Fits ctx keyTy k ∧ Fits ctx ty v

theorem accept_writeMap {written : Expr ty} (known : key.eval ctx env = .ok place)
    (evaluated : written.eval ctx env = .ok value) (stored : state.maps.lookup name = some entries)
    (typed : TypedRows ctx keyTy ty entries) :
    runEffectWithEnv ctx (.writeMap name keyTy ty key written) env state =
      .ok (env, setMap state name (updateAssoc (Value.pack keyTy place) (Value.pack ty value)
        entries)) := by
  simp only [runEffectWithEnv, known, evaluated, Bind.bind, Except.bind, stored]
  have walk : (forIn entries PUnit.unit fun row _ => do
      if (row.1.as keyTy).isNone || (row.2.as ty).isNone then
        throw s!"state map type mismatch '{name}'"
      pure (ForInStep.yield PUnit.unit) : Except String PUnit) = .ok ⟨⟩ := by
    apply walks
    intro row inside
    obtain ⟨k, v, rfl, a, b⟩ := typed row inside
    simp only [pack_typed a, pack_typed b]
    rfl
  erw [walk]
  rfl

theorem accept_member (known : key.eval ctx env = .ok place)
    (stored : state.maps.lookup name = some entries) (typed : TypedRows ctx keyTy ty entries) :
    runEffectWithEnv ctx (.readMember name destination keyTy ty key) env state =
      .ok ((destination, .bool (entries.lookup (Value.pack keyTy place)).isSome) :: env, state) := by
  simp only [runEffectWithEnv, known, Bind.bind, Except.bind, stored, canonical_eq]
  have walk : (forIn entries PUnit.unit fun row _ => do
      let some k := row.1.as keyTy | throw s!"state map key type mismatch '{name}'"
      let some v := row.2.as ty | throw s!"state map value type mismatch '{name}'"
      if !Noctium.canonical ctx keyTy k || !Noctium.canonical ctx ty v then
        throw s!"noncanonical state map entry '{name}'"
      pure (ForInStep.yield PUnit.unit) : Except String PUnit) = .ok ⟨⟩ := by
    apply walks
    intro row inside
    obtain ⟨k, v, rfl, a, b⟩ := typed row inside
    simp only [pack_typed a, pack_typed b]
    change (if (!Noctium.canonical ctx keyTy k ||
      !Noctium.canonical ctx ty v) = true then _ else _) = _
    rw [a, b]
    rfl
  erw [walk]
  rfl

end Maps

theorem given_nil : Given ctx env [] := trivial

theorem given_cons {input : Input} {rest : List Input} {value : input.ty.Denote}
    (known : (Expr.ref (ty := input.ty) input.name).eval ctx env = .ok value)
    (fits : Fits ctx input.ty value) (others : Given ctx env rest) :
    Given ctx env (input :: rest) := ⟨⟨value, known, fits⟩, others⟩

theorem constraints_nil : ConstraintsHold ctx env [] := trivial

theorem constraints_cons {condition : Expr .bool} {rest : List (Expr .bool)} {value : Bool}
    (known : condition.eval ctx env = .ok value) (good : value = true)
    (others : ConstraintsHold ctx env rest) : ConstraintsHold ctx env (condition :: rest) :=
  ⟨good ▸ known, others⟩

theorem yields_nil : Yields ctx env [] [] := rfl

theorem yields_cons {output : Output} {rest : List Output} {value : output.ty.Denote}
    {later : EvalEnv} (known : output.value.eval ctx env = .ok value)
    (others : Yields ctx env rest later) :
    Yields ctx env (output :: rest) ((output.name, Value.pack output.ty value) :: later) :=
  ⟨value, later, known, others, rfl⟩

theorem answers_nil : Answers ctx env [] [] := rfl

theorem answers_cons {output : Output} {rest : List Output} {value : output.ty.Denote}
    {later : EvalEnv} (known : output.value.eval ctx env = .ok value)
    (fits : Fits ctx output.ty value) (others : Answers ctx env rest later) :
    Answers ctx env (output :: rest) ((output.name, Value.pack output.ty value) :: later) :=
  ⟨value, later, known, fits, others, rfl⟩

def Initializes (ctx : EvalContext) (args : EvalEnv) (inits : List ConstructorInitializer)
    (state after : LedgerState) : Prop :=
  inits.foldlM (Constructor.initialize ctx args) state = .ok after

theorem initializes_nil : Initializes ctx env [] state state := rfl

theorem initializes_cons {name : String} {ty : Ty} {source : Expr ty} {value : ty.Denote}
    {rest : List ConstructorInitializer} {type : ConstructorType} {after : LedgerState}
    (known : source.eval ctx env = .ok value)
    (others : Initializes ctx env rest (setCell state name (Value.pack ty value)) after) :
    Initializes ctx env ({state := name, type := type, value := .scalar source} :: rest) state
      after := by
  unfold Initializes
  rw [List.foldlM_cons]
  simp only [Constructor.initialize, known]
  exact others

theorem accept_construction {ctor : Constructor} {fields : List StateDecl}
    {start after : LedgerState}
    (alone : ctor.witness = none) (defaults : Constructor.defaults fields = .ok start)
    (written : Initializes ctx env ctor.initializers start after)
    (quiet : ctor.runActions ctx env fields after = .ok after) :
    ctor.run ctx env fields = .ok after :=
  (Constructor.run_iff _ _ _ _ _).mpr ⟨alone, start, after, defaults, written, quiet⟩

theorem actions_require {ctor : Constructor} {ctx : EvalContext} {env : EvalEnv}
    {fields : List StateDecl} {state : LedgerState} {condition : Expr .bool} {good : Bool}
    (only : ctor.actions = [.step (.require condition) none]) (maps : ctor.mapInserts = [])
    (counters : ctor.counterIncrements = []) (sets : ctor.setInserts = [])
    (known : condition.eval ctx env = .ok good) :
    ctor.runActions ctx env fields state =
      if good then .ok state else .error "state transition guard failed" := by
  have effect : runEffectsWithGuardsAndEnv ctx [.require condition] [none] env state =
      runEffectWithEnv ctx (.require condition) env state := by
    cases ran : runEffectWithEnv ctx (.require condition) env state with
    | ok result => exact accept_plain ran
    | error reason => rw [← runEffectsWithEnv_singleton] at ran; exact ran
  have step : runEffectWithEnv ctx (.require condition) env state =
      if good then .ok (env, state) else .error "state transition guard failed" := by
    cases good <;> simp [runEffectWithEnv, known] <;> rfl
  unfold Constructor.runActions
  simp only [only, maps, counters, sets]
  cases good <;> simp [effect, step, Bind.bind, Except.bind, Pure.pure, Except.pure]

inductive Assertions (ctx : EvalContext) (env : EvalEnv) : List ConstructorAction → Prop where
  | nil : Assertions ctx env []
  | cons {test : Expr .bool} {value : Bool} {rest : List ConstructorAction}
      (known : test.eval ctx env = .ok value) (good : value = true)
      (next : Assertions ctx env rest) : Assertions ctx env (.step (.require test) none :: rest)

theorem accept_assertions {ctor : Constructor} {fields : List StateDecl}
    (maps : ctor.mapInserts = []) (counters : ctor.counterIncrements = [])
    (sets : ctor.setInserts = []) (checks : Assertions ctx env ctor.actions) :
    ctor.runActions ctx env fields state = .ok state := by
  unfold Constructor.runActions
  simp only [maps, counters, sets]
  generalize ctor.actions = actions at checks ⊢
  induction checks with
  | nil => rfl
  | @cons test value rest known good next ih =>
    have ran := accept_plain (accept_require (state := state) known good)
    simp only [List.forIn_nil, List.forIn_cons, Bind.bind, Except.bind, Pure.pure, Except.pure, ran] at ih ⊢
    exact ih

end Noctium.Verification.Entry
