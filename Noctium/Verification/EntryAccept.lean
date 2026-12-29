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
      have good : (!SourceEffects.canonicalValue ctx input.ty value) = false := by rw [fits]; rfl
      simp only [found, pack_typed fits, canonical_eq]
      change (if (!SourceEffects.canonicalValue ctx input.ty value) = true then _ else _) = _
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
  · have good : (!SourceEffects.canonicalValue ctx output.ty value) = false := by rw [fits]; rfl
    simp only [evaluated, canonical_eq]
    change (if (!SourceEffects.canonicalValue ctx output.ty value) = true then _ else _) = _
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
  have good : (!SourceEffects.canonicalValue ctx ty value) = false := by rw [fits]; rfl
  simp only [runEffectWithEnv, stored, pack_typed fits, canonical_eq]
  change (if (!SourceEffects.canonicalValue ctx ty value) = true then _ else _) = _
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

end Noctium.Verification.Entry
