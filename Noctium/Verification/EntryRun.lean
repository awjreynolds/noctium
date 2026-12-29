import Noctium.Verification.EntrySteps

namespace Noctium.Verification.Entry
open Outcomes (bind_ok)
open SourceEffects (runEffectsWithEnv_cons_step)

variable {ctx : EvalContext} {env next : EvalEnv} {state after : LedgerState}

def Given (ctx : EvalContext) (env : EvalEnv) : List Input → Prop
  | [] => True
  | input :: rest => (∃ value, (Expr.ref (ty := input.ty) input.name).eval ctx env = .ok value ∧
      Fits ctx input.ty value) ∧ Given ctx env rest

def Yields (ctx : EvalContext) (env : EvalEnv) : List Output → EvalEnv → Prop
  | [], results => [] = results
  | output :: rest, results => ∃ value later, output.value.eval ctx env = .ok value ∧
      Yields ctx env rest later ∧ (output.name, Value.pack output.ty value) :: later = results

private theorem walked {α : Type} {items : List α} {holds : α → Prop}
    {step : α → PUnit.{1} → Except String (ForInStep PUnit.{1})} {done : PUnit.{1}}
    (each : ∀ item result, step item ⟨⟩ = .ok result → holds item ∧ result = .yield ⟨⟩)
    (ran : forIn items PUnit.unit step = .ok done) : ∀ item ∈ items, holds item := by
  induction items with
  | nil => nofun
  | cons item rest ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨_, first, ran⟩ := bind_ok.mp ran
    obtain ⟨good, rfl⟩ := each _ _ first
    exact List.forall_mem_cons.mpr ⟨good, ih ran⟩

private theorem given {inputs : List Input}
    (each : ∀ input ∈ inputs, ∃ value,
      (Expr.ref (ty := input.ty) input.name).eval ctx env = .ok value) :
    Given ctx env inputs := by
  induction inputs with
  | nil => trivial
  | cons input rest ih =>
    obtain ⟨first, each⟩ := List.forall_mem_cons.mp each
    obtain ⟨value, found⟩ := first
    exact ⟨⟨value, found, (ref_ok found).2⟩, ih each⟩

private theorem held {constraints : List (Expr .bool)}
    (ran : runConstraints ctx env constraints = .ok ()) : ConstraintsHold ctx env constraints := by
  induction constraints with
  | nil => trivial
  | cons condition rest ih =>
    rw [runConstraints] at ran
    split at ran <;> first | contradiction | skip
    rename_i first
    exact ⟨first, ih ran⟩

private theorem yields {step : Output → Except String (String × Value)} {outputs : List Output}
    {results : EvalEnv}
    (each : ∀ output item, step output = .ok item → ∃ value,
      output.value.eval ctx env = .ok value ∧ (output.name, Value.pack output.ty value) = item)
    (ran : outputs.mapM step = .ok results) : Yields ctx env outputs results := by
  induction outputs generalizing results with
  | nil => cases ran; rfl
  | cons output rest ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨item, first, ran⟩ := bind_ok.mp ran
    obtain ⟨later, others, ran⟩ := bind_ok.mp ran
    cases ran
    obtain ⟨value, evaluated, rfl⟩ := each _ _ first
    exact ⟨value, later, evaluated, ih others, rfl⟩

private theorem circuit_ok {circuit : Circuit} {results : EvalEnv}
    (ran : circuit.run ctx env = .ok results) : Given ctx env circuit.inputs ∧
      ConstraintsHold ctx env circuit.constraints ∧ Yields ctx env circuit.outputs results := by
  unfold Circuit.run at ran
  dsimp only at ran
  split at ran <;> first | contradiction | skip
  split at ran <;> first | contradiction | skip
  obtain ⟨_, _, ran⟩ := bind_ok.mp ran
  obtain ⟨_, inputs, ran⟩ := bind_ok.mp ran
  obtain ⟨_, constraints, ran⟩ := bind_ok.mp ran
  refine ⟨given (walked (fun input result step => ?_) inputs), held constraints,
    yields (fun output item made => ?_) ran⟩
  · split at step <;> first | (cases step; done) | skip
    rename_i raw found
    split at step <;> first | (cases step; done) | skip
    rename_i value typed
    split at step <;> first | (cases step; done) | skip
    rename_i fits
    cases step
    refine ⟨⟨value, ?_⟩, rfl⟩
    simp only [Expr.eval, found, typed, ite_eq_right fits]
    rfl
  · obtain ⟨value, evaluated, made⟩ := bind_ok.mp made
    cases made
    exact ⟨value, evaluated, rfl⟩

theorem run_ok {entry : Entrypoint} {inputs outputs : EvalEnv}
    (ran : entry.run ctx inputs state = .ok (outputs, after)) :
    ∃ published final returned, Given ctx inputs entry.circuit.inputs ∧
      ConstraintsHold ctx inputs entry.circuit.constraints ∧
      Yields ctx inputs entry.circuit.outputs published ∧
      runEffectsWithGuardsAndEnv ctx entry.effects entry.effectGuards (published ++ inputs)
        state.resetCallEffects = .ok (final, after) ∧
      Yields ctx final entry.returns returned ∧ published ++ returned = outputs := by
  unfold Entrypoint.run at ran
  split at ran <;> first | contradiction | skip
  obtain ⟨published, circuit, ran⟩ := bind_ok.mp ran
  obtain ⟨⟨final, last⟩, effects, ran⟩ := bind_ok.mp ran
  obtain ⟨returned, answered, ran⟩ := bind_ok.mp ran
  cases ran
  obtain ⟨given, held, made⟩ := circuit_ok circuit
  refine ⟨published, final, returned, given, held, made, effects,
    yields (fun output item made => ?_) answered, rfl⟩
  obtain ⟨value, evaluated, made⟩ := bind_ok.mp made
  split at made <;> first | contradiction | skip
  cases made
  exact ⟨value, evaluated, rfl⟩

theorem run_named {entry : Entrypoint} {inputs : EvalEnv} {result : EvalEnv × LedgerState}
    (ran : entry.run ctx inputs state = .ok result) :
    uniqueNames (inputs.map Prod.fst) = true ∧
      ∀ item ∈ inputs, entry.circuit.inputs.any (·.name == item.1) = true := by
  unfold Entrypoint.run at ran
  split at ran <;> first | contradiction | skip
  obtain ⟨_, ran, _⟩ := bind_ok.mp ran
  unfold Circuit.run at ran
  dsimp only at ran
  split at ran <;> first | contradiction | skip
  split at ran <;> first | contradiction | skip
  rename_i unique
  obtain ⟨_, declared, _⟩ := bind_ok.mp ran
  refine ⟨by simpa using unique, walked (fun item result step => ?_) declared⟩
  split at step <;> first | (cases step; done) | skip
  rename_i known
  cases step
  exact ⟨by simpa using known, rfl⟩

theorem run_unguarded {effects : List Effect} :
    runEffectsWithGuardsAndEnv ctx effects [] env state =
      runEffectsWithGuardsAndEnv ctx effects (effects.map fun _ => none) env state := by
  simp [runEffectsWithGuardsAndEnv]

theorem run_nil (ran : runEffectsWithGuardsAndEnv ctx [] [] env state = .ok (next, after)) :
    env = next ∧ state = after := by
  cases ran
  exact ⟨rfl, rfl⟩

theorem run_plain {effect : Effect} {result : EvalEnv × LedgerState}
    (ran : runEffectsWithGuardsAndEnv ctx [effect] [none] env state = .ok result) :
    runEffectWithEnv ctx effect env state = .ok result := by
  rw [← runEffectsWithEnv_singleton]
  exact ran

private def fold (step : EvalEnv → LedgerState → Effect → Option (Expr .bool) →
    Except String (EvalEnv × LedgerState)) (guards : List (Option (Expr .bool)))
    (effects : List (Effect × Nat)) (frame : EvalEnv × LedgerState) :
    Except String (EvalEnv × LedgerState) :=
  effects.foldlM (fun frame item => step frame.1 frame.2 item.1 (guards[item.2]?.getD none)) frame

private theorem fold_later {step} (first : Option (Expr .bool))
    (guards : List (Option (Expr .bool))) (effects : List Effect) (start : Nat)
    (frame : EvalEnv × LedgerState) :
    fold step (first :: guards) (effects.zipIdx (start + 1)) frame =
      fold step guards (effects.zipIdx start) frame := by
  induction effects generalizing start frame with
  | nil => rfl
  | cons effect rest ih =>
    simp only [fold, List.zipIdx_cons, List.foldlM_cons, List.getElem?_cons_succ] at ih ⊢
    simp only [ih]

private theorem folds : ∃ step : EvalEnv → LedgerState → Effect → Option (Expr .bool) →
    Except String (EvalEnv × LedgerState),
    (∀ env state effect, step env state effect none = runEffectWithEnv ctx effect env state) ∧
    ∀ effects guards env state, guards.length = effects.length →
      runEffectsWithGuardsAndEnv ctx effects guards env state =
        if guards.all Option.isNone then runEffectsWithEnv ctx effects env state
        else fold step guards effects.zipIdx (env, state) := by
  refine ⟨?step, ?plain, fun effects guards env state long => ?same⟩
  case same =>
    simp only [runEffectsWithGuardsAndEnv, long]
    simp
    rfl
  case plain =>
    intro env state effect
    change Except.bind (runEffectWithEnv ctx effect env state) (fun (a, b) => .ok (a, b)) = _
    cases runEffectWithEnv ctx effect env state <;> rfl

theorem run_step {effect : Effect} {effects : List Effect} {guard : Option (Expr .bool)}
    {guards : List (Option (Expr .bool))} (long : guards.length = effects.length) :
    runEffectsWithGuardsAndEnv ctx (effect :: effects) (guard :: guards) env state = (do
      let frame ← runEffectsWithGuardsAndEnv ctx [effect] [guard] env state
      runEffectsWithGuardsAndEnv ctx effects guards frame.1 frame.2) := by
  obtain ⟨step, plain, folds⟩ := folds (ctx := ctx)
  have same (effects : List Effect) (guards : List (Option (Expr .bool))) (env state)
      (long : guards.length = effects.length) :
      runEffectsWithGuardsAndEnv ctx effects guards env state =
        fold step guards effects.zipIdx (env, state) := by
    rw [folds _ _ _ _ long]
    split <;> first | rfl | skip
    rename_i none
    clear folds
    induction effects generalizing guards env state with
    | nil => rfl
    | cons effect effects ih =>
      cases guards with
      | nil => cases long
      | cons guard guards =>
        simp only [List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at none
        obtain ⟨rfl, none⟩ := none
        rw [runEffectsWithEnv_cons_step]
        simp only [List.zipIdx_cons, fold, List.foldlM_cons, List.getElem?_cons_zero,
          Option.getD_some, plain]
        congr 1
        funext frame
        rw [ih _ _ _ (Nat.succ.inj long) none]
        exact (fold_later _ _ _ 0 _).symm
  rw [same _ _ _ _ (by simp [long]), same _ _ _ _ rfl, List.zipIdx_cons]
  simp only [fold, List.zipIdx_cons, List.zipIdx_nil, List.foldlM_cons, List.foldlM_nil, bind_pure]
  congr 1
  funext frame
  rw [same _ _ _ _ long]
  exact fold_later guard guards effects 0 frame

theorem run_cons {effect : Effect} {effects : List Effect} {guard : Option (Expr .bool)}
    {guards : List (Option (Expr .bool))}
    (ran : runEffectsWithGuardsAndEnv ctx (effect :: effects) (guard :: guards) env state =
      .ok (next, after)) :
    ∃ middle later, runEffectsWithGuardsAndEnv ctx [effect] [guard] env state =
        .ok (middle, later) ∧
      runEffectsWithGuardsAndEnv ctx effects guards middle later = .ok (next, after) := by
  have long : guards.length = effects.length := by
    simp only [runEffectsWithGuardsAndEnv] at ran
    by_cases long : guards.length = effects.length
    · exact long
    · simp [long] at ran
      cases ran
  rw [run_step long] at ran
  obtain ⟨⟨middle, later⟩, first, rest⟩ := bind_ok.mp ran
  exact ⟨middle, later, first, rest⟩

end Noctium.Verification.Entry
