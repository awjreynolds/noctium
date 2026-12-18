import tests.WitnessSource

/-! Source behavior of the checked `TypedWitness.ScalarWitness.claim` fixture.
The evaluator receives typed values returned by host callbacks as circuit
inputs. The theorems below state exactly which replies succeed, which public
result and cell value follow, and why a stale cache reply fails. -/
namespace Noctium.SDKScalarSource

def claim : Entrypoint := TypedWitness.ScalarWitness.entrypoints[0]'(by decide)

def schema : List (String × Ty) :=
  [("expected", .uint 255), ("seed", .uint 255),
   ("$helper3", .uint 255), ("$helper6", .uint 255),
   ("$helper9", .uint 255), ("$helper12", .uint 255), ("$helper15", .uint 255)]

def invocation (expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond : Nat) : EvalEnv :=
  [("expected", .uint 255 expected), ("seed", .uint 255 seed),
   ("$helper3", .uint 255 afterStage), ("$helper6", .uint 255 cacheFirst),
   ("$helper9", .uint 255 lookupFirst), ("$helper12", .uint 255 cacheSecond),
   ("$helper15", .uint 255 lookupSecond)]

def state (total : Nat) : LedgerState := {cells := [("total", .uint 255 total)]}

def validReplies (expected afterStage cacheFirst lookupFirst cacheSecond lookupSecond : Nat) : Prop :=
  afterStage = 1 ∧ cacheFirst = 1 ∧ cacheSecond = 1 ∧
    lookupFirst = expected ∧ lookupSecond = expected

private def responseExpr (cacheName lookupName helperName : String) : Expr (.uint 255) :=
  Expr.letE (source := .uint 255) helperName (.ref cacheName) <|
    (((.ref helperName : Expr (.uint 255)).eq (.uint 255 1)).assertE (.ref lookupName))

def scalarOutput : Expr (.uint 255) :=
  Expr.letE (source := .uint 255) "$helper0" (.ref "expected") <|
    Expr.letE (source := .uint 255) "$helper4" (.ref "$helper3") <|
      (((.ref "$helper4" : Expr (.uint 255)).eq (.uint 255 1)).assertE <|
        Expr.letE (source := .uint 255) "$helper10" (responseExpr "$helper6" "$helper9" "$helper7") <|
          Expr.letE (source := .uint 255) "$helper16" (responseExpr "$helper12" "$helper15" "$helper13") <|
            (((.ref "$helper10" : Expr (.uint 255)).eq (.ref "$helper0")).assertE <|
              ((.ref "$helper16" : Expr (.uint 255)).eq (.ref "$helper0")).assertE (.ref "$helper0")))

def modeledOutputs : List Output := [{name := "result", ty := .uint 255, value := scalarOutput}]

theorem actual_inputs : claim.circuit.inputs.map (fun input => (input.name, input.ty)) = schema := by
  with_unfolding_all rfl

theorem actual_outputs : claim.circuit.outputs = modeledOutputs := by
  with_unfolding_all rfl

theorem actual_constraints : claim.circuit.constraints = [] := by
  with_unfolding_all rfl

/-- A canonical circuit environment has precisely the declared input order,
unique names, and successful typed source references for every input. -/
structure Canonical (ctx : EvalContext) (env : EvalEnv) : Prop where
  names : env.map Prod.fst = claim.circuit.inputs.map Input.name
  unique : uniqueNames (env.map Prod.fst) = Bool.true
  references : ∀ input ∈ claim.circuit.inputs,
    ∃ value, (Expr.ref input.name : Expr input.ty).eval ctx env = .ok value

private def Admitted (ctx : EvalContext) (env : EvalEnv) (field : String × Ty) : Prop :=
  ∃ value, (Expr.ref field.1 : Expr field.2).eval ctx env = .ok value

private theorem uint_admitted {ctx : EvalContext} {env : EvalEnv} {name : String}
    {maximum value : Nat} (found : env.lookup name = some (.uint maximum value))
    (modulus : ctx.modulus = Field.modulus) (supported : maximum ≤ ScalarPolicy.maxUint)
    (bounded : value ≤ maximum) : Admitted ctx env (name, .uint maximum) := by
  refine ⟨value, ?_⟩
  have fieldBound : value < Field.modulus :=
    Nat.lt_of_le_of_lt bounded (Nat.lt_of_le_of_lt supported ScalarPolicy.maxUint_lt_native)
  simp [Expr.eval, found, Value.as, canonical_eq, modulus, supported, bounded, fieldBound] <;> rfl

theorem canonical (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond : Nat)
    (expectedBound : expected ≤ 255) (seedBound : seed ≤ 255)
    (afterStageBound : afterStage ≤ 255) (cacheFirstBound : cacheFirst ≤ 255)
    (lookupFirstBound : lookupFirst ≤ 255) (cacheSecondBound : cacheSecond ≤ 255)
    (lookupSecondBound : lookupSecond ≤ 255) :
    Canonical ctx (invocation expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond) := by
  refine ⟨?_, ?_, ?_⟩
  · have names := congrArg (List.map Prod.fst) actual_inputs
    simpa [List.map_map, Function.comp_def, invocation, schema] using names.symm
  · simp [invocation, uniqueNames]
    decide
  · have admitted : ∀ field ∈ schema,
      Admitted ctx (invocation expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond) field := by
      simp only [schema, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨uint_admitted rfl modulus (by decide) expectedBound,
        uint_admitted rfl modulus (by decide) seedBound,
        uint_admitted rfl modulus (by decide) afterStageBound,
        uint_admitted rfl modulus (by decide) cacheFirstBound,
        uint_admitted rfl modulus (by decide) lookupFirstBound,
        uint_admitted rfl modulus (by decide) cacheSecondBound,
        uint_admitted rfl modulus (by decide) lookupSecondBound⟩
    rw [← actual_inputs] at admitted
    intro input mem
    exact admitted (input.name, input.ty) (List.mem_map_of_mem mem)

private theorem loop {α : Type} {xs : List α}
    {f : α → PUnit → Except String (ForInStep PUnit)}
    (ok : ∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn xs PUnit.unit f = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.forIn_cons, ok x (by simp)]
    exact ih (fun y mem => ok y (by simp [mem]))

theorem run_of_canonical {ctx : EvalContext} {env : EvalEnv} (valid : Canonical ctx env)
    (validated : claim.circuit.validate (evaluationCapabilities ctx) = .ok ()) :
    claim.circuit.run ctx env = (do
      runConstraints ctx env claim.circuit.constraints
      claim.circuit.outputs.mapM fun o => do
        pure (o.name, Value.pack o.ty (← o.value.eval ctx env))) := by
  unfold Circuit.run
  rw [validated]
  simp only [valid.unique, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [loop, loop]
  · rfl
  · intro input mem
    obtain ⟨value, evaluated⟩ := valid.references input mem
    rw [Expr.eval] at evaluated
    split at evaluated <;> try contradiction
    next raw found =>
      split at evaluated <;> try contradiction
      next value typed =>
        dsimp only at evaluated
        split at evaluated <;> try contradiction
        next canonical => simp only [typed, canonical]; rfl
  · intro pair mem
    have declared : pair.1 ∈ claim.circuit.inputs.map Input.name := by
      rw [← valid.names]
      exact List.mem_map_of_mem mem
    obtain ⟨input, found, same⟩ := List.mem_map.mp declared
    have existsName : claim.circuit.inputs.any (fun input => input.name == pair.1) = Bool.true :=
      List.any_eq_true.mpr ⟨input, found, beq_iff_eq.mpr same⟩
    simp [existsName] <;> rfl

theorem validated (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) :
    claim.circuit.validate (evaluationCapabilities ctx) = .ok () := by
  unfold evaluationCapabilities
  rw [modulus]
  with_unfolding_all rfl

private theorem circuit_run_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond : Nat)
    (expectedBound : expected ≤ 255) (seedBound : seed ≤ 255)
    (afterStageBound : afterStage ≤ 255) (cacheFirstBound : cacheFirst ≤ 255)
    (lookupFirstBound : lookupFirst ≤ 255) (cacheSecondBound : cacheSecond ≤ 255)
    (lookupSecondBound : lookupSecond ≤ 255) (result : EvalEnv) :
    claim.circuit.run ctx
        (invocation expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond) = .ok result ↔
      validReplies expected afterStage cacheFirst lookupFirst cacheSecond lookupSecond ∧
        result = [("result", .uint 255 expected)] := by
  have canonicalInputs := canonical ctx modulus expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond
    expectedBound seedBound afterStageBound cacheFirstBound lookupFirstBound cacheSecondBound lookupSecondBound
  rw [run_of_canonical
    canonicalInputs
    (validated ctx modulus)]
  rw [actual_constraints, actual_outputs]
  have fieldBound : 255 < Field.modulus := by decide
  have oneFieldBound : 1 < Field.modulus := by omega
  have expectedBelow : ¬ Field.modulus ≤ expected := by omega
  have seedBelow : ¬ Field.modulus ≤ seed := by omega
  have afterStageBelow : ¬ Field.modulus ≤ afterStage := by omega
  have cacheFirstBelow : ¬ Field.modulus ≤ cacheFirst := by omega
  have lookupFirstBelow : ¬ Field.modulus ≤ lookupFirst := by omega
  have cacheSecondBelow : ¬ Field.modulus ≤ cacheSecond := by omega
  have lookupSecondBelow : ¬ Field.modulus ≤ lookupSecond := by omega
  have expectedWithin : ¬ 255 < expected := Nat.not_lt_of_ge expectedBound
  have seedWithin : ¬ 255 < seed := Nat.not_lt_of_ge seedBound
  have afterStageWithin : ¬ 255 < afterStage := Nat.not_lt_of_ge afterStageBound
  have cacheFirstWithin : ¬ 255 < cacheFirst := Nat.not_lt_of_ge cacheFirstBound
  have lookupFirstWithin : ¬ 255 < lookupFirst := Nat.not_lt_of_ge lookupFirstBound
  have cacheSecondWithin : ¬ 255 < cacheSecond := Nat.not_lt_of_ge cacheSecondBound
  have lookupSecondWithin : ¬ 255 < lookupSecond := Nat.not_lt_of_ge lookupSecondBound
  with_unfolding_all
    simp! [modeledOutputs, scalarOutput, responseExpr, invocation, validReplies, canonical_eq, modulus,
      ScalarPolicy.maxUint, ScalarPolicy.maxBits, expectedBound, seedBound, afterStageBound,
      cacheFirstBound, lookupFirstBound, cacheSecondBound, lookupSecondBound, fieldBound,
      expectedBelow, seedBelow, afterStageBelow, cacheFirstBelow, lookupFirstBelow,
      cacheSecondBelow, lookupSecondBelow, expectedWithin, seedWithin, afterStageWithin,
      cacheFirstWithin, lookupFirstWithin, cacheSecondWithin, lookupSecondWithin, oneFieldBound,
      runConstraints, Expr.eval, Value.as, Value.pack,
      List.lookup, Except.pure, Except.bind, Bind.bind, Pure.pure]
  by_cases a : afterStage = 1
  · by_cases b : cacheFirst = 1
    · by_cases c : cacheSecond = 1
      · by_cases d : lookupFirst = expected
        · by_cases e : lookupSecond = expected
          · simp [a, b, c, d, e, Except.bind, expectedBelow, expectedWithin]
            exact eq_comm
          · simp [a, b, c, d, e, Except.bind, throw, expectedBelow, expectedWithin, lookupSecondBelow, lookupSecondWithin]
        · simp [a, b, c, d, Except.bind, throw, lookupFirstBelow, lookupFirstWithin]
      · simp [a, b, c, Except.bind, throw]
    · simp [a, b, Except.bind, throw]
  · simp [a, Except.bind, throw]

private theorem disclosed : Disclosure.entrypoint claim = .ok () := by
  with_unfolding_all rfl

private theorem from_circuit (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (expected total : Nat) (expectedBound : expected ≤ 255) (env : EvalEnv)
    (circuit : claim.circuit.run ctx env = .ok [("result", .uint 255 expected)]) :
    claim.run ctx env (state total) = .ok ([ ("result", .uint 255 expected) ], state expected) := by
  have below : expected < Field.modulus := Nat.lt_of_le_of_lt expectedBound (by decide)
  have effect : runEffectsWithGuardsAndEnv
      {ctx with pagedBindings := claim.pagedBindings, pagedBindingsV2 := claim.pagedBindingsV2}
      claim.effects claim.effectGuards (("result", .uint 255 expected) :: env) (state total) =
      .ok (("result", .uint 255 expected) :: env, state expected) := by
    simp! [claim, TypedWitness.ScalarWitness, state, runEffectsWithGuardsAndEnv, runEffectsWithEnv,
      runEffectWithEnv, Expr.eval, Value.as, Value.pack, canonical_eq, modulus, expectedBound,
      show 255 ≤ ScalarPolicy.maxUint by decide, below, Nat.not_le.mpr below,
      Nat.not_lt.mpr expectedBound, Except.pure, Except.bind, Bind.bind, Pure.pure]
    rfl
  unfold Entrypoint.run
  rw [disclosed, circuit]
  simp only [Except.pure, Except.bind, Bind.bind, Pure.pure, List.cons_append, List.nil_append]
  simp only [state] at effect ⊢
  rw [effect]
  rfl

theorem successful_run (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (expected seed total afterStage cacheFirst lookupFirst cacheSecond lookupSecond : Nat)
    (expectedBound : expected ≤ 255) (seedBound : seed ≤ 255) (_totalBound : total ≤ 255)
    (afterStageBound : afterStage ≤ 255) (cacheFirstBound : cacheFirst ≤ 255)
    (lookupFirstBound : lookupFirst ≤ 255) (cacheSecondBound : cacheSecond ≤ 255)
    (lookupSecondBound : lookupSecond ≤ 255)
    (replies : validReplies expected afterStage cacheFirst lookupFirst cacheSecond lookupSecond) :
    claim.run ctx (invocation expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond)
      (state total) = .ok ([("result", .uint 255 expected)], state expected) := by
  have circuit := (circuit_run_iff ctx modulus expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond
    expectedBound seedBound afterStageBound cacheFirstBound lookupFirstBound cacheSecondBound lookupSecondBound
    [("result", .uint 255 expected)]).mpr ⟨replies, rfl⟩
  exact from_circuit ctx modulus expected total expectedBound _ circuit

theorem claim_run_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (expected seed total afterStage cacheFirst lookupFirst cacheSecond lookupSecond : Nat)
    (expectedBound : expected ≤ 255) (seedBound : seed ≤ 255) (totalBound : total ≤ 255)
    (afterStageBound : afterStage ≤ 255) (cacheFirstBound : cacheFirst ≤ 255)
    (lookupFirstBound : lookupFirst ≤ 255) (cacheSecondBound : cacheSecond ≤ 255)
    (lookupSecondBound : lookupSecond ≤ 255) (outputs : EvalEnv) (after : LedgerState) :
    claim.run ctx (invocation expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond)
        (state total) = .ok (outputs, after) ↔
      validReplies expected afterStage cacheFirst lookupFirst cacheSecond lookupSecond ∧
        outputs = [("result", .uint 255 expected)] ∧ after = state expected := by
  constructor
  · intro success
    have unfolded := success
    unfold Entrypoint.run at unfolded
    rw [disclosed] at unfolded
    cases circuitResult : claim.circuit.run ctx
        (invocation expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond) with
    | error err => simp [circuitResult, Except.bind, Bind.bind] at unfolded
    | ok result =>
      have circuitFacts := (circuit_run_iff ctx modulus expected seed afterStage cacheFirst lookupFirst cacheSecond lookupSecond
        expectedBound seedBound afterStageBound cacheFirstBound lookupFirstBound cacheSecondBound lookupSecondBound result).mp
        circuitResult
      rcases circuitFacts with ⟨replies, resultEq⟩
      subst result
      have exactRun := successful_run ctx modulus expected seed total afterStage cacheFirst lookupFirst cacheSecond lookupSecond
        expectedBound seedBound totalBound afterStageBound cacheFirstBound lookupFirstBound cacheSecondBound lookupSecondBound replies
      have pair := Except.ok.inj (success.symm.trans exactRun)
      exact ⟨replies, congrArg Prod.fst pair, congrArg Prod.snd pair⟩
  · rintro ⟨replies, rfl, rfl⟩
    exact successful_run ctx modulus expected seed total afterStage cacheFirst lookupFirst cacheSecond lookupSecond
      expectedBound seedBound totalBound afterStageBound cacheFirstBound lookupFirstBound cacheSecondBound lookupSecondBound replies

/-- A rejected post-stage private-state reply produces no successful
entrypoint result, even when every later reply matches the requested scalar. -/
theorem rejects_zero_stage_reply (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus) :
    (claim.run ctx (invocation 7 13 0 1 7 1 7) (state 4)).isOk = Bool.false := by
  cases outcome : claim.run ctx (invocation 7 13 0 1 7 1 7) (state 4) with
  | error message => rfl
  | ok result =>
    have accepted := (claim_run_iff ctx modulus 7 13 4 0 1 7 1 7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      result.1 result.2).mp outcome
    rcases accepted with ⟨replies, _, _⟩
    simp [validReplies] at replies

end Noctium.SDKScalarSource
