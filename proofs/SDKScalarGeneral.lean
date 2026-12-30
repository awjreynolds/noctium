import proofs.SDKScalarReplay

/-! Translation validation for a family of two-declaration byte programs.
The check compares the source schedule with the expression returned by the
same Witness.compile call used for direct witness registration. -/
namespace Noctium.SDKScalarGeneral

open SDKScalarElaboration SDKScalarVerification

abbrev Bindings := List (String × ByteExpr)
abbrev Check := ByteExpr × ByteExpr
abbrev Summary := List Check × ByteExpr

def normalize (env : Bindings) : Expr (.uint 255) → Option Summary
  | .ref name => do return ([], ← env.lookup name)
  | .uint 255 1 => some ([], .one)
  | .letE (source := .uint 255) name value body => do
    let a ← normalize env value
    let b ← normalize ((name, a.2) :: env) body
    return (a.1 ++ b.1, b.2)
  | .assertE (.eq (ty := .uint 255) left right) body => do
    let a ← normalize env left
    let b ← normalize env right
    let c ← normalize env body
    return (a.1 ++ b.1 ++ [(a.2, b.2)] ++ c.1, c.2)
  | _ => none

def materialize (r : Request) (vars : Bindings) : EvalEnv :=
  vars.map fun (k, v) => (k, .uint 255 (v.value r).val)

private theorem find (r : Request) (vars : Bindings) (name : String) (x : ByteExpr)
    (lookup : vars.lookup name = some x) :
    (materialize r vars).lookup name = some (.uint 255 (x.value r).val) := by
  induction vars with
  | nil => simp at lookup
  | cons p rest ih =>
    obtain ⟨key, val⟩ := p
    by_cases same : name = key
    · subst key
      simp at lookup
      simp [materialize, lookup]
    · have neq : (name == key) = Bool.false := by simpa using same
      simp [List.lookup, neq] at lookup
      simpa [materialize, List.lookup, neq] using ih lookup

def passesAll (r : Request) (checks : List Check) : _root_.Bool :=
  checks.all fun (l, u) => l.value r == u.value r

def outcome (ctx : EvalContext) (r : Request) (s : Summary) : Except String Nat :=
  if passesAll r s.1 then .ok (s.2.value r).val else .error (ctx.reportUnsupported .expressionAssertion)

private theorem append (r : Request) (a b : List Check) :
    passesAll r (a ++ b) = (passesAll r a && passesAll r b) := by
  simp only [passesAll, List.all_append]

theorem normalize_sound (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (vars : Bindings) (e : Expr (.uint 255)) (s : Summary)
    (matched : normalize vars e = some s) :
    e.eval ctx (materialize r vars) = outcome ctx r s := by
  induction vars, e using normalize.induct generalizing s with
  | case1 vars name =>
    simp only [normalize, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at matched
    obtain ⟨x, lookup, rfl⟩ := matched
    rw [Expr.eval, find r vars name x lookup]
    have bound : (x.value r).val ≤ 255 := Nat.le_of_lt_succ (x.value r).isLt
    have below : (x.value r).val < Field.modulus := Nat.lt_of_le_of_lt bound (by decide)
    simp [Value.as, canonical_eq, modulus, bound, below, show 255 ≤ ScalarPolicy.maxUint by decide]
    rfl
  | case2 vars =>
    simp only [normalize, Option.some.injEq] at matched
    subst s
    simp [Expr.eval, canonical_eq, modulus, show 255 ≤ ScalarPolicy.maxUint by decide,
      show 1 < Field.modulus by decide]
    rfl
  | case3 vars name value body ihValue ihBody =>
    simp only [normalize, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at matched
    obtain ⟨a, ha, b, hb, rfl⟩ := matched
    rw [Expr.eval, ihValue a ha]
    by_cases ok : passesAll r a.1 = Bool.true
    · rw [outcome, ite_eq_left ok]
      change body.eval ctx (materialize r ((name, a.2) :: vars)) = _
      rw [ihBody a b hb]
      simp [outcome, append, ok]
    · simp [outcome, append, ok, Bind.bind, Except.bind]
  | case4 vars left right body ihLeft ihRight ihBody =>
    simp only [normalize, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at matched
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := matched
    rw [Expr.eval, Expr.eval, ihLeft a ha, ihRight b hb, ihBody c hc]
    have single : passesAll r [(a.2, b.2)] = (a.2.value r == b.2.value r) := by
      simp [passesAll]
    cases ha' : passesAll r a.1 <;> cases hb' : passesAll r b.1 <;>
      simp only [outcome, append, single, ha', hb', Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
    split
    next yes =>
      change (a.2.value r == b.2.value r) = Bool.true at yes
      rw [yes, Bool.true_and]
    next no =>
      change ¬ (a.2.value r == b.2.value r) = Bool.true at no
      rw [Bool.eq_false_iff.mpr no, Bool.false_and]
      rfl
  | case5 => simp_all only [normalize, reduceCtorEq]

def initial : Bindings :=
  [("expected", .expected), ("seed", .seed), ("$helper3", .reply 0),
   ("$helper6", .reply 1), ("$helper9", .reply 2), ("$helper12", .reply 3),
   ("$helper15", .reply 4)]

def checks (steps : List Step) : List Check :=
  steps.filterMap fun
    | .check l u => some (l, u)
    | _ => none

private theorem checks_exact (r : Request) (steps : List Step) :
    passesAll r (checks steps) = steps.all (passes r) := by
  induction steps with
  | nil => rfl
  | cons a rest ih =>
    unfold passesAll checks at ih ⊢
    cases a <;> simp [passes, ih]

deriving instance DecidableEq for ByteExpr

def operation (c : Circuit) : Entrypoint :=
  { name := "claim", circuit := c, effects := [.writeCell "total" (.uint 255) (.ref "result")],
    effectGuards := [none] }

private def layout (i : Input) := (i.name, i.ty, i.visibility, i.span)

private theorem layout_eq (xs ys : List Input) (h : xs.map layout = ys.map layout) : xs = ys := by
  let restore := fun (n, t, v, s) => Input.mk n t v s
  have same := congrArg (List.map restore) h
  simpa [List.map_map, Function.comp_def, restore, layout] using same

/-- The source interpreter handles only two ordered byte parameters, a unary
helper and at most five replies. Require the reviewed source and compiler
argument layout, plus exactly the same five provider calls in the same order. -/
def eligible (p : Helpers.Program) (compiled : Witness.Compiled) : _root_.Bool :=
  let roles := fun (p : Helpers.Program) => p.declarations.map fun d =>
    (d.id, d.name, d.parameters.map (fun param => (param.name, param.ty)), d.result)
  let providers := fun (p : Helpers.Program) => p.witnesses.map fun w =>
    (w.name, w.operation, w.capability, w.privateKey,
      w.parameters.map (fun arg => (arg.name, arg.type)), w.result)
  let calls := fun (steps : List Step) => steps.filter fun
    | .ask .. => Bool.true
    | _ => Bool.false
  roles p == roles TypedWitness.scalarProgram &&
    providers p == providers TypedWitness.scalarProgram &&
    p.exports.map (fun e => e.inputs.map layout) ==
      TypedWitness.scalarProgram.exports.map (fun e => e.inputs.map layout) &&
    (extract p).map (fun s => calls s.1) == some (calls schedule.1) &&
    SDKScalarReplay.callsOK compiled.calls

/-- Both observations are computed independently. In particular the compiler
need not retain the source's local names or let structure. -/
def matchesBody (p : Helpers.Program) (c : Circuit) : _root_.Bool :=
  match extract p, c.constraints, c.outputs with
  | some s, [], [⟨"result", .uint 255, e, _⟩] =>
    decide (normalize initial e = some (checks s.1, s.2))
  | _, _, _ => Bool.false

def checked (ctx : EvalContext) (p : Helpers.Program) (compiled : Witness.Compiled) : _root_.Bool :=
  let c := compiled.circuit
  eligible p compiled &&
    decide (c.inputs.map layout = SDKScalarSource.claim.circuit.inputs.map layout) &&
    (c.validate (evaluationCapabilities ctx)).isOk &&
    (Disclosure.entrypoint (operation c)).isOk &&
    matchesBody p c

/-- This calls the direct witness frontend's production compiler, including
preparation, erasure and hosted lowering. No source execution enters the test. -/
def validates (ctx : EvalContext) (p : Helpers.Program) (name : String) : _root_.Bool :=
  match Witness.compile p "scalar" name with
  | .error _ => Bool.false
  | .ok compiled => checked ctx p compiled

open SDKScalarSource (claim Canonical)

private theorem loop {α : Type} {xs : List α}
    {f : α → PUnit → Except String (ForInStep PUnit)}
    (ok : ∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn xs PUnit.unit f = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.forIn_cons, ok x (by simp)]
    exact ih (fun y mem => ok y (by simp [mem]))

private theorem run_circuit (c : Circuit) (inputs : c.inputs = claim.circuit.inputs) {ctx : EvalContext} {env : EvalEnv} (valid : Canonical ctx env)
    (validated : c.validate (evaluationCapabilities ctx) = .ok ()) :
    c.run ctx env = (do
      runConstraints ctx env c.constraints
      c.outputs.mapM fun o => do
        pure (o.name, Value.pack o.ty (← o.value.eval ctx env))) := by
  unfold Circuit.run
  rw [validated, inputs]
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
        next canonical => simp only [found, typed, canonical]; rfl
  · intro pair mem
    have declared : pair.1 ∈ claim.circuit.inputs.map Input.name := by
      rw [← valid.names]
      exact List.mem_map_of_mem mem
    obtain ⟨input, found, same⟩ := List.mem_map.mp declared
    have existsName : claim.circuit.inputs.any (fun input => input.name == pair.1) = Bool.true :=
      List.any_eq_true.mpr ⟨input, found, beq_iff_eq.mpr same⟩
    simp [existsName] <;> rfl

private theorem sourceInputs (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) : Canonical ctx r.env := by
  have bound (n : Fin 256) : n.val ≤ 255 := Nat.le_of_lt_succ n.isLt
  exact SDKScalarSource.canonical ctx modulus _ _ _ _ _ _ _
    (bound r.expected) (bound r.seed) (bound r.staged) (bound r.firstRead)
    (bound r.firstLookup) (bound r.secondRead) (bound r.secondLookup)

private theorem store (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old n : Fin 256) (c : Circuit)
    (disclosed : Disclosure.entrypoint (operation c) = .ok ())
    (result : c.run ctx r.env = .ok [("result", .uint 255 n.val)]) :
    (operation c).run ctx r.env (ledger old) =
      .ok ([("result", .uint 255 n.val)], ledger n) := by
  have bound : n.val ≤ 255 := Nat.le_of_lt_succ n.isLt
  have below : n.val < Field.modulus := Nat.lt_of_le_of_lt bound (by decide)
  have effect : runEffectsWithGuardsAndEnv ctx
      (operation c).effects (operation c).effectGuards (("result", .uint 255 n.val) :: r.env)
      (ledger old) = .ok (("result", .uint 255 n.val) :: r.env, ledger n) := by
    simp! [operation, ledger, runEffectsWithGuardsAndEnv, runEffectsWithEnv,
      runEffectWithEnv, Expr.eval, Value.as, Value.pack, canonical_eq, modulus, bound,
      show 255 ≤ ScalarPolicy.maxUint by decide, below, Nat.not_le.mpr below,
      Nat.not_lt.mpr bound, Except.pure, Except.bind, Bind.bind, Pure.pure]
    rfl
  unfold Entrypoint.run
  rw [disclosed, show (operation c).circuit = c from rfl, result]
  simp only [Except.pure, Except.bind, Bind.bind, Pure.pure, List.cons_append, List.nil_append]
  simp only [operation, ledger, LedgerState.resetCallEffects] at effect ⊢
  rw [effect]
  rfl

def expected (n : Fin 256) : EvalEnv × LedgerState :=
  ([("result", .uint 255 n.val)], ledger n)

private theorem isOK {α : Type} (v : Except α Unit) (ok : v.isOk = Bool.true) : v = .ok () := by
  cases v with
  | ok => rfl
  | error => contradiction

theorem checked_execution (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (p : Helpers.Program) (compiled : Witness.Compiled) (ok : checked ctx p compiled = Bool.true)
    (r : Request) (old : Fin 256) :
    ((operation compiled.circuit).run ctx r.env (ledger old)).toOption =
      (run p r).map fun x => expected x.1 := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_, layoutEq⟩, validated⟩, disclosed⟩, matched⟩ := ok
  have valid := isOK _ validated
  have disclosure := isOK _ disclosed
  have ran := run_circuit _ (layout_eq _ _ layoutEq) (sourceInputs ctx modulus r) valid
  unfold matchesBody at matched
  split at matched
  next s e span source constraints outputs =>
    have norm := normalize_sound ctx modulus r initial e _ (of_decide_eq_true matched)
    change e.eval ctx r.env = outcome ctx r (checks s.1, s.2) at norm
    rw [constraints, outputs] at ran
    simp only [runConstraints, List.mapM_cons, List.mapM_nil, norm, outcome, checks_exact,
      Pure.pure, Except.pure, Bind.bind, Except.bind] at ran
    rw [run, source]
    simp only [Bind.bind, Option.bind]
    cases good : s.1.all (passes r) with
    | «true» =>
      simp only [good, ↓reduceIte] at ran
      rw [store ctx modulus r old (s.2.value r) _ disclosure ran]
      simp only [guard, ↓reduceIte]
      rfl
    | «false» =>
      simp only [good, Bool.false_eq_true, ↓reduceIte] at ran
      unfold Entrypoint.run
      rw [disclosure, show (operation compiled.circuit).circuit = compiled.circuit from rfl, ran]
      simp only [guard, Bool.false_eq_true, ↓reduceIte]
      rfl
  next => contradiction

/-- None signals compilation failure. A selected invocation can still refuse. -/
def invoke (ctx : EvalContext) (p : Helpers.Program) (name : String) (r : Request) (old : Fin 256) :
    Option (Except String (EvalEnv × LedgerState)) := do
  let compiled ← (Witness.compile p "scalar" name).toOption
  return (operation compiled.circuit).run ctx r.env (ledger old)

theorem preservation (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (p : Helpers.Program) (name : String) (ok : validates ctx p name = Bool.true)
    (r : Request) (old : Fin 256) :
    (invoke ctx p name r old).map Except.toOption =
      some ((run p r).map fun x => expected x.1) := by
  unfold validates at ok
  split at ok
  next => contradiction
  next compiled compiledEq =>
    rw [invoke, compiledEq]
    exact congrArg some (checked_execution ctx modulus p compiled ok r old)

theorem success_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (p : Helpers.Program) (name : String) (ok : validates ctx p name = Bool.true)
    (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState) :
    invoke ctx p name r old = some (.ok (out, after)) ↔
      ∃ n journal, run p r = some (n, journal) ∧
        out = [("result", .uint 255 n.val)] ∧ after = ledger n := by
  have exactResult := preservation ctx modulus p name ok r old
  have eq : invoke ctx p name r old = some (.ok (out, after)) ↔
      (invoke ctx p name r old).map Except.toOption = some (some (out, after)) := by
    rcases invoke ctx p name r old with _ | (_ | _) <;> simp [Except.toOption]
  rw [eq, exactResult]
  rcases run p r with _ | ⟨n, j⟩ <;> simp [expected, eq_comm]

theorem refusal_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (p : Helpers.Program) (name : String) (ok : validates ctx p name = Bool.true)
    (r : Request) (old : Fin 256) :
    (∃ message, invoke ctx p name r old = some (.error message)) ↔ run p r = none := by
  have eq : (∃ message, invoke ctx p name r old = some (.error message)) ↔
      (invoke ctx p name r old).map Except.toOption = some none := by
    rcases invoke ctx p name r old with _ | (_ | _) <;> simp [Except.toOption]
  rw [eq, preservation ctx modulus p name ok r old]
  simp

end Noctium.SDKScalarGeneral
