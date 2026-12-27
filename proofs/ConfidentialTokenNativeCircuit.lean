import proofs.ConfidentialTokenNativeInterpreter

/-! The circuit half of a call. Located inputs, constraints and outputs hold on the
wires exactly when the source circuit accepts the same typed inputs. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint ValidDigest littleEndian)
open ConfidentialTokenMintCreditCompleteness (high low)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step} {Γ : Symbols}
  {env : EvalEnv}

private theorem forIn_iff {α : Type} {items : List α} {P : α → Prop}
    {body : α → PUnit → Except String (ForInStep PUnit)}
    (each : ∀ item, (P item ∧ body item ⟨⟩ = .ok (.yield ⟨⟩)) ∨
      (¬P item ∧ ∃ e, body item ⟨⟩ = .error e)) :
    forIn items PUnit.unit body = .ok ⟨⟩ ↔ ∀ item ∈ items, P item := by
  induction items with
  | nil => exact ⟨fun _ => by simp, fun _ => rfl⟩
  | cons item items ih =>
    rw [List.forIn_cons, List.forall_mem_cons]
    rcases each item with ⟨yes, ran⟩ | ⟨no, e, ran⟩
    · rw [ran]
      exact ih.trans ⟨fun rest => ⟨yes, rest⟩, And.right⟩
    · rw [ran]
      exact ⟨nofun, fun h => absurd h.1 no⟩

private theorem bind_iff {α : Type} {r : Except String PUnit} {f : PUnit → Except String α}
    {b : α} {a : PUnit} : (r >>= f) = .ok b ↔ r = .ok a ∧ f a = .ok b := by
  cases r with
  | error _ => exact ⟨nofun, fun h => nomatch h.1⟩
  | ok u => exact ⟨fun h => ⟨rfl, h⟩, And.right⟩

/-- The typed value of one circuit input. -/
def Typed (ctx : EvalContext) (env : EvalEnv) (input : Input) : Prop :=
  ∃ v, (env.lookup input.name).bind (·.as input.ty) = some v ∧
    (mint_semantics_helper% canonical) ctx input.ty v = Bool.true

theorem circuit_iff {c : Circuit} {made : EvalEnv} : c.run ctx env = .ok made ↔
    c.validate (evaluationCapabilities ctx) = .ok () ∧
      uniqueNames (env.map Prod.fst) = Bool.true ∧
      (∀ item ∈ env, c.inputs.any (·.name == item.1) = Bool.true) ∧
      (∀ input ∈ c.inputs, Typed ctx env input) ∧
      runConstraints ctx env c.constraints = .ok () ∧
      (c.outputs.mapM fun out => do
        pure (out.name, Value.pack out.ty (← out.value.eval ctx env))) = .ok made := by
  have declared : (forIn env PUnit.unit fun item (_ : PUnit) => do
      if !(c.inputs.any (·.name == item.1)) then throw s!"undeclared input value '{item.1}'"
      pure (ForInStep.yield PUnit.unit)) = (.ok ⟨⟩ : Except String PUnit) ↔
        ∀ item ∈ env, c.inputs.any (·.name == item.1) = Bool.true := by
    refine forIn_iff fun item => ?_
    cases c.inputs.any (·.name == item.1)
    · exact .inr ⟨by simp, _, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  have typed : (forIn c.inputs PUnit.unit fun input (_ : PUnit) => do
      let some raw := env.lookup input.name | throw s!"missing input '{input.name}'"
      let some value := raw.as input.ty | throw s!"input type mismatch for '{input.name}'"
      if !(mint_semantics_helper% canonical) ctx input.ty value then
        throw s!"noncanonical input '{input.name}'"
      pure (ForInStep.yield PUnit.unit)) = (.ok ⟨⟩ : Except String PUnit) ↔
        ∀ input ∈ c.inputs, Typed ctx env input := by
    refine forIn_iff fun input => ?_
    unfold Typed
    cases env.lookup input.name with
    | none => exact .inr ⟨by simp, _, rfl⟩
    | some raw =>
      simp only [Option.bind_some]
      cases raw.as input.ty with
      | none => exact .inr ⟨by simp, _, rfl⟩
      | some value =>
        cases fine : (mint_semantics_helper% canonical) ctx input.ty value
        · refine .inr ⟨?_, _, by simp only [fine]; rfl⟩
          rintro ⟨v, eq, good⟩
          cases eq
          rw [fine] at good
          cases good
        · exact .inl ⟨⟨_, rfl, fine⟩, by simp only [fine]; rfl⟩
  unfold Circuit.run
  cases c.validate (evaluationCapabilities ctx) with
  | error _ => exact ⟨nofun, fun h => nomatch h.1⟩
  | ok _ =>
    cases uniqueNames (env.map Prod.fst) with
    | «false» => exact ⟨nofun, fun h => nomatch h.2.1⟩
    | «true» =>
      refine Iff.trans (bind_iff (a := ⟨⟩)) ?_
      refine Iff.trans (and_congr declared (Iff.trans (bind_iff (a := ⟨⟩)) (and_congr typed
        (bind_iff (a := ⟨⟩))))) ?_
      simp

/-! ### Inputs -/

/-- The wires carry every declared input of the environment. -/
def Supplied (ctx : EvalContext) (w : Witness) (inputs : List Input) (env : EvalEnv) : Prop :=
  ∀ input ∈ inputs, ∃ v, env.lookup input.name = some (Value.pack input.ty v) ∧
    Carries ctx w input.name input.visibility input.ty v

private theorem scalar_inj {a b : Nat} (one : a < Field.modulus) (two : b < Field.modulus)
    (same : scalar a = scalar b) : a = b := by
  have := congrArg Fin.val same
  rwa [scalar_no_wrap _ one, scalar_no_wrap _ two] at this

private theorem bytes_inj {a b : List Nat} (one : ∀ n ∈ a, n < 256) (two : ∀ n ∈ b, n < 256)
    (same : a.map scalar = b.map scalar) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | cases same
  | cons x a ih =>
    cases b with
    | nil => cases same
    | cons y b =>
      obtain ⟨hx, ha⟩ := List.forall_mem_cons.mp one
      obtain ⟨hy, hb⟩ := List.forall_mem_cons.mp two
      simp only [List.map_cons, List.cons.injEq] at same
      rw [scalar_inj (Nat.lt_trans hx (by decide)) (Nat.lt_trans hy (by decide)) same.1,
        ih ha hb same.2]

/-- The transcript of an input determines its typed value. -/
theorem carries_unique (modulus : ctx.modulus = Field.modulus) {name : String}
    {visibility : Visibility} {ty : Ty} (kind : hosted ty = Bool.true) {v u : ty.Denote}
    (a : Carries ctx w name visibility ty v) (b : Carries ctx w name visibility ty u) : v = u := by
  have same := a.wires.symm.trans b.wires
  have fa := a.admitted
  have fb := b.admitted
  unfold hosted at kind
  split at kind <;> try contradiction
  · simp only [Admitted, canonical_eq, modulus, decide_eq_true_eq] at fa fb
    simp only [encode, List.cons.injEq, and_true] at same
    exact scalar_inj fa fb same
  · simp only [encode, List.cons.injEq, and_true] at same
    cases v <;> cases u <;> first | rfl | exact absurd same (by decide)
  · simp only [Admitted, canonical_eq, modulus, Bool.and_eq_true, decide_eq_true_eq] at fa fb
    simp only [encode, List.cons.injEq, and_true] at same
    exact scalar_inj fa.2 fb.2 same
  · simp only [Admitted, canonical_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at fa fb
    have da : ValidDigest v := ⟨fa.1, fun n h => Nat.lt_succ_of_le (fa.2 n h)⟩
    have db : ValidDigest u := ⟨fb.1, fun n h => Nat.lt_succ_of_le (fb.2 n h)⟩
    cases visibility with
    | «private» => exact bytes_inj da.2 db.2 same
    | «public» =>
      simp only [encode, List.cons.injEq, and_true] at same
      have ra := (ConfidentialTokenMintSeedCompleteness.unpack da).2.2
      have rb := (ConfidentialTokenMintSeedCompleteness.unpack db).2.2
      rw [ra, rb]
      unfold high low at same
      rw [same.1, same.2]
  · obtain ⟨⟨a1, a2, _⟩, _⟩ := fa
    obtain ⟨⟨b1, b2, _⟩, _⟩ := fb
    simp only [encode, List.cons.injEq, and_true] at same
    exact Prod.ext (scalar_inj a1 b1 same.1) (scalar_inj a2 b2 same.2)

/-- Accepting rows determine a typed environment for the declared inputs. -/
theorem inputs_recover (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (all : ∀ step ∈ steps, Holds ctx hash w step)
    {inputs : List Input} {p : Piece} (compiled : compileInputs steps inputs = some p)
    (distinct : (inputs.map (·.name)).Nodup) :
    ∃ env : EvalEnv, env.map Prod.fst = inputs.map (·.name) ∧ Supplied ctx w inputs env := by
  induction inputs generalizing p with
  | nil => exact ⟨[], rfl, by simp [Supplied]⟩
  | cons input inputs ih =>
    obtain ⟨_, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨q, tail, _⟩ := Option.bind_eq_some_iff.mp compiled
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨env, names, supplied⟩ := ih tail distinct.2
    obtain ⟨v, carries, _⟩ := locateInput_sound (hash := hash) modulus defined located (.inl all)
    refine ⟨(input.name, Value.pack input.ty v) :: env, by simp [names],
      List.forall_mem_cons.mpr ⟨⟨v, List.lookup_cons_self, carries⟩, fun other inside => ?_⟩⟩
    obtain ⟨u, at_, carries⟩ := supplied other inside
    refine ⟨u, ?_, carries⟩
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr]
    · exact at_
    · exact fun eq => distinct.1 (eq ▸ List.mem_map_of_mem (f := (·.name)) inside)

theorem inputs_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) {inputs : List Input} {p : Piece}
    (compiled : compileInputs steps inputs = some p) (supplied : Supplied ctx w inputs env) :
    Bound ctx w p.binds env ∧ (∀ step ∈ p.rows, Holds ctx hash w step) ∧
      (∀ a ∈ p.bits, a.read w.native = zero ∨ a.read w.native = one) ∧
      p.binds.map Prod.fst = inputs.map (·.name) := by
  induction inputs generalizing p with
  | nil => cases compiled; exact ⟨nofun, by simp, by simp, rfl⟩
  | cons input inputs ih =>
    obtain ⟨_, kind, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨q, tail, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    have kind : hosted input.ty = Bool.true := by simpa [guard] using kind
    obtain ⟨⟨v, at_, carries⟩, others⟩ := List.forall_mem_cons.mp supplied
    obtain ⟨bound, rows, bits, names⟩ := ih tail others
    obtain ⟨u, again, is, fine⟩ :=
      locateInput_sound (hash := hash) modulus defined located (.inr ⟨v, carries⟩)
    cases carries_unique modulus kind again carries
    refine ⟨fun n ty rep found => ?_, List.forall_mem_append.mpr ⟨fine.rows, rows⟩,
      List.forall_mem_append.mpr ⟨fine.bits, bits⟩, by simp [names]⟩
    rw [List.lookup_cons] at found
    split at found
    · rename_i same
      cases found
      rw [beq_iff_eq.mp same]
      exact ⟨_, at_, is⟩
    · exact bound n ty rep found

/-! ### Constraints and outputs -/

theorem constraints_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (bound : Bound ctx w Γ env)
    {conditions : List (Expr .bool)} {p : Piece}
    (compiled : compileConstraints steps Γ conditions = some p)
    (tried : (∀ step ∈ steps, Holds ctx hash w step) ∨
      (Coordinates ctx ∧ runConstraints ctx env conditions = .ok ())) :
    runConstraints ctx env conditions = .ok () ∧ (∀ step ∈ p.rows, Holds ctx hash w step) ∧
      (∀ a ∈ p.bits, a.read w.native = zero ∨ a.read w.native = one) := by
  induction conditions generalizing p with
  | nil => cases compiled; exact ⟨rfl, by simp, by simp⟩
  | cons condition conditions ih =>
    obtain ⟨⟨rep, rows, bits⟩, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases rep <;> try contradiction
    rename_i a
    obtain ⟨_, asserted, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨q, tail, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    have asserted : instr (.assert a) ∈ steps := by simpa [guard] using asserted
    obtain ⟨v, value, is, fine⟩ := locate_sound (hash := hash) modulus defined located bound
      (tried.imp id fun ⟨law, ran⟩ => ⟨law, by
        unfold runConstraints at ran
        cases value : condition.eval ctx env with
        | error _ => simp [value] at ran
        | ok v => exact ⟨v, rfl⟩⟩)
    have yes : v = Bool.true := by
      rcases tried with all | ⟨_, ran⟩
      · have := all _ asserted
        change a.read w.native ≠ zero at this
        cases v with
        | «true» => rfl
        | «false» => exact absurd is this
      · rw [runConstraints, value] at ran
        cases v with
        | «true» => rfl
        | «false» => cases ran
    subst yes
    have step : runConstraints ctx env (condition :: conditions) =
        runConstraints ctx env conditions := by rw [runConstraints, value]
    obtain ⟨ran, others, more⟩ := ih tail (tried.imp id fun ⟨law, ran⟩ => ⟨law, step ▸ ran⟩)
    refine ⟨step.trans ran, List.forall_mem_cons.mpr ⟨?_, List.forall_mem_append.mpr
      ⟨fine.rows, others⟩⟩, List.forall_mem_cons.mpr ⟨.inr is,
      List.forall_mem_append.mpr ⟨fine.bits, more⟩⟩⟩
    change a.read w.native ≠ zero
    rw [show a.read w.native = one from is]
    exact zero_ne_one.symm

/-- The source values of the declared circuit outputs. -/
abbrev evaluated (ctx : EvalContext) (env : EvalEnv) (outs : List Output) :
    Except String EvalEnv :=
  outs.mapM fun out => do pure (out.name, Value.pack out.ty (← out.value.eval ctx env))

theorem outputs_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (bound : Bound ctx w Γ env)
    {outs : List Output} {p : Piece} (compiled : compileOutputs steps Γ outs = some p)
    (tried : (∀ step ∈ steps, Holds ctx hash w step) ∨
      (Coordinates ctx ∧ ∃ made, evaluated ctx env outs = .ok made)) :
    ∃ made, evaluated ctx env outs = .ok made ∧ made.map Prod.fst = p.binds.map Prod.fst ∧
      Bound ctx w p.binds made ∧ (∀ step ∈ p.rows, Holds ctx hash w step) ∧
      (∀ a ∈ p.bits, a.read w.native = zero ∨ a.read w.native = one) := by
  induction outs generalizing p with
  | nil => cases compiled; exact ⟨[], rfl, rfl, nofun, by simp, by simp⟩
  | cons out outs ih =>
    obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨q, tail, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    have split_ {made} (ran : evaluated ctx env (out :: outs) = .ok made) :
        ∃ v rest, out.value.eval ctx env = .ok v ∧ evaluated ctx env outs = .ok rest := by
      unfold evaluated at ran
      rw [List.mapM_cons] at ran
      cases value : out.value.eval ctx env with
      | error _ => rw [value] at ran; cases ran
      | ok v =>
        cases later : evaluated ctx env outs with
        | error _ => unfold evaluated at later; rw [value, later] at ran; cases ran
        | ok rest => exact ⟨v, rest, rfl, rfl⟩
    obtain ⟨v, value, is, fine⟩ := locate_sound (hash := hash) modulus defined located bound
      (tried.imp id fun ⟨law, _, ran⟩ => ⟨law, let ⟨v, _, value, _⟩ := split_ ran; ⟨v, value⟩⟩)
    obtain ⟨made, ran, names, found, rows, bits⟩ := ih tail
      (tried.imp id fun ⟨law, _, ran⟩ => ⟨law, let ⟨_, rest, _, ran⟩ := split_ ran; ⟨rest, ran⟩⟩)
    refine ⟨(out.name, Value.pack out.ty v) :: made, ?_, by simp [names], found.cons is,
      List.forall_mem_append.mpr ⟨fine.rows, rows⟩, List.forall_mem_append.mpr ⟨fine.bits, bits⟩⟩
    unfold evaluated at ran ⊢
    rw [List.mapM_cons, ran, value]
    rfl

/-! ### Returns -/

/-- The transcript fields of one returned value. -/
def returnFields : Value → List Scalar
  | .native n | .uint _ n => [scalar n]
  | .bool b => [bit b]
  | .bytes 32 bs => [scalar (high bs), scalar (low bs)]
  | .jubjubPoint x y => [scalar x, scalar y]
  | _ => []

/-- All fields that a call returns, in declaration order. -/
def returnTape (values : EvalEnv) : List Scalar := values.flatMap (returnFields ∘ Prod.snd)

/-- The source values of the declared returns. -/
abbrev returnValues (ctx : EvalContext) (env : EvalEnv) (outs : List Output) :
    Except String EvalEnv :=
  outs.mapM fun out => do
    let value ← out.value.eval ctx env
    if !(mint_semantics_helper% canonical) ctx out.ty value then
      throw s!"noncanonical entrypoint return '{out.name}'"
    pure (out.name, Value.pack out.ty value)

/-- The published operands hold the fields of a located value. -/
private theorem wires_return (defined : ∀ step ∈ steps, Defines ctx w step) {ty : Ty} {rep : Rep}
    {v : ty.Denote} (kind : hosted ty = Bool.true) (is : rep.Is ctx w ty v)
    {here : List Operand} {halves : List Step}
    (found : returnWires steps rep = some (here, halves)) :
    here.map (·.read w.native) = returnFields (Value.pack ty v) ∧
      ∀ step ∈ halves, Holds ctx hash w step := by
  cases rep <;> cases ty <;> simp only [Rep.Is] at is <;> try contradiction
  case field.native a =>
    cases found
    exact ⟨by simp [returnFields, Value.pack, ← is, scalar_val], by simp⟩
  case field.bool a =>
    cases found
    exact ⟨by simp [returnFields, Value.pack, is], by simp⟩
  case field.uint a _ =>
    cases found
    exact ⟨by simp [returnFields, Value.pack, ← is.1, scalar_val], by simp⟩
  case bytes.bytes hi lo n =>
    by_cases h : n = 32
    · subst h
      simp only at is
      cases found
      exact ⟨by simp [returnFields, Value.pack, is.2.1, is.2.2], by simp⟩
    · simp [h] at is
  case point.jubjubPoint p =>
    obtain ⟨⟨x, y⟩, split, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    obtain ⟨rfl, valid⟩ := is
    have first : w.native x = scalar (w.point p).1 :=
      defined _ (wires_mem split) (x, .native _) List.mem_cons_self
    have second : w.native y = scalar (w.point p).2 :=
      defined _ (wires_mem split) (y, .native _) (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨by simp [returnFields, Value.pack, Operand.read, first, second],
      List.forall_mem_singleton.mpr ⟨valid, ?_⟩⟩
    rw [first, second, scalar_no_wrap _ valid.1, scalar_no_wrap _ valid.2.1]

theorem returns_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (bound : Bound ctx w Γ env)
    {outs : List Output} {args : List Operand} {p : Piece}
    (compiled : compileReturns steps Γ outs = some (args, p))
    (tried : (∀ step ∈ steps, Holds ctx hash w step) ∨
      (Coordinates ctx ∧ ∃ values, returnValues ctx env outs = .ok values)) :
    ∃ values, returnValues ctx env outs = .ok values ∧
      args.map (·.read w.native) = returnTape values ∧ (∀ step ∈ p.rows, Holds ctx hash w step) ∧
      (∀ a ∈ p.bits, a.read w.native = zero ∨ a.read w.native = one) := by
  induction outs generalizing args p with
  | nil => cases compiled; exact ⟨[], rfl, rfl, by simp, by simp⟩
  | cons out outs ih =>
    obtain ⟨_, kind, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨f, located, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨⟨here, halves⟩, split, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    obtain ⟨⟨others, q⟩, tail, compiled⟩ := Option.bind_eq_some_iff.mp compiled
    cases compiled
    have kind : hosted out.ty = Bool.true := by simpa [guard] using kind
    have split_ {values} (ran : returnValues ctx env (out :: outs) = .ok values) :
        ∃ v rest, out.value.eval ctx env = .ok v ∧ returnValues ctx env outs = .ok rest := by
      unfold returnValues at ran
      rw [List.mapM_cons] at ran
      cases value : out.value.eval ctx env with
      | error _ => rw [value] at ran; cases ran
      | ok v =>
        cases later : returnValues ctx env outs with
        | error _ =>
          unfold returnValues at later
          rw [value, later] at ran
          cases good : (mint_semantics_helper% canonical) ctx out.ty v <;>
            simp [good, Bind.bind, Except.bind, pure, Except.pure] at ran
        | ok rest => exact ⟨v, rest, rfl, rfl⟩
    obtain ⟨v, value, is, fine⟩ := locate_sound (hash := hash) modulus defined located bound
      (tried.imp id fun ⟨law, _, ran⟩ => ⟨law, let ⟨v, _, value, _⟩ := split_ ran; ⟨v, value⟩⟩)
    obtain ⟨values, ran, same, rows, bits⟩ := ih tail
      (tried.imp id fun ⟨law, _, ran⟩ => ⟨law, let ⟨_, rest, _, ran⟩ := split_ ran; ⟨rest, ran⟩⟩)
    obtain ⟨fields, held⟩ := wires_return (hash := hash) defined kind is split
    refine ⟨(out.name, Value.pack out.ty v) :: values, ?_, ?_,
      List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨held, fine.rows⟩, rows⟩,
      List.forall_mem_append.mpr ⟨fine.bits, bits⟩⟩
    · unfold returnValues at ran ⊢
      rw [List.mapM_cons, ran, value]
      simp [is.canonical modulus, Bind.bind, Except.bind, pure, Except.pure]
    · unfold returnTape at same ⊢
      rw [List.map_append, fields, same, List.flatMap_cons]
      rfl

end OpenZeppelinPort.ConfidentialTokenNative
