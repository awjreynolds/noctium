import proofs.SDKConstructorInspectPolicy
import Noctium.Verification.SourceEffects

namespace Noctium.SDKConstructorInspectVerification

open Verification

theorem source_layout :
    subject.contract.name = "ConstructorPreflight" ∧ subject.entry.name = "inspect" ∧
    subject.contract.state.map (fun s => (s.name, s.kind, s.sealed)) =
      [("initialAmount", .cell (.uint 65535), Bool.true), ("spent", .cell .bool, Bool.false)] ∧
    subject.entry.circuit = constructorPreflightInputs ∧
    subject.entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
      [("allowCall", .bool, .«public»)] ∧
    subject.entry.callInputs = [] ∧ subject.entry.circuit.outputs = [] ∧
    subject.entry.returns.map (fun o => (o.name, o.ty)) = [("amountResult", .uint 65535)] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bound (n : Fin 65536) : n.val ≤ 65535 := Nat.le_of_lt_succ n.isLt
private theorem below (n : Fin 65536) : n.val < Field.modulus :=
  Nat.lt_trans n.isLt (by decide)

/-- Relate the initial subfamily to the two declared initializer expressions.
This evaluates their values only. It does not establish a deployment. -/
theorem initialized_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (s : LedgerState) :
    initial s ↔ ∃ (seed : Fin 65536) (amount : Expr (.uint 65535)) (spent : Expr .bool),
      subject.contract.constructor = some {
        parameters := [⟨"seedValue", .scalar (.uint 65535)⟩]
        initializers := [⟨"initialAmount", .scalar (.uint 65535), .scalar amount⟩,
                         ⟨"spent", .scalar .bool, .scalar spent⟩] } ∧
      let env : EvalEnv := [("seedValue", .uint 65535 seed.val)]
      amount.eval ctx env = .ok seed.val ∧ spent.eval ctx env = .ok Bool.false ∧
        s = ledger seed Bool.false := by
  constructor
  · rintro ⟨seed, rfl⟩
    refine ⟨seed, _, _, rfl, ?_, ?_, rfl⟩
    simp [Expr.eval, Value.as, canonical_eq, modulus, bound, below,
      show 65535 ≤ ScalarPolicy.maxUint by decide]
    rfl
    simp [Expr.eval]
  · rintro ⟨seed, _, _, _, _, _, eq⟩
    exact ⟨seed, eq⟩

private theorem disclosed : Disclosure.entrypoint subject.entry = .ok () := by
  with_unfolding_all rfl

private theorem circuit_result (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (allow : _root_.Bool) :
    subject.entry.circuit.run ctx (inputs allow) =
      if allow then .ok [] else .error "circuit constraint failed" := by
  have checked : subject.entry.circuit.validate (evaluationCapabilities ctx) = .ok () := by
    unfold evaluationCapabilities
    rw [modulus]
    with_unfolding_all rfl
  unfold Circuit.run
  rw [checked]
  cases allow <;> with_unfolding_all rfl

/-- False permission fails the public assertion before the state guard.
On an allowed call the spent guard protects the single write and return. -/
theorem inspect_result (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool) :
    subject.entry.run ctx (inputs allow) (ledger amount spent) =
      if allow then
        if spent then .error "state transition guard failed"
        else .ok (result amount, ledger amount Bool.true)
      else .error "circuit constraint failed" := by
  unfold Entrypoint.run
  rw [disclosed, circuit_result ctx modulus]
  cases allow
  · rfl
  · have doneEffects (context : EvalContext) (env : EvalEnv) (state : LedgerState) :
        runEffectsWithEnv context [] env state = .ok (env, state) := rfl
    cases spent <;> with_unfolding_all
      simp! [subject, Subject.entry, ConstructorPreflight, inputs, result, ledger, LedgerState.resetCallEffects,
        runEffectsWithGuardsAndEnv, SourceEffects.runEffectsWithEnv_cons_step,
        doneEffects, runEffectWithEnv, Entrypoint.evalReturns, updateAssoc,
        Expr.eval, Value.as, Value.pack, canonical_eq, List.lookup, modulus,
        show 65535 ≤ ScalarPolicy.maxUint by decide, bound, below,
        Nat.not_le.mpr (below amount), Nat.not_lt.mpr (bound amount),
        Except.pure, Except.bind, Bind.bind, Pure.pure]
      <;> rfl

theorem accepted (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool)
    (out : EvalEnv) (after : LedgerState) :
    subject.entry.run ctx (inputs allow) (ledger amount spent) = .ok (out, after) ↔
      allow = Bool.true ∧ spent = Bool.false ∧ out = result amount ∧ after = ledger amount Bool.true := by
  rw [inspect_result ctx modulus]
  cases allow <;> cases spent <;> simp [eq_comm]

theorem no_repeat (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool)
    (out : EvalEnv) (after : LedgerState)
    (success : subject.entry.run ctx (inputs allow) (ledger amount spent) = .ok (out, after)) :
    subject.entry.run ctx (inputs Bool.true) after = .error "state transition guard failed" := by
  obtain ⟨_, _, _, rfl⟩ := (accepted ctx modulus allow amount spent out after).mp success
  exact inspect_result ctx modulus Bool.true amount Bool.true

theorem functional : FunctionalObligation policy := by
  change Correctness subject
  constructor
  · intro before initialized
    obtain ⟨seed, rfl⟩ := (show initial before from initialized)
    exact ⟨seed, Bool.false, rfl⟩
  · intro ctx env before out after inv pre success
    obtain ⟨amount, spent, rfl⟩ := (show invariant before from inv)
    obtain ⟨modulus, allow, rfl⟩ := (show precondition ctx env (ledger amount spent) from pre)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (accepted ctx modulus allow amount spent out after).mp success
    exact ⟨⟨rfl, amount, rfl, rfl, rfl⟩, amount, Bool.true, rfl⟩
  · intro ctx env before _ pre active
    obtain ⟨rfl, amount, rfl⟩ := (show enabled ctx env before from active)
    exact ⟨_, _, (accepted ctx pre.1 Bool.true amount Bool.false _ _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
  · let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
    exact ⟨ctx, inputs Bool.true, ledger 65535 Bool.false, ⟨65535, rfl⟩,
      ⟨rfl, Bool.true, rfl⟩, rfl, 65535, rfl⟩

private theorem publicInputs (allow : _root_.Bool) :
    subject.publicInputs (inputs allow) = [("allowCall", some (.bool allow))] := rfl

theorem privacy : PrivacyObligation policy := by
  intro left right admissibleL admissibleR equal _ _
  rcases left with ⟨ctx, envL, before⟩
  rcases right with ⟨ctxR, envR, beforeR⟩
  change ctx = ctxR ∧ before = beforeR ∧
    subject.publicInputs envL = subject.publicInputs envR at equal
  obtain ⟨rfl, rfl, publicEq⟩ := equal
  obtain ⟨_, _, left, rfl⟩ := (show invariant before ∧ precondition ctx envL before from admissibleL)
  obtain ⟨_, _, right, rfl⟩ := (show invariant before ∧ precondition ctx envR before from admissibleR)
  have same : left = right := by simpa [publicInputs] using publicEq
  subst right
  rfl

#noctium_register_functional functional for policy
#noctium_register_privacy privacy for policy

end Noctium.SDKConstructorInspectVerification
