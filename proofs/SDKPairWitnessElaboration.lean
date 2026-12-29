import proofs.SDKPairWitnessVerification
import Noctium.Verification.ScalarCircuit

/-! Recover the typed PairWitness source environment from the quoted declaration.
The input values follow the circuit's declared order. No input type, numeric
bound or relation between the request and reply is assumed. -/
namespace Noctium.SDKPairWitnessElaboration

open SDKPairWitnessVerification Verification.ScalarNormalization

/-- Use the names in the selected declaration, including its fresh provider slots. -/
def frame (expected amount flag answer okay : Value) : EvalEnv :=
  (subject.entry.circuit.inputs.map (·.name)).zip [expected, amount, flag, answer, okay]

private theorem circuit_success (ctx : EvalContext) (env out : EvalEnv)
    (before after : LedgerState) (ran : subject.entry.run ctx env before = .ok (out, after)) :
    ∃ values, TypedWitness.pairRelation.run ctx env = .ok values := by
  have disclosed : Disclosure.entrypoint subject.entry = .ok () := by with_unfolding_all rfl
  unfold Entrypoint.run at ran
  rw [disclosed] at ran
  cases checked : subject.entry.circuit.run ctx env with
  | ok values => exact ⟨values, checked⟩
  | error message => simp [checked, Bind.bind, Except.bind] at ran

private theorem input_types :
    ∀ i ∈ TypedWitness.pairRelation.inputs, Nonempty (ScalarType i.ty) := by
  intro i present
  simp only [TypedWitness.pairRelation, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact ⟨.uint 255⟩
  all_goals exact ⟨.native⟩

private def fits (name : String) (maximum : Nat) : Expr .bool :=
  let raw : Expr .native := .select (.bool Bool.true) (.ref name) (.native 0)
  .eq (.cast .native (.cast (.uint maximum) raw)) raw

private theorem bound (ctx : EvalContext) (env : EvalEnv) (name : String) (maximum n : Nat)
    (lookup : env.lookup name = some (.native n)) (field : n < ctx.modulus)
    (passed : (fits name maximum).eval ctx env = .ok Bool.true) : n ≤ maximum := by
  by_cases bad : n ≤ maximum
  · exact bad
  have positive : 0 < ctx.modulus := Nat.zero_lt_of_lt field
  have value : (Expr.select (.bool Bool.true) (.ref name) (.native 0)).eval ctx env = .ok n := by
    simp [Expr.eval, lookup, Value.as, canonical_eq, field, positive, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  have cast := eval_cast_scalar ctx env _ .native (.uint maximum) n value
  simp [Verification.ScalarNormalization.scalarCast, number, bad] at cast
  unfold fits at passed
  simp [Expr.eval, cast, Bind.bind, Except.bind, Ty.isBytes, Ty.isJubjub, Ty.isForeign] at passed

private theorem head_passed {ctx : EvalContext} {env : EvalEnv}
    {head : Expr .bool} {tail : List (Expr .bool)}
    (success : runConstraints ctx env (head :: tail) = .ok ()) :
    head.eval ctx env = .ok Bool.true ∧ runConstraints ctx env tail = .ok () := by
  cases checked : head.eval ctx env with
  | error message => simp [runConstraints, checked] at success
  | ok value => cases value <;> simp_all [runConstraints]

private theorem bit (n : Nat) (bound : n ≤ 1) : ∃ b : _root_.Bool, b.toNat = n := by
  cases n with
  | zero => exact ⟨Bool.false, rfl⟩
  | succ n =>
    have h : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ bound)
    exact ⟨Bool.true, by rw [h]; rfl⟩

/-- The checked circuit admits only a UInt8 and two canonically encoded pairs.
The four narrowing constraints are taken from the real elaborated circuit. -/
theorem recover (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (e a b c d : Value) (out : EvalEnv)
    (ran : TypedWitness.pairRelation.run ctx (frame e a b c d) = .ok out) :
    ∃ r : Request, frame e a b c d = r.env := by
  obtain ⟨_, inputs⟩ := canonicalInputs_of_run ctx _ _ _ modulus input_types ran
  obtain ⟨x, ex, hx⟩ := inputs.complete
    {name := "expected", ty := .uint 255, visibility := .public} (by exact .head _)
  obtain ⟨p, ap, hp⟩ := inputs.complete
    {name := "request.amount", ty := .native, visibility := .private} (by exact .tail _ (.head _))
  obtain ⟨q, bq, hq⟩ := inputs.complete
    {name := "request.okay", ty := .native, visibility := .private} (by exact .tail _ (.tail _ (.head _)))
  obtain ⟨u, cu, hu⟩ := inputs.complete
    {name := "$helper7", ty := .native, visibility := .private} (by exact .tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨v, dv, hv⟩ := inputs.complete
    {name := "$helper8", ty := .native, visibility := .private}
      (by exact .tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have success := (circuit_run_steps ctx _ _ _ ran).1
  change runConstraints ctx _ (fits "request.amount" 255 :: fits "request.okay" 1 ::
    fits "$helper7" 255 :: fits "$helper8" 1 :: TypedWitness.pairRelation.constraints.drop 4) = _ at success
  obtain ⟨first, rest⟩ := head_passed success
  obtain ⟨second, rest⟩ := head_passed rest
  obtain ⟨third, rest⟩ := head_passed rest
  obtain ⟨fourth, _⟩ := head_passed rest
  change x < Field.modulus ∧ _ ∧ x ≤ 255 at hx
  have pBound := bound ctx _ _ 255 p ap (modulus.symm ▸ hp.1) first
  have uBound := bound ctx _ _ 255 u cu (modulus.symm ▸ hu.1) third
  obtain ⟨flag, hflag⟩ := bit q (bound ctx _ _ 1 q bq (modulus.symm ▸ hq.1) second)
  obtain ⟨okay, hokay⟩ := bit v (bound ctx _ _ 1 v dv (modulus.symm ▸ hv.1) fourth)
  refine ⟨⟨⟨x, Nat.lt_succ_of_le hx.2.2⟩, ⟨⟨p, Nat.lt_succ_of_le pBound⟩, flag⟩,
    ⟨⟨u, Nat.lt_succ_of_le uBound⟩, okay⟩⟩, ?_⟩
  change some e = some (.uint 255 x : Value) at ex
  change some a = some (.native p : Value) at ap
  change some b = some (.native q : Value) at bq
  change some c = some (.native u : Value) at cu
  change some d = some (.native v : Value) at dv
  rw [Option.some.inj ex, Option.some.inj ap, Option.some.inj bq, Option.some.inj cu,
    Option.some.inj dv, ← hflag, ← hokay]
  rfl

theorem env_injective (left right : Request) (same : left.env = right.env) : left = right := by
  rcases left with ⟨x, ⟨a, b⟩, ⟨c, d⟩⟩
  rcases right with ⟨y, ⟨p, q⟩, ⟨u, v⟩⟩
  simp [Request.env] at same
  have bit_inj (l r : _root_.Bool) (h : l.toNat = r.toNat) : l = r := by
    cases l <;> cases r <;> simp_all
  obtain ⟨xEq, aEq, bEq, cEq, dEq⟩ := same
  rw [Fin.ext xEq, Fin.ext aEq, bit_inj _ _ bEq, Fin.ext cEq, bit_inj _ _ dEq]

/-- Every success in declared order has exactly one typed explanation. Conversely,
a matching reply and true flag suffice for the disclosed pair and single write. -/
theorem run_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (e a b c d : Value) (old : Fin 256) (out : EvalEnv) (after : LedgerState) :
    subject.entry.run ctx (frame e a b c d) (ledger old) = .ok (out, after) ↔
      ∃ r : Request, frame e a b c d = r.env ∧ r.valid ∧ out = result r.expected ∧
        after = ledger r.expected ∧ ∀ s : Request, frame e a b c d = s.env → s = r := by
  constructor
  · intro success
    obtain ⟨_, circuit⟩ := circuit_success _ _ _ _ _ success
    obtain ⟨r, same⟩ := recover ctx modulus _ _ _ _ _ _ circuit
    rw [same, accepted ctx modulus] at success
    exact ⟨r, same, success.1, success.2.1, success.2.2, fun _ other =>
      env_injective _ _ (other.symm.trans same)⟩
  · rintro ⟨r, same, valid, returned, written, _⟩
    rw [same, accepted ctx modulus]
    exact ⟨valid, returned, written⟩

theorem admission_of_success (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (e a b c d : Value) (old : Fin 256) (out : EvalEnv) (after : LedgerState)
    (success : subject.entry.run ctx (frame e a b c d) (ledger old) = .ok (out, after)) :
    precondition ctx (frame e a b c d) (ledger old) ∧
    enabled ctx (frame e a b c d) (ledger old) := by
  obtain ⟨r, same, valid, _⟩ := (run_iff ctx modulus _ _ _ _ _ _ _ _).mp success
  exact ⟨⟨modulus, r, same⟩, r, same, valid⟩

end Noctium.SDKPairWitnessElaboration
