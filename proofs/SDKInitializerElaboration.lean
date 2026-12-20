import proofs.SDKInitializerVerification
import proofs.SDKInitializerRelation

/-! Evaluate the generated scalar initializers on arbitrary source bindings.
Source references use first-match lookup. The host argument list has a
separate singleton requirement. -/
namespace Noctium.SDKInitializerElaboration

open Lean Verification SDKInitializerRelation
open SDKInitializerVerification (declared evaluate accepted)
open SDKConstructorInspectVerification (ledger)

private def writeCell (ctx : EvalContext) (env : EvalEnv) (before : LedgerState)
    (item : ConstructorInitializer) : Except String LedgerState := do
  let .scalar (ty := ty) expression := item.value | throw "expected scalar initializer"
  let value ← expression.eval ctx env
  pure {before with cells := (item.state, Value.pack ty value) :: before.cells}

def run (ctx : EvalContext) (env : EvalEnv) : Except String LedgerState := do
  let some ctor := ConstructorPreflight.constructor | throw "missing constructor"
  ctor.initializers.foldlM (writeCell ctx env) {}

def frame (v : Value) : EvalEnv :=
  ((ConstructorPreflight.constructor.toList.flatMap (·.parameters)).map (·.name)).zip [v]

def Binds (env : EvalEnv) (n : Fin 65536) : Prop :=
  env.lookup "seedValue" = some (.uint 65535 n.val)

private theorem depends (ctx : EvalContext) (env other : EvalEnv)
    (same : env.lookup "seedValue" = other.lookup "seedValue") :
    run ctx env = run ctx other := by
  obtain ⟨_, _, span, pinned⟩ := declared
  unfold run
  rw [pinned]
  with_unfolding_all
    simp! [Expr.eval, List.foldlM, same, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem recover (ctx : EvalContext) (env : EvalEnv) (after : LedgerState)
    (success : run ctx env = .ok after) :
    ∃ seed : Nat, env.lookup "seedValue" = some (.uint 65535 seed) := by
  obtain ⟨_, _, span, pinned⟩ := declared
  unfold run at success
  rw [pinned] at success
  have bad (h : (env.lookup "seedValue").bind (Value.as (.uint 65535)) = none) : False := by
    cases lookup : env.lookup "seedValue" with
    | none =>
      with_unfolding_all
        simp! [Expr.eval, List.foldlM, lookup, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
      contradiction
    | some v =>
      rw [lookup] at h
      change v.as (.uint 65535) = none at h
      with_unfolding_all
        simp! [Expr.eval, List.foldlM, lookup, h, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
      contradiction
  cases lookup : env.lookup "seedValue" with
  | none => exact False.elim (bad (by rw [lookup]; rfl))
  | some v =>
    rw [lookup] at bad
    change v.as (.uint 65535) ≠ none at bad
    cases v <;> simp [Value.as] at bad
    subst_vars
    exact ⟨_, rfl⟩

private theorem normalized (ctx : EvalContext) (env : EvalEnv) (seed : Nat)
    (same : env.lookup "seedValue" = some (.uint 65535 seed)) :
    run ctx env = evaluate ctx seed := by
  rw [depends ctx env (frame (.uint 65535 seed)) same]
  rfl

/-- A successful fold fixes both writes and uniquely determines the seed
selected by the generated disclosure reference. -/
theorem run_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (env : EvalEnv) (after : LedgerState) :
    run ctx env = .ok after ↔
      ∃ n : Fin 65536, Binds env n ∧ after = ledger n Bool.false ∧
        ∀ m, Binds env m → m = n := by
  constructor
  · intro success
    obtain ⟨seed, lookup⟩ := recover ctx env after success
    rw [normalized ctx env seed lookup, accepted ctx modulus] at success
    obtain ⟨n, rfl, written⟩ := success
    refine ⟨n, lookup, written, ?_⟩
    intro m other
    apply Fin.ext
    simpa using other.symm.trans lookup
  · rintro ⟨n, lookup, rfl, _⟩
    rw [normalized ctx env n.val lookup, accepted ctx modulus]
    exact ⟨n, rfl, rfl⟩

theorem rejection_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (env : EvalEnv) :
    (∃ message, run ctx env = .error message) ↔ ¬ ∃ n, Binds env n := by
  constructor
  · rintro ⟨message, failed⟩ ⟨n, lookup⟩
    have success := (accepted ctx modulus n.val (ledger n Bool.false)).mpr ⟨n, rfl, rfl⟩
    rw [normalized ctx env n.val lookup, success] at failed
    contradiction
  · intro refused
    cases ran : run ctx env with
    | error message => exact ⟨message, rfl⟩
    | ok after =>
      obtain ⟨n, lookup, _⟩ := (run_iff ctx modulus env after).mp ran
      exact False.elim (refused ⟨n, lookup⟩)

theorem frame_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (v : Value) (after : LedgerState) :
    run ctx (frame v) = .ok after ↔
      ∃ n : Fin 65536, v = .uint 65535 n.val ∧ after = ledger n Bool.false := by
  constructor
  · intro success
    obtain ⟨n, bind, written, _⟩ := (run_iff ctx modulus _ _).mp success
    exact ⟨n, Option.some.inj bind, written⟩
  · rintro ⟨n, rfl, rfl⟩
    rw [normalized ctx _ n.val rfl, accepted ctx modulus]
    exact ⟨n, rfl, rfl⟩

theorem shadowing (ctx : EvalContext) (v : Value) (tail : EvalEnv) :
    run ctx (("seedValue", v) :: tail) = run ctx (frame v) :=
  depends ctx _ _ rfl

theorem unrelated (ctx : EvalContext) (key : String) (other : key ≠ "seedValue")
    (v : Value) (env : EvalEnv) :
    run ctx ((key, v) :: env) = run ctx env := by
  apply depends
  simp [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm other)]

theorem missing (ctx : EvalContext) (env : EvalEnv) (noSeed : env.lookup "seedValue" = none) :
    run ctx env = .error "missing value 'seedValue'" := by
  rw [depends ctx env [] noSeed]
  with_unfolding_all rfl

/-- A checked host plan on the selected canonical argument agrees with the
entire source ledger. No unrelated or shadowed bindings enter the host map. -/
theorem host_iff (raw : Json) (ok : checked raw = Bool.true)
    (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (env : EvalEnv) (after : LedgerState) (host : NativeState.Machine) :
    (run ctx env = .ok after ∧
      ∃ n, Binds env n ∧ initializeState raw (arguments n.val) = some host) ↔
    ∃ n, Binds env n ∧ after = ledger n Bool.false ∧ host = slots n := by
  have initializes (n : Fin 65536) :
      initializeState raw (arguments n.val) = some (slots n) :=
    (initialize_iff raw ok _ _).mpr ⟨n, rfl, rfl⟩
  constructor
  · rintro ⟨ran, n, bind, init⟩
    obtain ⟨m, _, written, unique⟩ := (run_iff ctx modulus env after).mp ran
    have same := unique n bind
    subst m
    exact ⟨n, bind, written, Option.some.inj (init.symm.trans (initializes n))⟩
  · rintro ⟨n, bind, rfl, rfl⟩
    refine ⟨?_, n, bind, initializes n⟩
    rw [normalized ctx env n.val bind, accepted ctx modulus]
    exact ⟨n, rfl, rfl⟩

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``run_iff, ``rejection_iff, ``frame_iff, ``shadowing, ``unrelated, ``missing,
      ``host_iff] do
    let .thmInfo info ← getConstInfo root | throwError "expected a theorem {root}"
    let axioms ← Lean.collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

    let proposition ← Elab.Command.liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    rows := rows.push (Json.mkObj [("declaration", toJson root.toString),
      ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr rows)]).compress

end Noctium.SDKInitializerElaboration
