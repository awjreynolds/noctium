import proofs.SDKScalarVerification
import Noctium.Witness.Semantics
import Noctium.Witness.StageErasure

/-! A translation check for the two actual helper bodies of ScalarWitness.
The source side expands straight-line byte bindings, callbacks, equality
assertions and private stages into a symbolic schedule. Each reply varies
independently. Success projects the complete schedule, including both stages.
Failure here means absence of a successful result. No claim about provider
errors, failure traces, committing private writes or general helper lowering.
The target is the quoted circuit attached to the real contract entrypoint. -/
namespace Noctium.SDKScalarElaboration

open Helpers SDKScalarVerification

inductive ByteExpr where
  | expected | seed | one
  | reply (index : Fin 5)
  deriving BEq, Repr

inductive Step where
  | ask (path : List DeclarationId) (site name : String) (arguments : List ByteExpr)
  | check (left right : ByteExpr)
  | stage (capability key : String) (value : ByteExpr)
  | evaluate (value : ByteExpr)
  deriving BEq, Repr

abbrev Schedule := List Step × ByteExpr
private abbrev Bindings := List (String × ByteExpr)

private def atom (env : Bindings) : Term → Option ByteExpr
  | .ref name => env.lookup name
  | .uint 255 1 => some .one
  | _ => none

private def expression (path : List DeclarationId) (env : Bindings) (steps : List Step) :
    Term → Option Schedule
  | .witnessCall site name args => do
    let i := steps.countP fun s => match s with | .ask .. => Bool.true | _ => Bool.false
    if h : i < 5 then
      return (steps ++ [.ask path site name (← args.mapM (atom env))], .reply ⟨i, h⟩)
    else none
  | term => do return (steps, ← atom env term)

/-- Only one unary, nonrecursive helper is in scope. Its environment is
fresh on each invocation. The caller resumes with its original bindings. -/
private def expand (helper : Declaration) : Nat → List DeclarationId → Bindings →
    List Step → List Statement → Option Schedule
  | 0, _, _, _, _ => none
  | fuel + 1, path, env, steps, body => do
    match body with
    | [.return (some term)] => expression path env steps term
    | .stage cap key (.scalar (.uint 255)) term :: rest =>
      expand helper fuel path env (steps ++ [.stage cap key (← atom env term)]) rest
    | .evaluate term :: rest =>
      expand helper fuel path env (steps ++ [.evaluate (← atom env term)]) rest
    | .assert (.eq left right) :: rest =>
      expand helper fuel path env (steps ++ [.check (← atom env left) (← atom env right)]) rest
    | .bind name (.scalar (.uint 255)) term :: rest =>
      let (trace, value) ← match term with
        | .call fn [arg] => do
          guard (path.length == 1 && fn == helper.name)
          let [parameter] := helper.parameters | none
          expand helper fuel (path ++ [helper.id]) [(parameter.name, ← atom env arg)] steps helper.body
        | _ => expression path env steps term
      expand helper fuel path ((name, value) :: env) trace rest
    | _ => none

/-- Project the executable statements. The fixed signature and input
visibility are checked separately against the concrete source below. -/
def extract (p : Program) : Option Schedule := do
  let [helper, claim] := p.declarations | none
  let [spec] := p.exports | none
  guard (spec.name == "scalar" && spec.target == claim.id && claim.name == "claim")
  let [x, seed] := claim.parameters | none
  expand helper 12 [claim.id] [(x.name, .expected), (seed.name, .seed)] [] claim.body

private def claimPath : List DeclarationId := [⟨0, 1⟩]
private def fetchPath : List DeclarationId := claimPath ++ [⟨0, 0⟩]

def schedule : Schedule := ([
  .stage "private" "cache/last" .one,
  .ask claimPath "read-after-stage" "cache" [],
  .check (.reply 0) .one,
  .ask fetchPath "read-cache" "cache" [],
  .check (.reply 1) .one,
  .ask fetchPath "fetch-value" "lookup" [.seed],
  .ask fetchPath "read-cache" "cache" [],
  .check (.reply 3) .one,
  .ask fetchPath "fetch-value" "lookup" [.seed],
  .check (.reply 2) .expected,
  .check (.reply 4) .expected,
  .stage "private" "cache/last" (.reply 4)], .expected)

theorem expanded : extract TypedWitness.scalarProgram = some schedule := by
  with_unfolding_all rfl

def erase : Step → Step
  | .stage _ _ value => .evaluate value
  | other => other

/-- The production erasure retains the expressions in place and leaves
both calls to fetch, their arguments and the assertion sequence intact. -/
theorem erased :
    extract (Witness.eraseProgram TypedWitness.scalarProgram) =
      some (schedule.1.map erase, schedule.2) := by
  change extract {TypedWitness.scalarProgram with
    declarations := (Witness.eraseProgram TypedWitness.scalarProgram).declarations} = _
  rw [Witness.Semantics.eraseProgram_uses_eraseStages]
  simp only [TypedWitness.scalarProgram, List.map_cons, List.map_nil, Witness.eraseStages]
  with_unfolding_all rfl

theorem arguments :
    TypedWitness.scalarProgram.exports.map (fun e => e.inputs) =
      [subject.entry.circuit.inputs.take 2] ∧
    TypedWitness.scalarProgram.declarations.map (fun d =>
      (d.name, d.parameters.map (fun p => (p.name, p.ty)), d.result)) =
      [("fetch", [("seed", .uint 255)], .scalar (.uint 255)),
       ("claim", [("expected", .uint 255), ("seed", .uint 255)], .scalar (.uint 255))] := by
  constructor <;> with_unfolding_all rfl

theorem providers :
    TypedWitness.scalarProgram.witnesses.map (fun w =>
      (w.name, w.operation, w.capability, w.privateKey,
        w.parameters.map (fun p => (p.name, p.type)), w.result)) =
      [("lookup", "noctium.lookup.v1", "lookup", none,
         [("seed", .scalar (.uint 255))], .scalar (.uint 255)),
       ("cache", "private_state.read.v1", "private", some "cache/last",
         [], .scalar (.uint 255))] := by rfl

def ByteExpr.value (r : Request) : ByteExpr → Fin 256
  | .expected => r.expected
  | .seed => r.seed
  | .one => 1
  | .reply i => [r.staged, r.firstRead, r.firstLookup, r.secondRead, r.secondLookup][i]

def passes (r : Request) : Step → _root_.Bool
  | .check a b => a.value r == b.value r
  | _ => Bool.true

abbrev Writes := List (String × String × Fin 256)

def run (p : Program) (r : Request) : Option (Fin 256 × Writes) := do
  let (steps, result) ← extract p
  guard (steps.all (passes r))
  return (result.value r, steps.filterMap fun step => match step with
    | .stage cap key expr => some (cap, key, expr.value r)
    | _ => none)

def writes (n : Fin 256) : Writes :=
  [("private", "cache/last", 1), ("private", "cache/last", n)]

theorem source_iff (r : Request) (n : Fin 256) (journal : Writes) :
    run TypedWitness.scalarProgram r = some (n, journal) ↔
      r.valid ∧ n = r.expected ∧ journal = writes r.expected := by
  unfold run
  rw [expanded]
  have checks : schedule.1.all (passes r) = Bool.true ↔ r.valid := by
    simp [schedule, passes, ByteExpr.value]
    rfl
  by_cases valid : r.valid
  · have last : r.secondLookup = r.expected := valid.2.2.2.2
    simp only [Bind.bind, Option.bind, guard, checks, valid, ↓reduceIte, true_and]
    change some (r.expected, writes r.secondLookup) = some (n, journal) ↔ _
    rw [last]
    simp [eq_comm]
  · simp only [Bind.bind, Option.bind, guard, checks, valid, ↓reduceIte, false_and]
    simp [failure]

theorem preservation (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) (out : EvalEnv) (after : LedgerState) :
    subject.entry.run ctx r.env (ledger old) = .ok (out, after) ↔
      ∃ n, run TypedWitness.scalarProgram r = some (n, writes n) ∧
        out = [("result", .uint 255 n.val)] ∧ after = ledger n := by
  rw [accepted ctx modulus]
  simp only [source_iff]
  constructor
  · rintro ⟨valid, result, state⟩
    exact ⟨_, ⟨valid, rfl, rfl⟩, result, state⟩
  · rintro ⟨_, ⟨valid, rfl, _⟩, result, state⟩
    exact ⟨valid, result, state⟩

theorem refused (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) :
    run TypedWitness.scalarProgram r = none ↔
      ¬ ∃ out after, subject.entry.run ctx r.env (ledger old) = .ok (out, after) := by
  constructor
  · rintro failed ⟨out, after, success⟩
    obtain ⟨_, source, _⟩ := (preservation ctx modulus r old out after).mp success
    rw [failed] at source
    contradiction
  · intro rejected
    cases h : run TypedWitness.scalarProgram r with
    | none => rfl
    | some pair =>
      obtain ⟨n, journal⟩ := pair
      obtain ⟨valid, _⟩ := (source_iff r n journal).mp h
      exact False.elim (rejected ⟨_, _, (accepted ctx modulus r old _ _).mpr ⟨valid, rfl, rfl⟩⟩)

theorem erased_iff (r : Request) (n : Fin 256) (journal : Writes) :
    run (Witness.eraseProgram TypedWitness.scalarProgram) r = some (n, journal) ↔
      run TypedWitness.scalarProgram r = some (n, writes n) ∧ journal = [] := by
  rw [source_iff]
  unfold run
  rw [erased]
  have checks : (schedule.1.map erase).all (passes r) = Bool.true ↔ r.valid := by
    simp [schedule, erase, passes, ByteExpr.value]
    rfl
  by_cases valid : r.valid
  · simp only [Bind.bind, Option.bind, guard, checks, valid, ↓reduceIte, true_and]
    change some (r.expected, ([] : Writes)) = some (n, journal) ↔ _
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨⟨rfl, _⟩, rfl⟩
      exact ⟨rfl, rfl⟩
  · simp only [Bind.bind, Option.bind, guard, checks, valid, ↓reduceIte, false_and]
    simp [failure]

end Noctium.SDKScalarElaboration
