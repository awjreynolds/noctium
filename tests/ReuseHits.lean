import Noctium.Verification.ReuseShipped

/-! A cache hit the compiler takes, with later rows after it. -/
namespace ReuseHitsTests

open Lean Noctium.Backend Noctium.Verification Zkir
open Noctium (Ty Expr Circuit)
open ReuseSemantics ReuseCache ReuseCode ReuseTrace ReuseExact ReuseFingerprint ReuseProgram
  ReuseLowering ReuseCompiled ReuseShipped

/-- One comparison, asserted twice. -/
private def pair : Expr .bool := .eq (ty := .native) (.ref "a") (.ref "b")

private def twice : Circuit := {
  name := "twice", outputs := [], constraints := [pair, pair]
  inputs := [{name := "a", ty := .native, visibility := .private},
    {name := "b", ty := .native, visibility := .private}]}

private def operand (state : LowerState) (name : String) : String :=
  (state.aliases.lookup name).getD ("%input_" ++ name)

private def key (state : LowerState) : Zkir.ExpressionKey :=
  ("test_eq", [operand state "a", operand state "b"], none)

private def row (state : LowerState) (out : String) : Json :=
  instruction "test_eq" [("a", toJson (operand state "a")), ("b", toJson (operand state "b")),
    ("output", toJson out)]

private theorem pair_run (state : LowerState) :
    (lowerExpr pair).run state = (cachedRow (key state) (row state)).run state := by
  simp only [pair, lowerExpr]
  rfl

private theorem pair_after (state : LowerState) :
    ((lowerExpr pair).run state).2.aliases = state.aliases ∧
      ((lowerExpr pair).run state).2.expressions.lookup (key state) =
        some ((lowerExpr pair).run state).1 := by
  rw [pair_run]
  cases hit : state.expressions.lookup (key state) with
  | some out => simp [cachedRow_hit hit, hit]
  | none => simp [cachedRow_miss hit]

/-- Up to the second comparison, and from there to the end. -/
private def before : StateM LowerState Unit := do
  lowerCircuitInputs twice.inputs
  let value ← lowerExpr pair
  emit "assert" [("cond", toJson value)]

private def rest : StateM LowerState Unit := do
  let value ← lowerExpr pair
  emit "assert" [("cond", toJson value)]
  emit "output" [("vals", toJson ([] : List String))]

private theorem twice_split : lowerBody twice = before >>= fun _ => rest := by
  simp [lowerBody, before, rest, twice, lowerConstraints, lowerReturnFields,
    lowerReturnFieldsFrom]

private abbrev here : LowerState := (before.run {}).2
private abbrev final : LowerState := ((lowerBody twice).run {}).2

private theorem final_eq : final = (rest.run here).2 := by
  simp only [final, twice_split]
  rfl

private theorem here_hit : ∃ out, here.expressions.lookup (key here) = some out := by
  let start := ((lowerCircuitInputs twice.inputs).run {}).2
  obtain ⟨same, hit⟩ := pair_after start
  have aliases : here.aliases = start.aliases := same
  refine ⟨((lowerExpr pair).run start).1, ?_⟩
  have keys : key here = key start := by simp [key, operand, aliases]
  rw [keys]
  exact hit

private theorem here_earlier : Earlier fabLayout here final := by
  have started : Keeps True fabLayout [] before :=
    Keeps.bind (by
      unfold lowerCircuitInputs
      exact Keeps.forIn fun input _ _ => Keeps.bind (keeps_circuitInput input) fun _ => by keep)
      fun _ => Keeps.bind ((keeps_lowerExpr fabLayouts pair).weaken (by simp)) fun _ => by keep
  have ends : ∀ names : List String, Keeps True fabLayout names
      (emit "output" [("vals", toJson names)]) := fun names => by keep
  have more : Keeps True fabLayout [] rest :=
    Keeps.bind ((keeps_lowerExpr fabLayouts pair).weaken (by simp)) fun _ =>
      Keeps.bind (by keep) fun _ => (ends []).weaken (by simp)
  refine ⟨started.run, ?_⟩
  rw [final_eq]
  exact (more.at here started.run (.inr trivial) (by simp)).2.1

/-- The second comparison takes a cache hit, two rows follow it, and the shipped
program behaves as if the comparison had been emitted again. No code for the
second comparison can leave the hit out. -/
example {evaluate : Evaluator} (rule : RangeRule evaluate) {program : Json}
    (accepted : lowerCircuit twice ShippedRewrites.defaultRewrites = .ok program) :
    ∃ out shipped, Native.arrayField program "instructions" = .ok shipped ∧
      here.expressions.lookup (key here) = some out ∧
      final.instructions.size = here.instructions.size + 2 ∧
      ShippedHit evaluate fabLayout shipped here final (key here) out ∧
      ∀ code : Code String, code.run = lowerExpr pair →
        ∃ there found, code.Finds here there found := by
  obtain ⟨out, hit⟩ := here_hit
  obtain ⟨shipped, rows, _, lookups⟩ := circuit_reuse_shipped rule accepted
  refine ⟨out, shipped, rows, hit, ?_, lookups.entries here (.row (key here) out) here_earlier
    (ScalarValidationMeaning.lookup_member hit), fun code same => ?_⟩
  · rw [final_eq]
    show (((lowerExpr pair).run here).2.instructions.push _ |>.push _).size = _
    rw [pair_run, cachedRow_hit hit]
    simp
  · apply Classical.byContradiction
    intro none
    obtain ⟨_, _, _, behind⟩ := Code.unseen (code := code) (alone := forget here) (state := here)
      ⟨here.expressions, here.pointCoordinates, rfl⟩ fun there found finds =>
        none ⟨there, found, finds⟩
    rw [same, pair_run, cachedRow_hit hit, pair_run, cachedRow_miss (by rfl)] at behind
    have sizes := congrArg (fun state => state.instructions.size) behind
    simp [forget] at sizes

-- The premise holds: an ordinary build accepts the circuit.
#guard (lowerCircuit twice ShippedRewrites.defaultRewrites).isOk

end ReuseHitsTests
