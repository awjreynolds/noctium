import examples.EitherKey.Contract
import tests.EitherKey.Leak
import proofs.EffectCallEntry
import proofs.EffectCallInterpreter
import Noctium.Verification

namespace EitherKeySourceRule

open Noctium Noctium.EffectCall Noctium.Verification

variable {ctx : EvalContext} {env after : EvalEnv} {state next : LedgerState}

def quiet (effect : Effect) : _root_.Bool :=
  supported effect && (readType effect).all (fun got => hosted got.2) && match effect with
  | .readCell .. | .require _ => Bool.true
  | _ => Bool.false

private theorem act_quiet {effect : Effect} (silent : quiet effect = Bool.true)
    (ran : act ctx env state effect = .ok (after, next)) : next = state := by
  simp only [quiet, Bool.and_eq_true] at silent
  obtain ⟨_, silent⟩ := silent
  split at silent <;> try contradiction
  · simp only [act, runEffectWithEnv] at ran
    repeat' split at ran
    all_goals first
      | contradiction
      | exact (Prod.mk.inj (Except.ok.inj ran)).2.symm
  · rename_i condition _
    simp only [act, runEffectWithEnv] at ran
    cases value : condition.eval ctx env with
    | error _ => simp [value, Bind.bind, Except.bind] at ran
    | ok b =>
      cases b <;> simp [value, Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
      exact ran.2.symm

theorem quiet_step {item : Conditional} (silent : quiet item.1 = Bool.true)
    (ran : advance ctx env state item = .ok (after, next)) : next = state := by
  obtain ⟨effect, _ | condition⟩ := item
  · rw [advance_none] at ran
    exact act_quiet silent ran
  · have parts := silent
    simp only [quiet, Bool.and_eq_true] at parts
    obtain ⟨⟨known, small⟩, _⟩ := parts
    obtain ⟨b, value⟩ := advance_eval known ran
    cases b
    · rw [advance_off known value fun name ty got => by rw [got] at small; exact small] at ran
      exact (Prod.mk.inj (Except.ok.inj ran)).2.symm
    · rw [advance_on known value] at ran
      exact act_quiet silent ran

theorem quiet_front {front rest : List Conditional} (silent : front.all (quiet ·.1) = Bool.true)
    {count : Nat} {last : EvalEnv} {final : LedgerState} {log : List Seen}
    (ran : observeFrom ctx count (front ++ rest) env state = .ok (last, final, log)) :
    ∃ count env log, observeFrom ctx count rest env state = .ok (last, final, log) := by
  induction front generalizing count env log with
  | nil => exact ⟨_, _, _, ran⟩
  | cons item front ih =>
    rw [List.all_cons, Bool.and_eq_true] at silent
    rw [List.cons_append, observe_cons] at ran
    obtain ⟨_, _, _, one, ran, _⟩ := ran
    cases quiet_step silent.1 one
    exact ih silent.2 ran

def stopping : Conditional := (.writeCell "stopped" .bool (.bool Bool.true), none)

theorem stopping_step (ran : advance ctx env state stopping = .ok (after, next)) :
    next = {state with cells := updateAssoc "stopped" (.bool Bool.true) state.cells} := by
  rw [stopping, advance_none] at ran
  simp only [act, runEffectWithEnv, Expr.eval, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Value.pack] at ran
  repeat' split at ran
  all_goals first
    | contradiction
    | exact (Prod.mk.inj (Except.ok.inj ran)).2.symm

structure OnlyStops (call : Entrypoint) : Prop where
  observed : observable call = Bool.true
  outputs : call.circuit.outputs = []
  effects : ∃ front, conditional call = front ++ [stopping] ∧ front.all (quiet ·.1) = Bool.true
  returns : ∀ ctx env, call.evalReturns ctx env = .ok [("done", .bool Bool.true)]

theorem same_outcome {call : Entrypoint} (shape : OnlyStops call) {outputs : EvalEnv}
    (ran : call.run ctx env state = .ok (outputs, next)) :
    (outputs, next) = ([("done", .bool Bool.true)], {state.resetCallEffects with
      cells := updateAssoc "stopped" (.bool Bool.true) state.cells}) := by
  obtain ⟨made, last, _, returned, circuit, effects, answered, rfl⟩ := (run_iff shape.observed).mp ran
  obtain ⟨_, _, _, _, _, produced⟩ := circuit_iff.mp circuit
  rw [shape.outputs] at produced
  cases produced
  cases (shape.returns ctx last).symm.trans answered
  obtain ⟨front, split_, silent⟩ := shape.effects
  rw [split_] at effects
  obtain ⟨_, _, _, effects⟩ := quiet_front silent effects
  obtain ⟨_, _, _, one, done, _⟩ := observe_cons.mp effects
  cases done
  rw [stopping_step one]
  rfl

theorem passes_source_rule (subject : Subject) (shape : OnlyStops subject.«entry») :
    PrivacyCorrect subject {scope := .successfulOnly} := by
  rintro left right _ _ ⟨sameContext, sameState, _⟩ _ ⟨⟨_, _, one⟩, ⟨_, _, two⟩⟩
  rw [one, two]
  unfold Subject.execute at one two
  rw [same_outcome shape one, same_outcome shape two, sameState]

theorem returns_true {call : Entrypoint} {span : SourceSpan}
    (declared : call.returns = [⟨"done", .bool, .bool Bool.true, span⟩]) (ctx : EvalContext)
    (env : EvalEnv) : call.evalReturns ctx env = .ok [("done", .bool Bool.true)] := by
  rw [evalReturns_eq, declared]
  simp only [returned, List.mapM_cons, List.mapM_nil, Expr.eval, Bind.bind, Except.bind, Pure.pure,
    Except.pure]
  unfold_evaluator canonical
  rfl

def original := EitherKey.entrypoints[0]'(by decide)
def leak := EitherKeyLeak.entrypoints[0]'(by decide)

theorem original_shape : OnlyStops original :=
  ⟨by decide +kernel, rfl, ⟨(conditional original).dropLast, rfl, rfl⟩, returns_true rfl⟩

theorem leak_shape : OnlyStops leak :=
  ⟨by decide +kernel, rfl, ⟨(conditional leak).dropLast, rfl, rfl⟩, returns_true rfl⟩

theorem source_rule_accepts_original (specification : Specification) :
    PrivacyCorrect ⟨EitherKey, ⟨0, by decide⟩, specification⟩ {scope := .successfulOnly} :=
  passes_source_rule _ original_shape

theorem source_rule_accepts_leak (specification : Specification) :
    PrivacyCorrect ⟨EitherKeyLeak, ⟨0, by decide⟩, specification⟩ {scope := .successfulOnly} :=
  passes_source_rule _ leak_shape

run_cmd do
  for root in [``source_rule_accepts_original, ``source_rule_accepts_leak] do
    for used in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains used do
        throwError "unapproved axiom {used} in {root}"

end EitherKeySourceRule
