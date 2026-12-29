import Noctium.Verification.ReuseTrace

/-! One proof rule per lowering operation, found by the operation's name. -/
namespace Noctium.Verification.ReuseTactic

open Lean Elab Meta Tactic ReuseSemantics ReuseCache ReuseTrace
open Noctium.Backend ScalarLowering Zkir

/-- The lowering operation in a `Keeps` statement. -/
def operation? (statement : Lean.Expr) : Option Lean.Expr :=
  let statement := statement.consumeMData
  if statement.isAppOfArity ``Keeps 6 then some statement.appArg!.consumeMData.headBeta else none

initialize keepRules : SimplePersistentEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun rules (head, rule) => rules.insert head (rule :: rules.getD head [])
    addImportedFn := fun imported => imported.foldl (init := {}) fun rules entries =>
      entries.foldl (init := rules) fun rules (head, rule) =>
        rules.insert head (rule :: rules.getD head []) }

initialize registerBuiltinAttribute {
  name := `keep_rule
  descr := "use this theorem to trace the lowering operation it is about"
  add := fun rule _ _ => MetaM.run' do
    let statement := (← getConstInfo rule).type
    let (_, _, conclusion) ← forallMetaTelescope statement
    let some head := (operation? conclusion).bind (·.getAppFn.constName?) |
      throwError "{rule} does not state that a named operation keeps the trace"
    modifyEnv (keepRules.addEntry · (head, rule)) }

theorem below_empty (next : Nat) : Below next "" := by
  intro index _ equal
  have := congrArg String.toList equal
  simp [freshName] at this

theorem getElem!_mem_or (values : List String) (index : Nat) :
    values[index]! ∈ values ∨ values[index]! = "" := by
  by_cases inside : index < values.length
  · rw [getElem!_pos values index inside]
    exact .inl (List.getElem_mem inside)
  · exact .inr (getElem!_neg values index inside)

/-- Discharge the allocated-name side condition of an emitted row. -/
macro "row_names" : tactic => `(tactic| (
  intros
  have shown := mentions_instruction (by assumption)
  simp only [Noctium.Zkir.Row.fields, fieldTexts, List.flatMap_cons, List.flatMap_nil,
    texts_string, texts_list] at shown
  simp at shown
  try simp only [Texts.texts]
  grind [Below.zero, Below.one, Below.scale, Below.immediate]))

/-- Discharge that every name in use came from the caller. -/
macro "held_names" : tactic => `(tactic| (
  try simp only [Texts.texts, ForInStep.value, id]
  first
  | grind [Below.zero, Below.one, Below.scale, Below.immediate]
  | grind [Below.zero, Below.one, Below.scale, Below.immediate, below_empty, getElem!_mem_or,
      List.mem_of_mem_take, List.mem_of_mem_drop]))

/-- One step of a traced lowering, chosen by the operation's head symbol. -/
elab "keep_step" : tactic => withMainContext do
  let some operation := operation? (← instantiateMVars (← getMainTarget)) | throwError "not a trace"
  if operation.isLet || operation.getAppFn.isLambda then
    evalTactic (← `(tactic| dsimp only))
    return
  match operation.getAppFn.constName? with
  | some ``Bind.bind => evalTactic (← `(tactic| refine Keeps.bind ?_ fun _ => ?_))
  | some ``Pure.pure => evalTactic (← `(tactic| (refine Keeps.pure ?_; held_names)))
  | some ``Zkir.emit => evalTactic (← `(tactic| (refine keeps_emit _ ?_; row_names)))
  | some head =>
    for rule in (keepRules.getState (← getEnv)).getD head [] do
      let saved ← saveState
      try
        let rule := mkIdent (`_root_ ++ rule)
        evalTactic (← `(tactic| first
          | with_reducible exact $rule ..
          | (apply Keeps.weaken
             · with_reducible apply $rule
               all_goals decide
             · held_names)))
        return
      catch _ => saved.restore
    evalTactic (← `(tactic| first
      | (with_reducible refine Keeps.weaken (by assumption) ?_; held_names)
      | split))
  | none => throwError "no operation"

macro "keep" : tactic => `(tactic| repeat' (first | keep_step | fail))

end Noctium.Verification.ReuseTactic
