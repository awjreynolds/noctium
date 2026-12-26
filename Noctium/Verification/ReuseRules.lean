import Noctium.Verification.ReuseMoves

/-! One rule per lowering operation that relates it to its copy without reuse,
found by the operation's name. -/
namespace Noctium.Verification.ReuseTwin

open Lean Elab Meta Tactic Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseTrace
  ReuseReroute ReuseBounds ReuseTactic

/-- Use one rule from what is known here. -/
theorem Twin.use [Alike α] {layout : String → Json} {start : LowerState → Prop}
    {needed context : Pairs → LowerState → Prop} {first second : StateM LowerState α}
    (twin : Twin layout Anywhere needed first second)
    (weaker : ∀ pairs state, context pairs state → needed pairs state) :
    Twin layout start context first second := (twin.weaken weaker).anywhere

/-- The lowering operation in a `Twin` statement, with reuse. -/
def shared? (statement : Lean.Expr) : Option Lean.Expr :=
  let statement := statement.consumeMData
  if statement.isAppOfArity ``Twin 7 then
    some (statement.getArg! 5).consumeMData.headBeta
  else none

initialize twinRules : SimplePersistentEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun rules (head, rule) => rules.insert head (rule :: rules.getD head [])
    addImportedFn := fun imported => imported.foldl (init := {}) fun rules entries =>
      entries.foldl (init := rules) fun rules (head, rule) =>
        rules.insert head (rule :: rules.getD head []) }

initialize registerBuiltinAttribute {
  name := `twin_rule
  descr := "use this theorem to relate the lowering operation it is about to its copy"
  add := fun rule _ _ => MetaM.run' do
    let statement := (← getConstInfo rule).type
    let (_, _, conclusion) ← forallMetaTelescope statement
    let some head := (shared? conclusion).bind (·.getAppFn.constName?) |
      throwError "{rule} does not state that a named operation has a twin"
    modifyEnv (twinRules.addEntry · (head, rule)) }

/-- Split every pairing fact into facts about single texts and lists. -/
elab "open_links" : tactic => liftMetaTactic1 fun goal => do
  let mut goal := goal
  let mut more := true
  while more do
    more := false
    for fact in ← goal.withContext getLCtx do
      if fact.isImplementationDetail then continue
      let shape ← goal.withContext do
        unless ← isProp fact.type do return none
        let shape ← whnfI (← instantiateMVars fact.type)
        unless shape.isAppOf ``LinkedBytes do return some shape
        return some ((← unfoldDefinition? shape).getD shape)
      let some shape := shape | continue
      if shape.isAppOfArity ``And 2 then
        let moved ← goal.replaceLocalDeclDefEq fact.fvarId shape
        let #[next] ← moved.cases fact.fvarId | throwError "a pair of facts has one case"
        goal := next.mvarId
        more := true
        break
      if shape != fact.type then
        goal ← goal.replaceLocalDeclDefEq fact.fvarId shape
        more := true
        break
  return some goal

/-- One text or list of texts is paired with its copy. -/
syntax "link" : tactic
macro_rules | `(tactic| link) => `(tactic| first
  | assumption
  | exact Linked.quiet _ (not_named (by
      grind [Below.zero, Below.one, Below.scale, Below.immediate, below_empty]))
  | exact Linked.mono (by assumption) (by assumption)
  | exact Each.mono (by assumption) fun _ _ link => Linked.mono link (by assumption)
  | exact Each.nil
  | (refine each_headD ?_; link)
  | (refine each_get ?_ _; link)
  | (refine Each.reverse ?_; link)
  | (refine Each.take ?_ _; link)
  | (refine Each.drop ?_ _; link)
  | (refine Each.append ?_ ?_ <;> link)
  | (refine Each.of_map fun _ _ => ?_; link)
  | (refine Each.cons ?_ ?_ <;> link)
  | (refine FieldLinked.text ?_; link)
  | (refine FieldLinked.list ?_; link)
  | exact FieldLinked.constant _ _
  | trivial
  | rfl
  | (refine And.intro ?_ ?_ <;> link))

/-- Discharge the facts one rule needs from the facts in scope. -/
macro "links" : tactic => `(tactic| (
  intros
  open_links
  first
  | exact trivial
  | (try simp only [alike, LinkedBytes]
     link)))

/-- The premises of a cached row: nothing beyond paired operands. -/
macro "links_row " apart:term : tactic => `(tactic| (
  intro pairs state held
  refine ⟨.inr trivial, ?_, ?_, fun more subset out other fresh => ?_⟩
  · intro _ named
    first | rfl | exact absurd named $apart
  · links
  · links))

/-- One step of two lowerings, chosen by the operation's head symbol. -/
elab "twin_step" : tactic => withMainContext do
  let some operation := shared? (← instantiateMVars (← getMainTarget)) | throwError "not a twin"
  if operation.isLet || operation.getAppFn.isLambda then
    evalTactic (← `(tactic| dsimp only))
    return
  match operation.getAppFn.constName? with
  | some ``Bind.bind => evalTactic (← `(tactic| refine Twin.bind ?_ fun _ _ => ?_))
  | some ``Pure.pure => evalTactic (← `(tactic| (refine Twin.pure ?_; links)))
  | some ``Zkir.emit => evalTactic (← `(tactic| (refine Twin.emitted ?_; links)))
  | some ``Zkir.fresh => evalTactic (← `(tactic| exact Twin.named))
  | some head =>
    for rule in (twinRules.getState (← getEnv)).getD head [] do
      let saved ← saveState
      try
        let rule := mkIdent (`_root_ ++ rule)
        evalTactic (← `(tactic| (
          apply Twin.use
          · with_reducible apply $rule
            all_goals first | decide | assumption
          · links)))
        return
      catch _ => saved.restore
    evalTactic (← `(tactic| split))
  | none => throwError "no operation"

macro "twin" : tactic => `(tactic| repeat' (first | twin_step | fail))

end Noctium.Verification.ReuseTwin
