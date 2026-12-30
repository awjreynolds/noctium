import Noctium.Verification.EntryGuards
import Noctium.Verification.EntryKnown

namespace Noctium.Verification.Entry
open Lean Elab Meta Tactic

structure Opening where
  temporary : IO.Ref NameSet
  named : IO.Ref NameSet
  place : String
  store : String

abbrev OpenM := ReaderT Opening TacticM

def inGoal (act : OpenM α) : OpenM α :=
  fun opening => withMainContext (act opening)

def stop (reason : MessageData) : OpenM α := do
  throwError "open_entry stops at {(← read).place}: {reason}"

def within (store : String) (act : OpenM α) : OpenM α :=
  withReader ({· with store}) act

def at_ (place : String) (act : OpenM α) : OpenM α :=
  withReader ({· with place}) act

def depth : Nat := 4096

def literal (term : Lean.Expr) (fuel : Nat := depth) : MetaM Lean.Expr := do
  let fuel + 1 := fuel | throwError "the entry is nested too deeply"
  let type ← whnf (← inferType term)
  if type.isConstOf ``SourceSpan || type.isSort || type.isForall || (← isProp type) then
    return term
  let value ← whnf term
  if let some number := value.rawNatLit? then return mkNatLit number
  if type.isConstOf ``String || type.isConstOf ``Nat || !(← isConstructorApp value) then
    return value
  return mkAppN value.getAppFn (← value.getAppArgs.mapM (literal · fuel))

def fresh (base : String) : OpenM Name := inGoal do
  let context ← getLCtx
  let taken (name : Name) := (context.findFromUserName? name).isSome
  let mut name := .mkSimple base
  let mut index := 2
  while taken name do
    name := .mkSimple s!"{base}_{index}"
    index := index + 1
  return name

def typeOf? (fact : Name) : OpenM (Option Lean.Expr) := inGoal do
  let some declaration := (← getLCtx).findFromUserName? fact | return none
  return some (← instantiateMVars declaration.type).cleanupAnnotations

def add (name : Name) (proof : Lean.Expr) : OpenM Unit := inGoal do
  let type := (← instantiateMVars (← inferType proof)).headBeta
  let goal ← (← getMainGoal).assert name type proof
  replaceMainGoal [(← goal.intro1P).2]

def forget (fact : Name) : OpenM Unit := inGoal do
  if let some declaration := (← getLCtx).findFromUserName? fact then
    replaceMainGoal [← (← getMainGoal).tryClear declaration.fvarId]

def useRule? (rule : Name) (fact : Name) : OpenM (Option Lean.Expr) := inGoal do
  let some declaration := (← getLCtx).findFromUserName? fact | return none
  let constant ← mkConstWithFreshMVarLevels rule
  let (arguments, _, _) ← forallMetaTelescope (← inferType constant)
  let some last := arguments.back? | return none
  unless ← isDefEq (← inferType last) declaration.type do return none
  unless ← isDefEq last declaration.toExpr do return none
  for argument in arguments do
    unless ← argument.mvarId!.isAssigned do
      let some (_, left, right) := (← instantiateMVars (← inferType argument)).eq? | return none
      unless ← isDefEq left right do return none
      argument.mvarId!.assign (← mkEqRefl left)
  return some (← instantiateMVars (mkAppN constant arguments))

def applyRule (key : RuleKey) (fact : Name) (missing : MessageData) : OpenM Unit := do
  let rules ← rulesFor key
  let priority := rules.filter (· == ``value_key) ++ rules.filter (· != ``value_key)
  for rule in priority do
    let saved ← (saveState : TacticM Tactic.SavedState)
    if let some proof ← useRule? rule fact then
      let hidden := fact ++ `opened
      add hidden proof
      forget fact
      inGoal do
        let some declaration := (← getLCtx).findFromUserName? hidden | return
        replaceMainGoal [← (← getMainGoal).rename declaration.fvarId fact]
      return
    saved.restore
  let some left ← typeOf? fact | stop missing
  inGoal <| stop (missing ++ m!"\nThe fact that is left to open:{indentExpr left}")

def substitute? (fact : Name) (allowed : NameSet) : OpenM Bool := inGoal do
  let some type ← typeOf? fact | return true
  let some (_, left, right) := type.eq? | return false
  let context ← getLCtx
  for (side, other) in [(right, left), (left, right)] do
    let .fvar id := side | continue
    let some declaration := context.find? id | continue
    if allowed.contains declaration.userName && !other.containsFVar id then
      let goal ← subst (← getMainGoal) id
      replaceMainGoal [goal]
      return true
  return false

def lookups (except : Name) : OpenM (Array Term) := inGoal do
  let mut facts := #[]
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail || declaration.userName == except then continue
    let some (_, left, right) := (← instantiateMVars declaration.type).eq? | continue
    let decided := right.isAppOf ``Option.some || right.isAppOf ``Option.none
    if left.isAppOf ``List.lookup && decided then
      facts := facts.push (← Term.exprToSyntax declaration.toExpr)
  return facts

def tidy (fact : Name) (stored : Bool) : OpenM Unit := do
  let known ← if stored then lookups fact else pure #[]
  let target := mkIdent fact
  evalTactic (← `(tactic| try simp only [entry_fact, Value.pack, defaultDenote, List.nil_append,
    List.cons_append, List.append_nil,
    ↓reduceIte, String.reduceEq, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.reduceMul,
    Option.some.injEq,
    Nat.zero_add, Value.native.injEq, Value.bool.injEq, Value.uint.injEq,
    Value.bytes.injEq, Value.jubjubScalar.injEq, $[$known:term],*] at $target:ident))

def shape (type : Lean.Expr) : String :=
  let rec conclusion : Lean.Expr → Lean.Expr × Bool
    | .forallE _ _ body _ => ((conclusion body).1, true)
    | other => (other, false)
  let (type, conditional) := conclusion type.consumeMData
  match type.eq? with
  | some (_, left, right) =>
    if left.isAppOf ``Noctium.canonical then "_fits"
    else if left.isAppOf ``List.lookup && left.getAppArgs.back!.isAppOf ``LedgerState.maps then
      "_map"
    else if left.isAppOf ``List.lookup then
      if right.isAppOf ``Option.none then "_absent" else "_stored"
    else if right.isAppOf ``Except.ok then "_hash"
    else if conditional then "_skipped"
    else if right.isConstOf ``Bool.true || right.isConstOf ``Bool.false then "" else "_bound"
  | none => if type.isAppOf ``Fits then "_fits" else "_bound"

def mergeResult? (fact : Name) : OpenM Bool := do
  let some (_, call, _) := (← typeOf? fact).bind (·.eq?) | return false
  let known ← inGoal do
    for other in ← getLCtx do
      if other.userName == fact || other.isImplementationDetail then continue
      let some (_, left, right) := (← instantiateMVars other.type).eq? | continue
      if right.isAppOf ``Except.ok && (← withReducible (isDefEq left call)) then
        return some (← Term.exprToSyntax other.toExpr)
    return none
  let some known := known | return false
  let target := mkIdent fact
  evalTactic (← `(tactic|
    replace $target:ident := Except.ok.inj (Eq.trans (Eq.symm $known) $target)))
  substitute? fact (← (← read).temporary.get)

def keep (fact : Name) (base : String) : OpenM Unit := do
  let some type ← typeOf? fact | return
  let ending := shape type
  let base ← if ending == "_map" then pure (← read).store else pure base
  if ending == "_hash" then
    if ← mergeResult? fact then return
  let name ← fresh (base ++ ending)
  let stored := ending == "_stored" || ending == "_absent" || ending == "_map"
  tidy fact stored
  if (← getGoals).isEmpty then return
  let context ← read
  let mut allowed ← context.temporary.get
  if stored then allowed := (← context.named.get).foldl (·.insert ·) allowed
  if ← substitute? fact allowed then return
  inGoal do
    let some declaration := (← getLCtx).findFromUserName? fact | return
    let goal ← getMainGoal
    let type ← instantiateMVars declaration.type
    let again ← (← getLCtx).anyM fun other =>
      return other.fvarId != declaration.fvarId && !other.isImplementationDetail &&
        (← withReducible (isDefEq other.type type))
    if again || type.isTrue then replaceMainGoal [← goal.tryClear declaration.fvarId]
    else replaceMainGoal [← goal.rename declaration.fvarId name]

def advice (head : Name) : MessageData :=
  m!"Prove what a successful '{head.componentsRev.head!}' does and mark that theorem with \
    @[entry_rule]. The theorems in Noctium/Verification/EntryValues.lean, EntrySteps.lean and \
    EntryGuards.lean show the form."

def tooDeep : MessageData := "an expression is nested too deeply"

def replaceable : OpenM NameSet := do
  let opening ← read
  return (← opening.named.get).foldl (·.insert ·) (← opening.temporary.get)

macro "entry_settle" : tactic => `(tactic|
  first
  | assumption
  | (simp only [entry_fact, Nat.reduceLeDiff]; first | done | assumption | omega))

def prove? (statement : Lean.Expr) (script : TSyntax `tactic) : OpenM (Option Lean.Expr) :=
    inGoal do
  let saved ← (saveState : TacticM Tactic.SavedState)
  let goals ← getGoals
  let proof ← mkFreshExprMVar statement
  try
    setGoals [proof.mvarId!]
    evalTactic script
    unless (← getUnsolvedGoals).isEmpty do throwError "unsolved"
    setGoals goals
    let proof ← instantiateMVars proof
    if proof.hasSorry || proof.hasExprMVar then throwError "unsolved"
    return some proof
  catch _ =>
    saved.restore
    return none

/-- Returns whether the fact chooses by a condition that the context settles, and applies it. -/
def settleChoice? (fact : Name) : OpenM Bool := do
  let some (_, left, _) := (← typeOf? fact).bind (·.eq?) | return false
  unless left.isAppOfArity ``ite 5 do return false
  let some proof ← prove? (left.getArg! 1) (← `(tactic| entry_settle)) | return false
  let target := mkIdent fact
  let holds ← inGoal <| Term.exprToSyntax proof
  evalTactic (← `(tactic| rw [ite_eq_left $holds] at $target:ident))
  return true

mutual

def explode (fuel : Nat) (fact : Name) (base : String) : OpenM Unit := inGoal do
  let fuel + 1 := fuel | stop tooDeep
  let some type ← typeOf? fact | return
  let type ← whnfR type
  let target := mkIdent fact
  if type.isAppOfArity ``Exists 2 then
    let binder := match type.appArg! with
      | .lam name .. => name.eraseMacroScopes.toString
      | _ => "value"
    let context ← read
    let owner := if binder == "entries" then context.store else base
    let name ← fresh s!"{owner}_{binder}"
    (if binder == "value" then context.named else context.temporary).modify (·.insert name)
    evalTactic (← `(tactic| obtain ⟨$(mkIdent name), $target⟩ := $target:ident))
    evalTactic (← `(tactic| try dsimp only [Ty.Denote] at $(mkIdent name):ident))
    explode fuel fact base
  else if type.isAppOfArity ``And 2 then
    let first := fact ++ `left
    evalTactic (← `(tactic| obtain ⟨$(mkIdent first), $target⟩ := $target:ident))
    explode fuel first base
    unless (← getGoals).isEmpty do explode fuel fact base
  else if let some (_, left, right) := type.eq? then
    if left.isAppOfArity ``Expr.eval 4 && right.isAppOf ``Except.ok then openValue fuel fact base
    else if ← settleChoice? fact then explode fuel fact base
    else if ← substitute? fact (← replaceable) then return
    else keep fact base
  else keep fact base

def openValue (fuel : Nat) (fact : Name) (base : String) : OpenM Unit := inGoal do
  let fuel + 1 := fuel | stop tooDeep
  let some type ← typeOf? fact | return
  let some (_, left, _) := type.eq? | return
  let expression := left.getArg! 3
  let some head := expression.getAppFn.constName? | stop "an expression is not in normal form"
  if head == ``Expr.ref then openName fuel fact base (expression.getArg! 1) (left.getArg! 2)
  else
    applyRule (.value, head) fact
      (m!"no rule opens the expression '{head.componentsRev.head!}' in{indentExpr expression}\n" ++
        advice head)
    explode fuel fact base

def openName (fuel : Nat) (fact : Name) (base : String) (name env : Lean.Expr) :
    OpenM Unit := inGoal do
  let fuel + 1 := fuel | stop tooDeep
  let env ← whnfR env
  let target := mkIdent fact
  if env.isAppOfArity ``List.cons 3 then
    if (env.getArg! 1).getArg! 2 == name then
      evalTactic (← `(tactic| replace $target:ident := ref_here $target))
      explode fuel fact base
    else
      evalTactic (← `(tactic| replace $target:ident := ref_there rfl $target))
      openName fuel fact base name (env.getArg! 2)
  else
    let some type ← typeOf? fact | return
    let some (_, left, _) := type.eq? | return
    for declaration in ← getLCtx do
      if declaration.userName == fact then continue
      let some (_, other, _) := (← instantiateMVars declaration.type).eq? | continue
      if other.isAppOfArity ``Expr.eval 4 && (← withReducible (isDefEq other left)) then
        let known ← Term.exprToSyntax declaration.toExpr
        evalTactic (← `(tactic|
          replace $target:ident := Except.ok.inj (Eq.trans (Eq.symm $known) $target)))
        explode fuel fact base
        return
    stop m!"no input or earlier step defines {name}"

end

def restate (fact : Name) (change_ : Lean.Expr → OpenM Lean.Expr) : OpenM Unit := inGoal do
  let some declaration := (← getLCtx).findFromUserName? fact | return
  let type ← change_ (← instantiateMVars declaration.type)
  replaceMainGoal [← (← getMainGoal).changeLocalDecl declaration.fvarId type]

def openGiven (fact : Name) : OpenM Unit := do
  let target := mkIdent fact
  repeat
    let some type ← typeOf? fact | return
    let inputs := type.getArg! 2
    unless inputs.isAppOfArity ``List.cons 3 do
      forget fact
      return
    let .lit (.strVal name) := (inputs.getArg! 1).getArg! 0 | stop "an input has no fixed name"
    let value ← fresh s!"{name}_value"
    let given ← fresh s!"{name}_given"
    let fits := fact ++ `fits
    (← read).named.modify (·.insert value)
    evalTactic (← `(tactic|
      obtain ⟨⟨$(mkIdent value), $(mkIdent given), $(mkIdent fits)⟩, $target⟩ := $target:ident))
    evalTactic (← `(tactic| dsimp only [Ty.Denote] at $(mkIdent value):ident))
    evalTactic (← `(tactic| dsimp only at $(mkIdent given):ident $(mkIdent fits):ident))
    keep fits name

def openConstraints (fact : Name) : OpenM Unit := do
  let target := mkIdent fact
  let mut index := 1
  repeat
    let some type ← typeOf? fact | return
    unless (type.getArg! 2).isAppOfArity ``List.cons 3 do
      forget fact
      return
    let first := fact ++ `first
    evalTactic (← `(tactic| obtain ⟨$(mkIdent first), $target⟩ := $target:ident))
    at_ s!"assertion {index} of the circuit" <| openValue depth first s!"input_checked_{index}"
    if (← getGoals).isEmpty then return
    index := index + 1

def openYields (fact : Name) (what : String) (fuel : Nat := depth) : OpenM Unit := do
  let fuel + 1 := fuel | stop "there are too many results"
  let target := mkIdent fact
  let some type ← typeOf? fact | return
  let outputs := type.getArg! 2
  if outputs.isAppOfArity ``List.cons 3 then
    let .lit (.strVal name) := (outputs.getArg! 1).getArg! 0 | stop "a result has no fixed name"
    let value ← fresh s!"{name}_returned"
    let later ← fresh s!"{name}_later"
    let made := fact ++ `made
    let rest := fact ++ `rest
    (← read).temporary.modify fun known => (known.insert value).insert later
    evalTactic (← `(tactic| obtain ⟨$(mkIdent value), $(mkIdent later), $(mkIdent made),
      $(mkIdent rest), $target⟩ := $target:ident))
    evalTactic (← `(tactic| dsimp only at $(mkIdent made):ident $target:ident))
    at_ s!"{what} '{name}'" <| openValue depth made name
    if (← getGoals).isEmpty then return
    explode depth fact name
    openYields rest what fuel
  else
    evalTactic (← `(tactic| change [] = _ at $target:ident))
    explode depth fact what

def bases (effect : Lean.Expr) (checks : Nat) : String × String :=
  let texts := effect.getAppArgs.toList.filterMap fun
    | .lit (.strVal text) => some text
    | _ => none
  let kind := match effect.getAppFn.constName? with
    | some name => name.componentsRev.head!.toString
    | none => "effect"
  match kind, texts with
  | "require", _ => (s!"checked_{checks}", s!"'require' number {checks}")
  | _, [state, destination] => (destination, s!"'{kind}' of '{state}' as '{destination}'")
  | _, [state] => (state, s!"'{kind}' of '{state}'")
  | _, _ => (kind, s!"'{kind}'")

def decide? (branch : Name) : OpenM (Option Lean.Expr) := inGoal do
  let some declaration := (← getLCtx).findFromUserName? branch | return none
  let .forallE _ decision _ _ := (← instantiateMVars declaration.type).consumeMData | return none
  let some proof ← prove? decision (← `(tactic| entry_settle)) | return none
  return some (mkApp declaration.toExpr proof)

def runEffect (one : Name) (kind : Name) (base : String) : OpenM Unit := do
  applyRule (.effect, kind) one
    (m!"no rule opens the effect '{kind.componentsRev.head!}'.\n" ++ advice kind)
  explode depth one base

def merged? (ctx effect env state : Lean.Expr) (one on off : Name) (base : String) :
    OpenM Bool := do
  let kind := effect.getAppFn.constName!
  let known := one ++ `known
  let stored := one ++ `stored
  let (on, off) := (mkIdent on, mkIdent off)
  if kind == ``Effect.readCell then
    evalTactic (← `(tactic| have $(mkIdent one) := either_readCell $on $off))
    explode depth one base
    return true
  unless kind == ``Effect.readMap do return false
  let elaborate (statement : Term) : OpenM Lean.Expr := inGoal do
    instantiateMVars (← Tactic.elabTermEnsuringType statement (some (mkSort .zero)))
  let key ← Term.exprToSyntax (effect.getArg! 4)
  let name ← Term.exprToSyntax (effect.getArg! 0)
  let (ctx, env, state) :=
    (← Term.exprToSyntax ctx, ← Term.exprToSyntax env, ← Term.exprToSyntax state)
  let place ← elaborate (← `(∃ place, Expr.eval $ctx $env $key = Except.ok place))
  let some place ← prove? place (← `(tactic| (apply Exists.intro; entry_known))) | return false
  let facts ← lookups one
  let entries ← elaborate (← `(∃ entries,
    List.lookup $name (LedgerState.maps $state) = Option.some entries))
  let some entries ← prove? entries (← `(tactic| (
    apply Exists.intro
    first
    | assumption
    | (simp only [entry_fact, ↓reduceIte, String.reduceEq, $[$facts:term],*]; done)
    | (simp only [entry_fact, ↓reduceIte, String.reduceEq, $[$facts:term],*]; rfl)))) | return false
  add known place
  add stored entries
  let names := [s!"{base}_place", s!"{base}_entries"]
  let fresh ← names.mapM fresh
  (← read).temporary.modify fun known => fresh.foldl (·.insert ·) known
  let [place, entries] := fresh | return false
  let (known', stored') := (mkIdent known, mkIdent stored)
  evalTactic (← `(tactic| obtain ⟨$(mkIdent place), $known'⟩ := $known':ident))
  evalTactic (← `(tactic| obtain ⟨$(mkIdent entries), $stored'⟩ := $stored':ident))
  evalTactic (← `(tactic| have $(mkIdent one) := either_readMap $known' $stored' $on $off))
  explode depth known base
  explode depth stored base
  explode depth one base
  return true

def openBranches (one : Name) (kind : Name) (base : String) (next : OpenM Unit) : OpenM Unit := do
  let (on, off, answer) := (one ++ `on, one ++ `off, one ++ `answer)
  let some (.forallE _ decision _ _) ← typeOf? on | stop "the condition has no result"
  let some (_, value, _) := decision.eq? | stop "the condition has no result"
  let value ← inGoal <| Term.exprToSyntax value
  evalTactic (← `(tactic| rcases either $value with $(mkIdent answer) | $(mkIdent answer)))
  let mut remaining := []
  for (goal, active) in (← getGoals).zip [false, true] do
    setGoals [goal]
    let branch := mkIdent (if active then on else off)
    evalTactic (← `(tactic| have $(mkIdent one) := $branch $(mkIdent answer)))
    forget on
    forget off
    keep answer (base ++ if active then "_active" else "_inactive")
    unless (← getGoals).isEmpty do
      (← getMainGoal).setTag (.mkSimple (base ++ if active then "_active" else "_inactive"))
      if active then runEffect one kind base else explode depth one base
      next
    remaining := remaining ++ (← getGoals)
  setGoals remaining

def openGuarded (one : Name) (ctx effect env state : Lean.Expr) (base : String)
    (next : OpenM Unit) : OpenM Unit := do
  let kind := effect.getAppFn.constName!
  let (on, off, condition) := (one ++ `on, one ++ `off, one ++ `condition)
  applyRule (.guard, kind) one
    (m!"no rule opens the effect '{kind.componentsRev.head!}' under a 'when' condition.\n" ++
      advice kind)
  let chosen ← fresh s!"{base}_chosen"
  (← read).temporary.modify (·.insert chosen)
  evalTactic (← `(tactic| obtain ⟨$(mkIdent chosen), $(mkIdent condition), $(mkIdent on),
    $(mkIdent off)⟩ := $(mkIdent one):ident))
  openValue depth condition s!"{base}_guard"
  if let some proof ← decide? on then
    add one proof
    forget on
    forget off
    runEffect one kind base
    next
  else if let some proof ← decide? off then
    add one proof
    forget on
    forget off
    explode depth one base
    next
  else if ← merged? ctx effect env state one on off base then
    forget on
    forget off
    next
  else openBranches one kind base next

def openEffects (run : Name) (index total checks : Nat) (fuel : Nat := depth) : OpenM Unit :=
    inGoal do
  let fuel + 1 := fuel | stop "there are too many steps"
  let some type ← typeOf? run | return
  let some (_, left, _) := type.eq? | return
  let effects := left.getArg! 1
  let target := mkIdent run
  unless effects.isAppOfArity ``List.cons 3 do
    evalTactic (← `(tactic| replace $target:ident := run_nil $target))
    evalTactic (← `(tactic| obtain ⟨$(mkIdent (run ++ `env)), $target⟩ := $target:ident))
    explode depth (run ++ `env) "final"
    return
  let effect := effects.getArg! 1
  let guard_ := (left.getArg! 2).getArg! 1
  let some kind := effect.getAppFn.constName? | stop s!"step {index} is not in normal form"
  let checks := if kind == ``Effect.require then checks + 1 else checks
  let (base, label) := bases effect checks
  let one := run ++ `one
  let middle ← fresh "middle_env"
  let later ← fresh "middle_state"
  (← read).temporary.modify fun known => (known.insert middle).insert later
  evalTactic (← `(tactic| replace $target:ident := run_cons $target))
  evalTactic (← `(tactic| obtain ⟨$(mkIdent middle), $(mkIdent later), $(mkIdent one), $target⟩ :=
    $target:ident))
  let next : OpenM Unit := do
    unless (← getGoals).isEmpty do openEffects run (index + 1) total checks fuel
  let store := match effect.getAppArgs[0]? with
    | some (Lean.Expr.lit (.strVal name)) => name
    | _ => "store"
  within store <| at_ s!"step {index} of {total}, {label}" do
    if guard_.isAppOf ``Option.none then
      evalTactic (← `(tactic| replace $(mkIdent one):ident := run_plain $(mkIdent one)))
      runEffect one kind base
      next
    else openGuarded one (left.getArg! 0) effect (left.getArg! 3) (left.getArg! 4) base next

def withArgument (term : Lean.Expr) (index : Nat) (argument : Lean.Expr) : Lean.Expr :=
  mkAppN term.getAppFn (term.getAppArgs.set! index argument)

def listLength (items : Lean.Expr) : Nat := Id.run do
  let mut rest := items
  let mut count := 0
  repeat
    unless rest.isAppOfArity ``List.cons 3 do break
    rest := rest.getArg! 2
    count := count + 1
  return count

def notACall : MessageData :=
  "open_entry needs a fact about one successful call: \
    call.run ctx inputs before = .ok (outputs, after)"

def openEntry (source : Ident) : TacticM Unit := withMainContext do
  let type ← instantiateMVars (← inferType (← Term.elabTerm source none))
  let some (_, left, right) := type.eq? |
    throwError notACall
  unless left.isAppOfArity ``Entrypoint.run 5 && right.isAppOf ``Except.ok do
    throwError notACall
  let context : Opening := ⟨← IO.mkRef {}, ← IO.mkRef {}, "the call", "store"⟩
  let entry := left.getArg! 1
  let circuit := mkApp (mkConst ``Entrypoint.circuit) entry
  let field (projection : Name) (owner : Lean.Expr) := literal (mkApp (mkConst projection) owner)
  let inputs ← field ``Circuit.inputs circuit
  let constraints ← field ``Circuit.constraints circuit
  let outputs ← field ``Circuit.outputs circuit
  let returns ← field ``Entrypoint.returns entry
  let effects ← field ``Entrypoint.effects entry
  let guards ← field ``Entrypoint.effectGuards entry
  let part := (`open_entry ++ ·)
  let ids := #[`published, `final, `returned, `given, `held, `made, `run, `answered,
    `result].map part
  evalTactic (← `(tactic| obtain ⟨$[$(ids.map mkIdent)],*⟩ := run_ok $source))
  (do
    context.temporary.modify fun known =>
      [`published, `final, `returned].foldl (·.insert <| part ·) known
    restate (part `given) fun type => return withArgument type 2 inputs
    restate (part `held) fun type => return withArgument type 2 constraints
    restate (part `made) fun type => return withArgument type 2 outputs
    restate (part `answered) fun type => return withArgument type 2 returns
    openGiven (part `given)
    openConstraints (part `held)
    openYields (part `made) "output"
    restate (part `run) fun type => do
      let some (kind, run, result) := type.eq? | return type
      let run := withArgument (withArgument run 1 effects) 2 guards
      return mkApp3 (mkConst ``Eq [1]) kind run result
    let run := mkIdent (part `run)
    evalTactic (← `(tactic| dsimp only [List.nil_append, List.cons_append] at $run:ident))
    if guards.isAppOf ``List.nil then
      evalTactic (← `(tactic| rw [run_unguarded] at $run:ident))
      evalTactic (← `(tactic| simp only [List.map_cons, List.map_nil] at $run:ident))
    let total := listLength effects
    openEffects (part `run) 1 total 0
    allGoals do
      openYields (part `answered) "return"
      finish : OpenM Unit).run context
where
  allGoals (act : OpenM Unit) : OpenM Unit := do
    let mut remaining := []
    for goal in ← getGoals do
      setGoals [goal]
      act
      remaining := remaining ++ (← getGoals)
    setGoals remaining
  finish : OpenM Unit := do
    for (fact, name) in [(`run, "after_is"), (`result, "outputs_are")] do
      let fact := `open_entry ++ fact
      let name ← fresh name
      evalTactic (← `(tactic| have $(mkIdent name) := Eq.symm $(mkIdent fact)))
      forget fact
      tidy name false

def openEvaluated (source : Ident) : TacticM Unit := withMainContext do
  let some declaration := (← getLCtx).findFromUserName? source.getId |
    throwError "open_value needs the name of a fact, expression.eval ctx env = .ok value"
  let some (kind, left, right) := (← instantiateMVars declaration.type).eq? |
    throwError "open_value needs a fact, expression.eval ctx env = .ok value"
  unless left.isAppOfArity ``Expr.eval 4 && right.isAppOfArity ``Except.ok 3 do
    throwError "open_value needs a fact, expression.eval ctx env = .ok value"
  let context : Opening := ⟨← IO.mkRef {}, ← IO.mkRef {}, s!"the value {source.getId}", "store"⟩
  if let .fvar id := right.appArg! then
    if let some value := (← getLCtx).find? id then
      context.temporary.modify (·.insert value.userName)
  let fact := `open_value.fact
  (do
    add fact declaration.toExpr
    let expression ← literal (left.getArg! 3)
    restate fact fun _ =>
      return mkApp3 (mkConst ``Eq [1]) kind (withArgument left 3 expression) right
    openValue depth fact source.getId.toString : OpenM Unit).run context

elab "open_entry " source:ident : tactic => completely (openEntry source)

elab "open_value " source:ident : tactic => completely (openEvaluated source)

end Noctium.Verification.Entry
