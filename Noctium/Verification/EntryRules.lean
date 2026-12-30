import Noctium.Verification.SourceEffects
import Lean

namespace Noctium.Verification.Entry
open Lean Meta

register_simp_attr entry_fact

inductive RuleKind where
  | effect | guard | value
  deriving BEq, Hashable, Repr

abbrev RuleKey := RuleKind × Name

def ruleKey? (statement : Lean.Expr) : Option RuleKey := do
  let statement := statement.consumeMData
  guard (statement.isAppOfArity ``Eq 3)
  let run := (statement.getArg! 1).consumeMData
  if run.isAppOfArity ``Expr.eval 4 then
    return (.value, ← (run.getArg! 3).getAppFn.constName?)
  else if run.isAppOfArity ``runEffectWithEnv 5 then
    return (.effect, ← (run.getArg! 1).getAppFn.constName?)
  else if run.isAppOfArity ``runEffectsWithGuardsAndEnv 6 then
    let effects := run.getArg! 1
    guard (effects.isAppOfArity ``List.cons 3)
    return (.guard, ← (effects.getArg! 1).getAppFn.constName?)
  else none

abbrev RuleTable := Std.HashMap RuleKey (List Name)

initialize entryRules : SimplePersistentEnvExtension (RuleKey × Name) RuleTable ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun rules (key, rule) => rules.insert key (rule :: rules.getD key [])
    addImportedFn := fun imported => imported.foldl (init := {}) fun rules entries =>
      entries.foldl (init := rules) fun rules (key, rule) =>
        rules.insert key (rule :: rules.getD key []) }

initialize registerBuiltinAttribute {
  name := `entry_rule
  descr := "use this theorem in open_entry for the effect, guard or expression it is about"
  add := fun rule _ _ => MetaM.run' do
    forallTelescope (← getConstInfo rule).type fun premises _ => do
      let some premise := premises.back? | throwError "{rule} has no premise"
      let some key := ruleKey? (← inferType premise) |
        throwError "the last premise of {rule} must say that one effect or expression succeeded"
      for assumed in ← collectAxioms rule do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
          throwError "{.ofConstName rule} cannot be an entry rule: its proof depends on {assumed}"
      modifyEnv (entryRules.addEntry · (key, rule)) }

def rulesFor (key : RuleKey) : CoreM (List Name) :=
  return (entryRules.getState (← getEnv)).getD key []

def withoutRule (kind : RuleKind) : CoreM (List Name) := do
  let source := if kind == .value then ``Expr else ``Effect
  let some (.inductInfo info) := (← getEnv).find? source | throwError "missing {source}"
  info.ctors.filterM fun constructor =>
    return constructor != ``Expr.ref && (← rulesFor (kind, constructor)).isEmpty

def completely (act : Elab.Tactic.TacticM Unit) : Elab.Tactic.TacticM Unit :=
  Elab.Term.withoutErrToSorry <| Elab.Tactic.withoutRecover <| Elab.Tactic.focus do
    let goal ← Elab.Tactic.getMainGoal
    act
    if (← instantiateMVars (.mvar goal)).hasSorry then throwError "a step is left unproved"

end Noctium.Verification.Entry
