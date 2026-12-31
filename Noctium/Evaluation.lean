import Lean.Compiler.Old
import Lean.Elab.Tactic.Guard
import Lean.Meta.Eval
import Lean.Util.FoldConsts

namespace Noctium.Evaluation
open Lean Elab Command

private partial def mentionsSorry (environment : Environment) (name : Name) :
    StateM NameSet Bool := do
  if name == ``sorryAx then return true
  if (← get).contains name || environment.isImportedConst name then return false
  modify (·.insert name)
  [name, Compiler.mkUnsafeRecName name].anyM fun name => do
    let some info := environment.find? name | return false
    (info.type.getUsedConstants ++
      ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).anyM
      (mentionsSorry environment)

/-- Whether an expression uses a definition of the current file that was not completely elaborated.
Lean compiles such a definition, but its evaluation can reach a part that does not exist. -/
def isIncomplete (environment : Environment) (value : Expr) : Bool :=
  (value.getUsedConstants.anyM (mentionsSorry environment)).run' {} |>.run

/-- Evaluate a constant, but not one that uses an incomplete definition. -/
unsafe def evalComplete [Monad m] [MonadEnv m] [MonadError m] [MonadOptions m] (α)
    (type constant : Name) : m α := do
  if isIncomplete (← getEnv) (mkConst constant) then
    throwError "'{privateToUserName constant}' uses an incomplete definition: \
      correct the errors or replace `sorry` first"
  evalConstCheck α type constant

/-- `#guard` without the evaluation of an incomplete condition. -/
@[command_elab guardCmd] def elabGuard : CommandElab
  | `(command| #guard $condition:term) => liftTermElabM do
    let value ← Term.elabTermEnsuringType condition (mkConst ``Bool)
    Term.synthesizeSyntheticMVarsNoPostponing
    let value ← instantiateMVars value
    let holes ← Meta.getMVars value
    unless holes.isEmpty do
      _ ← Term.logUnassignedUsingErrorInfos holes
      return
    if isIncomplete (← getEnv) value then
      throwError "cannot evaluate a condition that uses an incomplete definition"
    unless ← unsafe Meta.evalExpr (checkMeta := false) Bool (mkConst ``Bool) value do
      throwError "Expression{indentExpr value}\ndid not evaluate to `true`"
  | _ => throwUnsupportedSyntax

end Noctium.Evaluation
