import Noctium.Compiler
import Noctium.Verification.FirstState

namespace Noctium
open Lean Verification

private def trusted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private def refusal (contract claimed : Name) : CoreM (Option String) := do
  let some info := (← getEnv).find? claimed | return some "Lean knows no such theorem"
  unless info.isTheorem do return some "it is no theorem"
  unless info.type.isAppOfArity ``FirstState 2 do
    return some "its statement is not FirstState, or it needs an assumption"
  unless info.type.appFn!.appArg!.isConstOf contract do return some "it is about another contract"
  let assumed := (← collectAxioms claimed).filter fun used => !trusted.contains used
  unless assumed.isEmpty do return some s!"it assumes {assumed}"
  return none

private def stores (ctor : Constructor) : _root_.Bool :=
  !(ctor.parameters.isEmpty && ctor.initializers.isEmpty && ctor.mapInserts.isEmpty &&
    ctor.counterIncrements.isEmpty && ctor.setInserts.isEmpty && ctor.actions.isEmpty &&
    ctor.witness.isNone)

private unsafe def constructed (modules : List Name) : CoreM (List String) := do
  let env ← getEnv
  let mut found := []
  for module in modules do
    let some index := env.getModuleIdx? module | throwError "missing module {module}"
    for name in contractRegistry.getModuleEntries env index do
      let contract ← Evaluation.evalComplete Contract ``Contract name
      if contract.constructor.any stores then
        found := name.toString :: found
  return found.reverse

private def pairs : List String → List (Name × Name)
  | contract :: claimed :: rest => (contract.toName, claimed.toName) :: pairs rest
  | _ => []

unsafe def firstStates (modules claims : List String) : CoreM Json := do
  let refused ← (pairs claims).mapM fun (contract, claimed) => do
    return (contract.toString, toJson (← refusal contract claimed))
  return Json.mkObj [("constructed", toJson (← constructed (modules.map (·.toName)))),
    ("claims", Json.mkObj refused)]

end Noctium

open Lean Noctium in
unsafe def main (args : List String) : IO Unit := do
  let (modules, claims) := args.span (· != "--")
  if modules.isEmpty then throw (IO.userError "usage: FirstStates.lean MODULE... [-- CONTRACT THEOREM ...]")
  let env ← importModules (#[{module := `Noctium.Compiler}, {module := `Noctium.Verification.FirstState}] ++
    modules.toArray.map fun name => {module := name.toName}) {}
  let (found, _) ← (firstStates modules (claims.drop 1)).toIO
    {fileName := "", fileMap := default, maxHeartbeats := 0} {env}
  IO.println found.compress
