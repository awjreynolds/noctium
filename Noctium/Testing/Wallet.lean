import Noctium.Compile.Witness
import Noctium.Frontend

namespace Noctium.Testing.Wallet

def schedule (program : Helpers.Program) (exportName circuit outputName : String) :
    Except String (List Helpers.WitnessCallBinding) := do
  let .ok prepared := Witness.prepare program exportName circuit outputName
    | throw "private schedule unavailable"
  return prepared.calls

def selectInputs (ctx : EvalContext) (circuit : Circuit) (inputs : EvalEnv)
    (calls : Except String (List Helpers.WitnessCallBinding)) : Except String EvalEnv := do
  let mut values := inputs
  for binding in ← calls do
    if binding.guarded && !(← binding.guard.eval ctx values) then
      for slot in binding.inputs do
        let some input := circuit.inputs.find? (·.name == slot) | throw "missing private input"
        values := updateAssoc slot (← defaultValue input.ty) values
  return values

open Lean Elab Command

structure Hosted where
  cells : List (String × Ty) := []
  reads : List (String × String) := []
  stages : List (String × String) := []
  providers : List (String × String) := []
  assertions : List String := []
  schedule? : Option Term := none

def hosted (circuit : Circuit) (declaration : String) : CommandElabM Hosted := do
  let some info := (witnessRegistry.getState (← getEnv)).find? (·.declaration.toString == declaration)
    | if circuit.privateOrigins.isEmpty then return {}
      else throwError "unsupported private state: {circuit.name}"
  let program ← unsafe Evaluation.evalComplete Helpers.Program ``Helpers.Program info.sourceName
  let .ok compiled := Witness.compile program info.exportName circuit.name info.outputName
    | throwError "unsupported witness: {circuit.name}"
  let some exported := program.exports.find? (·.name == info.exportName)
    | throwError "missing witness export"
  let some decl := program.declarations.find? (·.id == exported.target)
    | throwError "missing witness declaration"
  let mut plan : Hosted := {}
  if compiled.calls.any (·.guarded) then
    let term ← `(Wallet.schedule $(mkCIdent info.sourceName) $(quote info.exportName)
      $(quote circuit.name) $(quote info.outputName))
    plan := { plan with schedule? := some term }
  for binding in compiled.calls do
    let some signature := program.witnesses.find? (·.name == binding.name)
      | throwError "missing witness signature: {binding.name}"
    if let some key := signature.privateKey then
      let [slot] := binding.inputs | throwError "unsupported private cell shape"
      let .scalar ty := binding.result | throwError "unsupported private cell type"
      plan := { plan with cells := plan.cells ++ [(key, ty)], reads := (slot, key) :: plan.reads }
    else
      let label := (binding.name.splitOn ".").getLast!
      for slot in binding.inputs, i in [:binding.inputs.length] do
        let unique := if binding.inputs.length == 1 && !plan.providers.any (·.2 == label)
          then label else s!"{label}_{binding.ordinal}_{i}"
        plan := { plan with providers := (slot, unique) :: plan.providers }
  let mut bindings := exported.inputs.map fun input => (input.name, input.name)
  for stmt in decl.body do
    match stmt with
    | .bind localName (.scalar _) (.at _ (.witnessCall site provider _)) =>
      if let some signature := program.witnesses.find? (·.name == provider) then
        if let some key := signature.privateKey then
          if plan.stages.any (·.1 == key) then
            throwError "unsupported private read after stage of {key}"
      let some binding := compiled.calls.find? (·.site == site) | throwError "missing witness site {site}"
      let [slot] := binding.inputs | throwError "unsupported scalar witness shape"
      bindings := (localName, slot) :: bindings
    | .stage _ key (.scalar ty) (.at _ (.ref source)) =>
      let some slot := bindings.lookup source | throwError "unsupported private stage source: {source}"
      plan := { plan with cells := plan.cells ++ [(key, ty)], stages := plan.stages ++ [(key, slot)] }
    | .assert _ (some msg) => plan := { plan with assertions := plan.assertions ++ [msg] }
    | .return .. | .bind .. | .evaluate .. => pure ()
    | _ => throwError "unsupported private state statement in {circuit.name}"
  return plan

end Noctium.Testing.Wallet
