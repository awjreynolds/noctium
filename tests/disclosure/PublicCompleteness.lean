import Noctium.PublicCheck

namespace PublicCompleteness
open Lean Elab Command Noctium

elab "#public_completeness" : command => do
  let env ← getEnv
  let root := (← IO.getEnv "PUBLIC_RELATIONS").getD ""
  if root.isEmpty then throwError "missing directory"
  for name in contractRegistry.getState env do
    unless env.isImportedConst name do
      let contract ← unsafe Evaluation.evalComplete Contract ``Contract name
      for ep in contract.entrypoints do
        let view := PublicView.operation name ep (some env) (some contract.state)
        let success := view.lines.filter fun line => line.label.startsWith "success requires" ||
          line.label == "call succeeded" || line.label == "condition not located"
        let named := (success.flatMap (·.dependencies)).eraseDups
        for predicate in ep.circuit.constraints do
          let used := Backend.Impact.expressionNames predicate
          for input in ep.circuit.inputs do
            if input.visibility == .private && used.contains input.name && !named.contains input.name then
              throwError "missing private condition {name}.{ep.name}: {input.name}"
        let pruned := Passes.pruneEntrypoint ep
        let file := Compiler.nativeCircuitFile name pruned
        match Backend.Zkir.lowerPrunedEntrypoint contract.state pruned Compile.shippedRewrites with
        | .error reason => IO.println s!"no relation {file}: {reason.message}"
        | .ok (_, relation) =>
          IO.FS.writeFile (System.FilePath.mk root / file) relation.pretty
          let inputs := pruned.circuit.inputs.filter (·.visibility == .private)
          let ids := inputs.flatMap fun input => (input.nativeIdentifiers ++ input.callArgumentIdentifiers).map (·, input.name)
          IO.println ("relation " ++ (Json.arr #[toJson file, toJson ids, toJson named]).compress)
  IO.println "checked contract declarations"

end PublicCompleteness
