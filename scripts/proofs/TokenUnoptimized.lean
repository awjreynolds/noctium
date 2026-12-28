import Noctium.Backend.Zkir
import examples.openzeppelin.ConfidentialToken

/-! Emit every ConfidentialToken relation before the range, assertion and
comparison rewrites. The CLI has no mode for this baseline. -/
open Noctium Noctium.Backend OpenZeppelinPort

def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected an output directory")
  for operation in ConfidentialToken.entrypoints do
    let .ok relation := Zkir.lowerEntrypoint ConfidentialToken.state operation .disabled
      | throw (IO.userError s!"lowering rejected {operation.name}")
    IO.FS.writeFile s!"{directory}/OpenZeppelinPort.ConfidentialToken.{operation.name}.zkir"
      (relation.pretty ++ "\n")
