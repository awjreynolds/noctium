import Noctium.Compiler
import Noctium.Verification.ArtifactBytes

namespace Noctium.EmittedPlan

open Lean Verification

def check (contract : Contract) (name : Name) (source : Entrypoint)
    (bytes : ArtifactBytes.Bytes) : Except String Json := do
  let selected := Passes.pruneEntrypoint source
  let plan ← (Backend.Impact.lower contract.state selected).mapError (·.message)
  let expected := Compiler.nativePlanJson TargetProfile.current name contract.state
    contract.constructor selected plan Bool.false
  unless bytes == (expected.compress ++ "\n").toUTF8.data.toList do
    throw s!"{name}.{selected.name}: unexpected Impact plan"
  return expected

end Noctium.EmittedPlan
