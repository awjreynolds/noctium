import Noctium.Helpers
import Noctium.Migration

namespace Noctium.Compile
open Lean (Name)

structure SourceEntry where
  circuit : String
  program : Helpers.Program
  exportName : String

structure SourceWitness where
  circuit : Name
  program : Helpers.Program
  exportName : String
  outputName : String := ""
  observation? : Option String := none

structure SourceContract where
  name : Name
  contract : Contract
  entries : List SourceEntry := []
  constructorWitness? : Option SourceWitness := none

inductive SourceCircuitValue where
  | evaluated (circuit : Circuit)
  | contractEntry

structure SourceCircuit where
  name : Name
  value : SourceCircuitValue
  imported : Bool := false
  program? : Option (Helpers.Program × String) := none
  specialization? : Option String := none
  inputViews : List CallInputView := []

structure SourceAssertions where
  name : Name
  operation : Option String
  diagnostics : List Lean.Json

structure Source where
  contracts : Array SourceContract := #[]
  circuits : Array SourceCircuit := #[]
  witnesses : Array SourceWitness := #[]
  migrations : Array (Name × Migration) := #[]
  controls : Array (Name × Lean.Json) := #[]
  assertions : Array SourceAssertions := #[]

end Noctium.Compile
