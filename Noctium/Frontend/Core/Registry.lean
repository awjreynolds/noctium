import Noctium.Frontend.QuoteTypes
import Noctium.AddressRole
import Noctium.CallContinuations
import Noctium.Disclosure
import Noctium.Evaluation
import Noctium.Helpers
import Noctium.Helpers.Specialization
import Noctium.ComponentDisclosure
import Noctium.Control
import Noctium.Witness
import Noctium.Modules
import Noctium.Crypto.Signatures
import Noctium.Types.Maybe
import Noctium.Types.Either
import Noctium.EntryPointHash
import Noctium.Frontend.AsciiNames
import Noctium.Frontend.QuoteCircuit
import Noctium.Frontend.QuoteModule
import Noctium.Frontend.Core.Expression.Aggregates
import Noctium.Frontend.Core.Expression.Bytes
import Noctium.Frontend.Core.Expression.Control
import Noctium.Frontend.Core.Expression.Curves
import Noctium.Frontend.Core.Expression.Hashes
import Noctium.Frontend.Core.Expression.Number
import Noctium.Frontend.Core.CallArguments
import Noctium.Frontend.Core.LongList
import Noctium.Frontend.Core.StatementAction
import Noctium.Frontend.Core.Totality
import Noctium.Frontend.Surface.Tree
import Noctium.Wire
import Noctium.Migration
import Noctium.ShieldedBurn
import Noctium.Midnight.ShieldedSendResult
import Lean.Elab.DeclarationRange
import Lean.Data.EditDistance

namespace Noctium
open Lean Elab Command
open Noctium.Frontend.Core.Internal Noctium.Surface

/-- Declarations registered through the supported Noctium circuit surface. -/
structure CircuitInfo where
  sourceChecks : Option (List Helpers.SourceCheck) := none
  declName : Name
  inputs : List (String × Ty)
  publicInputs : List (String × Ty)
  outputs : List (String × Ty)
  /-- Source-only nominal UInt identities for circuit inputs and outputs. -/
  nominalUIntInputs : List (String × NominalUIntType) := []
  nominalUIntOutputs : List (String × NominalUIntType) := []
  /-- Source-only nominal enum identities for circuit inputs and outputs. -/
  nominalEnumInputs : List (String × NominalEnumType) := []
  nominalEnumOutputs : List (String × NominalEnumType) := []
  /-- Source-only nominal Field identities on ordinary circuit parameters/results. -/
  nominalFieldInputs : List (String × NominalFieldType) := []
  nominalFieldOutputs : List (String × NominalFieldType) := []
  /-- Interface identities on byte-encoded contract addresses. -/
  contractRefBindings : List (String × Name) := []
  /-- Logical witness-circuit results retained when a grouped helper result is
  expanded into native leaves. The names point to typed Expr constants. -/
  logicalOutputs : List (String × Ty × Name) := []
  outputTraces : List (String × LeafTrace) := []
  /-- The declared aggregate label and its checked return schema. -/
  aggregateOutputs : List (String × Name × List String) := []
  /-- Hosted call arguments are selected from source parameters, never callback slots. -/
  witnessCallArguments? : Option (List String) := none
  aggregateInputs : List CallInputView := []
  recordInputs : List (String × List String) := []
  offeredCoins : List String := []
  sourceProgram? : Option (Name × String) := none
  /-- Structured ledger bodies are rebuilt from their typed source at export. -/
  stateProgram? : Option (Name × String) := none
  /-- Source nominal identities for scalar cells in the owning structured
  contract. These tags are reapplied when the helper source is rebuilt. -/
  stateNominalUIntCells : List (String × NominalUIntType) := []
  /-- Source nominal Field identities for scalar Cells in the owning
  structured contract. -/
  stateNominalFieldCells : List (String × NominalFieldType) := []
  /-- Source nominal identities for direct Map keys and values in the owning
  structured contract. These tags are reapplied when the helper source is rebuilt. -/
  stateNominalUIntMaps : List (String × NominalUIntMap) := []
  stateNominalFieldMapKeys : List (String × String) := []
  stateNominalFieldMapValues : List (String × String) := []
  specializationArtifact? : Option String := none
  deriving Inhabited

initialize circuitRegistry : SimplePersistentEnvExtension CircuitInfo (Array CircuitInfo) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }
initialize migrationRegistry : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }


initialize controlRegistry : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

structure WitnessInfo where
  circuitName : Name
  declaration : Name := circuitName
  sourceName : Name
  exportName : String
  outputName : String := ""
  observationArtifact? : Option String := none
  deriving Inhabited

/-- Exact source constants registered as Noctium module definitions. -/
structure ModuleSourceInfo where
  sourceName : Name
  definitionName : Name
  deriving Inhabited

/-- A module contract declaration retains only source roots. Compiler checks
re-expand these roots and rebuild their concrete circuits for each invocation. -/
structure ModuleBuildInfo where
  contractName : Name
  requestName : Name
  deriving Inhabited

structure ModuleCircuitBuildInfo where
  source : Modules.ModuleCircuitSource
  declarationName : Name
  programName : Name
  program : Helpers.Program
  circuit : Circuit
  signatureArtifact : Helpers.Specialization.SignatureArtifact

structure ModuleBuildOutput where
  specialized : Modules.SpecializedModule
  contract : Contract
  programs : List (Name × Name × Helpers.Program)
  circuits : List ModuleCircuitBuildInfo

initialize witnessRegistry : SimplePersistentEnvExtension WitnessInfo (Array WitnessInfo) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize moduleSourceRegistry : SimplePersistentEnvExtension ModuleSourceInfo (Array ModuleSourceInfo) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

initialize moduleBuildRegistry : SimplePersistentEnvExtension ModuleBuildInfo (Array ModuleBuildInfo) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (init := #[]) (· ++ ·)
    addEntryFn := Array.push
  }

end Noctium
