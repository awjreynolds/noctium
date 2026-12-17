import tests.WitnessSource
import tests.ConstructorPreflight

/-! Read the selected Lean declarations independently of manifest generation.
A shared circuit is not an operation identity. Keep each contract and entry
index, and list explicit constructors separately from their entrypoints. -/
namespace Noctium.SDKOperationRegistry

open Lean

private def row (decl : Name) (contract : Contract) : Json :=
  Json.mkObj [
    ("declaration", toJson decl.toString),
    ("contract", toJson contract.name),
    ("constructor", toJson contract.constructor.isSome),
    ("entrypoints", Json.arr (contract.entrypoints.map fun ep =>
      Json.mkObj [("name", toJson ep.name), ("circuit", toJson ep.circuit.name)]).toArray)]

def registry : Json := Json.mkObj [
  ("WitnessSource", Json.arr #[
    row ``TypedWitness.ScalarWitness TypedWitness.ScalarWitness,
    row ``TypedWitness.PairWitness TypedWitness.PairWitness,
    row ``TypedWitness.PairCallArguments TypedWitness.PairCallArguments,
    row ``TypedWitness.PairCaller TypedWitness.PairCaller]),
  ("ConstructorPreflight", Json.arr #[row ``ConstructorPreflight ConstructorPreflight])]

end Noctium.SDKOperationRegistry

def main : IO Unit := IO.println Noctium.SDKOperationRegistry.registry.compress
