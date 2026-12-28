import contracts.WitnessSource
import contracts.ConstructorPreflight

/-! Read the selected Lean declarations independently of manifest generation.
A shared circuit is not an operation identity. Keep each contract and entry
index, and list explicit constructors separately from their entrypoints. -/
namespace Noctium.SDKOperationRegistry

/-- Pin the whole constructor and evaluate its two scalar expressions.
The disclosure location comes from the fixture, including after line edits. -/
theorem constructorInitializers :
    ∃ (amount : Expr (.uint 65535)) (spent : Expr .bool),
      ConstructorPreflight.constructor = some {
        parameters := [⟨"seedValue", .scalar (.uint 65535)⟩]
        initializers := [⟨"initialAmount", .scalar (.uint 65535), .scalar amount⟩,
                         ⟨"spent", .scalar .bool, .scalar spent⟩] } ∧
      ∀ (ctx : EvalContext) (seed : Nat), 65535 < ctx.modulus →
        let env : EvalEnv := [("seedValue", .uint 65535 seed)]
        amount.eval ctx env = (if seed ≤ 65535 then .ok seed
          else .error "noncanonical value 'seedValue'") ∧
        spent.eval ctx env = .ok Bool.false := by
  refine ⟨_, _, rfl, ?_⟩
  intro ctx seed modulus
  have policy : 65535 ≤ ScalarPolicy.maxUint := by decide
  by_cases valid : seed ≤ 65535
  · have bound := Nat.lt_of_le_of_lt valid modulus
    simp [Expr.eval, Value.as, canonical_eq, policy, valid, bound]
    rfl
  · simp [Expr.eval, Value.as, canonical_eq, policy, valid]
    rfl

run_cmd do
  for name in ← Lean.collectAxioms ``constructorInitializers do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
      throwError "unapproved axiom {name} in constructorInitializers"

/-- Reduce the registered entrypoint in the kernel, including both nested
lookups. A successful host evaluation alone would miss an opaque declaration. -/
private def scalarCall (second : Nat) :=
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let ep := TypedWitness.ScalarWitness.entrypoints[0]'(by decide)
  ep.run ctx [("expected", .uint 255 14), ("seed", .uint 255 3),
    ("$helper3", .uint 255 1), ("$helper6", .uint 255 1), ("$helper9", .uint 255 14),
    ("$helper12", .uint 255 1), ("$helper15", .uint 255 second)]
    {cells := [("total", .uint 255 255)]}

example : scalarCall 14 =
    .ok ([("result", .uint 255 14)], {cells := [("total", .uint 255 14)]}) := by
  with_unfolding_all rfl

example : scalarCall 13 = .error "helper assertion failed" := by
  with_unfolding_all rfl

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
