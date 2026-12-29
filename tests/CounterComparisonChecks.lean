import tests.CounterCompare
import Noctium.Backend.Impact.EvaluatedJson
import Noctium.Backend.StateJson

open Noctium

namespace CounterComparisonChecks

private def context : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected poseidon2"
}

private def entryByName (name : String) : Except String Entrypoint := do
  let some found := CounterCompare.entrypoints.find? (·.name == name) | throw s!"missing {name}"
  return found

private def nestedComparison (enabled : _root_.Bool) (limit : Nat) : Except String _root_.Bool := do
  let inputs : EvalEnv := [
    ("owner", .bytes 32 (List.replicate 32 1)), ("spender", .bytes 32 (List.replicate 32 2)),
    ("threshold", .uint (2 ^ 64 - 1) limit), ("enabled", .bool enabled)]
  let (_, seeded) ← Entrypoint.run context (← entryByName "seedNested")
    inputs {trees := [("epochs", .map [])]}
  let (outputs, after) ← Entrypoint.run context (← entryByName "inspectNested")
    inputs seeded
  unless seeded == after do throw "comparison changed state"
  let some (.bool below) := outputs.lookup "below" | throw "missing Boolean"
  return below

#guard (nestedComparison Bool.true 301).toOption == some Bool.true
#guard (nestedComparison Bool.true 300).toOption == some Bool.false
#guard (nestedComparison Bool.false 301).toOption == some Bool.false

private def comparisonEffect (destination : String) : Effect :=
  .counterLessThan "epochs" destination [
    .mk (.bytes 32) (.ref "owner"), .mk (.bytes 32) (.ref "spender")] (.ref "threshold")

#guard Compiler.effectJson (comparisonEffect "below") == Lean.Json.mkObj [
  ("op", .str "counterLessThan"), ("state", .str "epochs"), ("destination", .str "below"),
  ("keys", .arr #[.mkObj [("ref", .str "owner")], .mkObj [("ref", .str "spender")]]),
  ("threshold", .mkObj [("ref", .str "threshold")])]

#guard match Compiler.constructorJsonChecked {actions := [.step (comparisonEffect "below") none]} with
  | .ok json => (json.getObjVal? "actions").toOption == some (.arr #[
      .mkObj [("kind", .str "step"), ("effect", .null)]])
  | .error _ => Bool.false

private def reservedDestination : Entrypoint := {
  name := "reserved", circuit := {name := "reserved"}
  effects := [.counterLessThan "total" "_noctium_bad" [] (.uint _ 301)]}

#guard match Backend.Impact.lower CounterCompare.state reservedDestination with
  | .error d => d.message.contains "reserved"
  | .ok _ => Bool.false

private def comparisonOp : Backend.Impact.Op :=
  .counterLessThan 15 [.field (.native 7), .field (.native 9)] (.ref "limit") "below"

#guard comparisonOp.fieldGroups.map List.length == [1, 10, 5, 1, 4]

#guard match Backend.Impact.Op.toJson context [] comparisonOp with
  | .error e => e == "counterLessThan uses its dedicated native-plan operation JSON"
  | .ok _ => Bool.false

#guard match Backend.Impact.Plan.nestRoot 16 {operations := [comparisonOp]} with
  | .ok plan => Compiler.nativeOperationsJson plan == Compiler.nativeOperationsJson {
      operations := [.counterLessThan 1 [.sized 1 (.native 14), .field (.native 7),
        .field (.native 9)] (.ref "limit") "below"]}
  | .error _ => Bool.false

end CounterComparisonChecks
