import Noctium.TypeScriptBinding

open Lean Noctium.TypeScriptBinding

private def bindingFor (kind : Json) :=
  let plan := Json.mkObj [("contractName", .str "PrivateClaim"), ("entrypoint", .str "claim"),
    ("circuit", Json.mkObj [("inputs", .arr #[])]),
    ("state", .arr #[
      Json.mkObj [("name", .str "acceptedRoot"), ("kind", Json.mkObj [("cell", .str "Native")])],
      Json.mkObj [("name", .str "spent"), ("kind", kind)]])]
  generate "test" plan none

private def mapKind (key value : String) := Json.arr #[.str key, .str value]

run_cmd do
  let nativeBoolMap := mapKind "Native" "Bool"
  let .ok text := bindingFor (Json.mkObj [("map", nativeBoolMap)])
    | throwError "expected a binding for a root Native-to-Bool map"
  unless text.contains
    "state: sdk.record({\"acceptedRoot\": sdk.nativeField, \"spent\": sdk.nativeBoolMap})," do
    throwError "expected the Native cell and Native-to-Bool map state codecs"
  let invalid := [
    Json.mkObj [("map", mapKind "Bool" "Native")],
    Json.mkObj [("map", mapKind "Native" "Native")],
    Json.mkObj [("map", mapKind "Bool" "Bool")],
    Json.mkObj [("map", .arr #[.str "Native"])],
    Json.mkObj [("map", .arr #[.str "Native", .str "Bool", .str "Native"])],
    Json.mkObj [("map", .str "Native")],
    Json.mkObj [("map", nativeBoolMap), ("cell", .str "Native")],
    Json.mkObj [("map", nativeBoolMap), ("other", .bool true)],
    Json.mkObj [("cell", .str "Native"), ("map", mapKind "Bool" "Native")],
    Json.mkObj [("cell", .str "Native"), ("other", .bool true)],
    Json.mkObj [("other", nativeBoolMap)]]
  for kind in invalid do
    let .error message := bindingFor kind
      | throwError "accepted invalid ledger kind {kind.compress}"
    unless message == s!"unsupported ledger kind '{kind.compress}'" do
      throwError "expected unsupported ledger kind error for {kind.compress}, got {message}"
