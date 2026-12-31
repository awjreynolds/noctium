import Noctium.TypeScriptBinding
import Lean.Elab.Command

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
  for key in ["Native", "Bool", "UIntRange<256>", "Bytes<32>"] do
    for value in ["Native", "Bool", "UIntRange<65536>", "Bytes<32>"] do
      let .ok _ := bindingFor (Json.mkObj [("map", mapKind key value)])
        | throwError "expected a binding for {key} to {value}"
  let cases := [
    (json% {"map": ["Bool", "Bytes<4>"]}, "sdk.ledgerMap(sdk.boolean, sdk.fixedBytes(4))"),
    (json% {"tree": {"set": "Native"}}, "sdk.ledgerSet(sdk.nativeField)"),
    (json% {"tree": {"list": {"scalar": "UIntRange<256>"}}}, "sdk.ledgerList(sdk.integer(256n))"),
    (json% {"tree": {"map": ["Native", {"counter": true}]}}, "sdk.ledgerIndex(sdk.nativeField, sdk.ledgerCounter)")]
  for (kind, expected) in cases do
    let .ok source := bindingFor kind | throwError "missing binding for {kind.compress}"
    unless source.contains expected do throwError "missing collection codec {expected}"
  let outer := fun inner => Json.mkObj [("map", Json.arr #[.str "Bool", inner])]
  let deepest := (List.range 15).foldl (fun inner _ => outer inner) (json% {"scalar": "Bool"})
  let .ok _ := bindingFor (Json.mkObj [("tree", deepest)])
    | throwError "refused a map path with 15 keys"
  let .error message := bindingFor (Json.mkObj [("tree", outer deepest)])
    | throwError "accepted a map path with 16 keys"
  unless message == "collection path exceeds the native index limit of 15 keys" do
    throwError "wrong depth refusal {message}"
  let invalid := [
    Json.mkObj [("tree", Json.mkObj [("set", .str "Bool"), ("other", .str "Bool")])],
    Json.mkObj [("tree", Json.mkObj [("list", .str "Bool")])],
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
