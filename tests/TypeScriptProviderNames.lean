import Noctium.TypeScriptBinding

open Lean Noctium.TypeScriptBinding

private def bindingFor (names : List String) (parameter : String := "previous") :=
  let plan := Json.mkObj [("contractName", .str "Counter"), ("entrypoint", .str "advance"),
    ("circuit", Json.mkObj []), ("state", .arr #[])]
  let argument := Json.mkObj [("name", .str parameter), ("type", .str "Bool")]
  let providers := names.map fun name => Json.mkObj [
    ("name", .str name), ("operation", .str "example"), ("capability", .str "example"),
    ("parameters", .arr #[argument]), ("resultType", .str "Bool")]
  let control := Json.mkObj [("types", .arr #[]), ("inputs", .arr #[]),
    ("witnesses", .arr providers.toArray)]
  generate "test" plan (some control)

run_cmd do
  let .ok text := bindingFor ["Wallet.read", "Other.read", "read"]
    | throwError "distinct providers sharing a leaf name must be supported"
  for name in ["Wallet.read", "Other.read", "read"] do
    unless text.contains ((Json.str name).compress ++ ": sdk.provider(") do
      throwError "missing exact provider key {name}"
  for name in ["", ".read", "read.", "Wallet..read", "Wallet.2read", "Wallet.__proto__",
      "__proto__.read", "Wallet.read-now", "Wallet.read\""] do
    if (bindingFor [name]).isOk then throwError "accepted invalid provider {name}"
  if (bindingFor ["Wallet.read", "Wallet.read"]).isOk then
    throwError "accepted a duplicate qualified provider"
  if (bindingFor ["Wallet.read"] "Wallet.previous").isOk then
    throwError "accepted a qualified record field"
