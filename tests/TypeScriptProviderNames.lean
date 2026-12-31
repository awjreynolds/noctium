import Noctium.TypeScriptBinding
import Lean.Elab.Command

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
  let refused := fun (result : Except String String) (part : String) =>
    match result with
    | .error message => message == s!"unsupported or ambiguous name '{part}'"
    | .ok _ => false
  for (name, part) in [("", ""), (".read", ""), ("read.", ""), ("Wallet..read", ""),
      ("Wallet.2read", "2read"), ("Wallet.__proto__", "__proto__"), ("__proto__.read", "__proto__"),
      ("Wallet.read-now", "read-now"), ("Wallet.read\"", "read\"")] do
    unless refused (bindingFor [name]) part do throwError "wrong refusal for provider {name}"
  unless refused (bindingFor ["Wallet.read", "Wallet.read"]) "Wallet.read" do
    throwError "wrong refusal for a duplicate qualified provider"
  unless refused (bindingFor ["Wallet.read"] "Wallet.previous") "Wallet.previous" do
    throwError "wrong refusal for a qualified record field"
