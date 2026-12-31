import Lean

namespace Noctium.TypeScriptBinding
open Lean

private def str (j : Json) (key : String) : Except String String := do
  (← j.getObjVal? key).getStr?

private def rows (j : Json) (key : String) : Except String (Array Json) := do
  (← j.getObjVal? key).getArr?

private def quoteName (name : String) : String := (Json.str name).compress

private def checkName (seen : Array String) (name : String) : Except String Unit := do
  if name.isEmpty || (name.toList.head?.any Char.isDigit) || name == "__proto__" || seen.contains name ||
      !name.toList.all (fun c => c.isAlphanum || c == '_') then
    throw s!"unsupported or ambiguous name '{name}'"

-- Provider names are exact dispatch keys. Check each namespace component
-- without splitting the key in the emitted object or relaxing record fields.
private def checkProviderName (seen : Array String) (name : String) : Except String Unit := do
  if seen.contains name then throw s!"unsupported or ambiguous name '{name}'"
  for part in name.splitOn "." do
    checkName #[] part

private def fields (items : Array Json) (render : Json → Except String String)
    (validate : Array String → String → Except String Unit := checkName) :
    Except String String := do
  let mut names := #[]
  let mut parts := #[]
  for item in items do
    let name ← str item "name"
    validate names name
    names := names.push name
    parts := parts.push (quoteName name ++ ": " ++ (← render item))
  return "{" ++ String.intercalate ", " parts.toList ++ "}"

private def uintCodec (bound : Nat) : Except String String := do
  if bound == 0 then throw "empty integer range"
  return s!"sdk.integer({bound}n)"

private partial def layoutCodec (layout : Json) (stored : Bool := false) : Except String String := do
  match ← str layout "kind" with
  | "struct" =>
    let obj ← fields (← rows layout "fields") fun field => do
      layoutCodec (← field.getObjVal? "layout") stored
    if stored then return "sdk.record(" ++ obj ++ ")"
    return "sdk.structure(" ++ quoteName (← str layout "id") ++ ", " ++ obj ++ ")"
  | "bytes" =>
    unless stored do throw "unsupported layout 'bytes'"
    return s!"sdk.fixedBytes({← (← layout.getObjVal? "length").getNat?})"
  | "scalar" =>
    let leaf ← layout.getObjVal? "leaf"
    match ← str leaf "kind" with
    | "native" =>
      unless stored do throw "unsupported scalar 'native'"
      return "sdk.nativeField"
    | "bool" => return if stored then "sdk.boolean" else "sdk.structBoolean"
    | "uint" =>
      let some maximum := (← str leaf "maximum").toNat? | throw "invalid unsigned maximum"
      if stored then return ← uintCodec (maximum + 1)
      return s!"sdk.structInteger({maximum}n)"
    | kind => throw s!"unsupported scalar '{kind}'"
  | kind => throw s!"unsupported layout '{kind}'"

private def parameter (token tag : String) : Option Nat := do
  guard (token.startsWith tag && token.endsWith ">")
  ((token.drop tag.length).dropEnd 1).toString.toNat?

private def codec (types : Array Json) (token : String) : Except String String := do
  if token == "OpaqueString" then return "sdk.opaqueString"
  if token == "Bool" then return "sdk.boolean"
  if token == "Native" then return "sdk.nativeField"
  if let some n := parameter token "UIntRange<" then return ← uintCodec n
  if let some n := parameter token "Bytes<" then return s!"sdk.fixedBytes({n})"
  if token.startsWith "Aggregate:" then
    let found := types.filter fun t => (str t "id").toOption == some (token.drop 10).toString
    unless found.size == 1 do throw s!"ambiguous or unknown type '{token}'"
    return ← layoutCodec (← (← found[0]!.getObjVal? "schema").getObjVal? "layout")
  throw s!"unsupported type '{token}'"

private def record (types items : Array Json) (constructorArgs := false) : Except String String := do
  let obj ← fields items fun item => do
    let token ← str item "type"
    if constructorArgs && token == "OpaqueString" then return "sdk.constructorString"
    codec types token
  return "sdk.record(" ++ obj ++ ")"

private def ledgerRecord (schema : Json) : Except String String := do
  if let .ok layout := schema.getObjVal? "layout" then return ← layoutCodec layout true
  record #[] (← rows schema "fields")

private def ledgerKey (key : Json) : Except String String := do
  if let .str token := key then return ← codec #[] token
  let some [("composite", schema)] := key.getObj?.toOption.map (·.toList)
    | throw s!"unsupported ledger key '{key.compress}'"
  ledgerRecord schema

private def ledgerTree (tree : Json) (depth : Nat := 16) : Except String String := do
  let depth + 1 := depth | throw "collection path exceeds the native index limit of 15 keys"
  match tree.getObj?.toOption.map (·.toList) with
  | some [("scalar", Json.str token)] => codec #[] token
  | some [("composite", schema)] => ledgerRecord schema
  | some [("map", Json.arr #[key, value])] =>
    let name := if (value.getObjVal? "scalar").isOk || (value.getObjVal? "composite").isOk
      then "ledgerMap" else "ledgerIndex"
    return s!"sdk.{name}({← ledgerKey key}, {← ledgerTree value depth})"
  | some [("set", key)] => return s!"sdk.ledgerSet({← ledgerKey key})"
  | some [("list", value)] =>
    unless (value.getObjVal? "scalar").isOk || (value.getObjVal? "composite").isOk do
      throw s!"unsupported ledger kind '{(Json.mkObj [("tree", tree)]).compress}'"
    return s!"sdk.ledgerList({← ledgerTree value depth})"
  | some [("counter", Json.bool true)] => return "sdk.ledgerCounter"
  | _ => throw s!"unsupported ledger kind '{(Json.mkObj [("tree", tree)]).compress}'"
termination_by structural depth

/-- Emit the source interface. Never expose lowered helper inputs or private returns. -/
def generate (profile : String) (plan : Json) (control : Option Json) : Except String String := do
  let circuit ← plan.getObjVal? "circuit"
  if (plan.getObjVal? "returnViews").isOk || (control.isNone && (circuit.getObjVal? "inputViews").isOk) then
    throw "unsupported aggregate circuit views"
  let types ← match control with
    | some c => rows c "types"
    | none => pure #[]
  let inputs ← rows (control.getD circuit) "inputs"
  let mut names := #[]
  let mut pub := #[]
  let mut priv := #[]
  for input in inputs do
    let name ← str input "name"
    checkName names name
    names := names.push name
    match ← str input "visibility" with
    | "public" => pub := pub.push input
    | "private" => priv := priv.push input
    | _ => throw "unknown input visibility"
  let witnesses ← match control with
    | some c => rows c "witnesses"
    | none => pure #[]
  let providers ← fields witnesses (validate := checkProviderName) fun w => do
    let args ← record types (← rows w "parameters")
    let result ← codec types (← str w "resultType")
    let op := quoteName (← str w "operation")
    let cap := quoteName (← str w "capability")
    return s!"sdk.provider({op}, {cap}, {args}, {result})"
  let params ← match (plan.getObjVal? "constructor").toOption with
    | some ctor => do
      if (ctor.getObjVal? "witness").isOk then throw "unsupported constructor witness"
      rows ctor "parameters"
    | none => pure #[]
  let state ← fields (← rows plan "state") fun item => do
    let kind ← item.getObjVal? "kind"
    match kind.getObj?.toOption.map (·.toList) with
    | some [("opaqueString", Json.bool true)] => pure "sdk.opaqueString"
    | some [("cell", Json.str token)] => codec types token
    | some [("map", Json.arr #[Json.str "Native", Json.str "Bool"])] => pure "sdk.nativeBoolMap"
    | some [("map", Json.arr #[Json.str key, Json.str value])] =>
      return s!"sdk.ledgerMap({← codec #[] key}, {← codec #[] value})"
    | some [("tree", tree)] => ledgerTree tree
    | _ => throw s!"unsupported ledger kind '{kind.compress}'"
  let returns ← match (plan.getObjVal? "returns").toOption with
    | some value => value.getArr?
    | none => pure #[]
  for item in returns do
    unless (← str item "visibility") == "public" do throw "unsupported non-public return"
  let result ← if returns.isEmpty then pure "sdk.noResult" else record types returns
  let binding := Json.mkObj [("profile", .str profile), ("contract", ← plan.getObjVal? "contractName"),
    ("entrypoint", ← plan.getObjVal? "entrypoint")]
  return String.intercalate "\n" [
    "// Generated by Noctium. TypeScript binding ABI 1.",
    "import * as sdk from \"@noctium/sdk\"",
    "export const binding = " ++ binding.compress ++ " as const",
    "export const schema = {",
    "  public: " ++ (← record types pub) ++ ",",
    "  private: " ++ (← record types priv) ++ ",",
    "  witnesses: " ++ providers ++ ",",
    "  constructor: " ++ (← record types params true) ++ ",",
    "  state: sdk.record(" ++ state ++ "),",
    "  result: " ++ result,
    "} as const",
    "export type Input = sdk.InputOf<typeof schema>",
    "export type State = sdk.ValueOf<typeof schema.state>",
    "export type Constructor = sdk.ValueOf<typeof schema.constructor>",
    "export type Result = sdk.ValueOf<typeof schema.result>",
    "export const client = sdk.entrypoint(binding, schema)"]

end Noctium.TypeScriptBinding
