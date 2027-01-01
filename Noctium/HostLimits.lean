import Noctium.Foreign
import Noctium.IR.ValidationBasis
import Lean.Data.Json

namespace Noctium.HostLimits
open Lean

def maxJsonNesting : Nat := 127
def maxPlanText : Nat := 8 * 1048576
def maxRequests : Nat := 1201
def maxStagedCells : Nat := 64
def maxPrivateBytes : Nat := 65536
private def maxWalk : Nat := 1048576

private def nestedWithin : Nat → Json → Bool
  | depth + 1, .arr values => values.all (nestedWithin depth)
  | depth + 1, .obj fields => fields.toList.all (nestedWithin depth ·.2)
  | 0, .arr _ | 0, .obj _ => false
  | _, _ => true

/-- Refuse a host file whose JSON is nested deeper than the host reads. -/
def requireNesting (span : SourceSpan) (file : String) (json : Json) :
    Except Diagnostic Unit := do
  unless nestedWithin maxJsonNesting json do
    throw {span, message := s!"{file} exceeds the host limit of {maxJsonNesting} nested JSON \
      values; move a nested expression into its own let"}

/-- Return the text of a host control plan, or refuse a text that the host does not read. -/
def planText (plan : Json) : Except Diagnostic String := do
  let text := plan.pretty
  if text.utf8ByteSize > maxPlanText then
    throw {span := {}, message := s!"the host control plan is {text.utf8ByteSize} bytes long and \
      the host limit is {maxPlanText} bytes"}
  return text

private def text (json : Json) (field : String) : String :=
  (json.getObjValAs? String field).toOption.getD ""

private def rows (json : Json) (field : String) : List Json :=
  ((json.getObjVal? field >>= Json.getArr?).toOption.getD #[]).toList

private def part (json : Json) (field : String) : Json :=
  (json.getObjVal? field).toOption.getD .null

private def size (json : Json) : Nat := json.compress.utf8ByteSize

private def tagged (kind : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("kind", toJson kind) :: fields)

private def zeros (length : Nat) : Json := toJson (List.replicate length (0 : Nat))

/-- Return the fewest bytes that one scalar value of this type needs in the host. -/
private def scalarBytes (type : String) : Nat :=
  if let some kind := Foreign.kinds.find? (·.sourceName == type) then
    size (tagged "foreign" [("type", toJson type), ("bytes", zeros kind.byteLength)])
  else if type.startsWith "Bytes<" then
    let length := ((type.drop 6).dropEnd 1).toNat?.getD 0
    size (tagged "bytes" [("values", Json.arr #[])]) + 2 * length - 1
  else match type with
    | "Unit" => size (tagged "unit" [])
    | "Bool" => size (toJson true)
    | "OpaqueBytes" => size (tagged "opaqueBytes" [("values", zeros 0)])
    | "OpaqueString" => size (tagged "opaqueString" [("value", toJson "")])
    | "JubjubScalar" => size (tagged "jubjubScalar" [("value", toJson "0")])
    | "JubjubPoint" => size (tagged "jubjubPoint" [("x", toJson "0"), ("y", toJson "1")])
    | _ => size (toJson "0")

private def fieldBytes (bytes : Json → Nat) (fields : List Json) : Nat :=
  (fields.length - 1) + (fields.map fun field =>
    size (Json.mkObj [("name", part field "name"), ("value", toJson "")]) - 2 +
      bytes (part field "layout")).sum

/-- Return the fewest bytes that one value of this aggregate layout needs in the host. -/
private def layoutBytes : Nat → Json → Nat
  | 0, _ => 0
  | depth + 1, layout =>
    match text layout "kind" with
    | "unit" => scalarBytes "Unit"
    | "scalar" =>
      let leaf := part layout "leaf"
      match text leaf "kind" with
      | "bool" => size (tagged "bool" [("value", toJson true)])
      | "uint" => size (tagged "uint" [("maximum", part leaf "maximum"), ("value", toJson "0")])
      | _ => size (tagged "native" [("value", toJson "0")])
    | "bytes" => scalarBytes s!"Bytes<{(layout.getObjValAs? Nat "length").toOption.getD 0}>"
    | "tuple" =>
      let items := rows layout "items"
      size (tagged "tuple" [("items", Json.arr #[])]) + (items.length - 1) +
        (items.map (layoutBytes depth)).sum
    | "vector" =>
      let length := (layout.getObjValAs? Nat "length").toOption.getD 0
      size (tagged "vector" [("items", Json.arr #[])]) + (length - 1) +
        length * layoutBytes depth (part layout "element")
    | "struct" =>
      size (tagged "struct" [("id", part layout "id"), ("fields", Json.arr #[])]) +
        fieldBytes (layoutBytes depth) (rows layout "fields")
    | "enum" =>
      let variants := (rows layout "variants").map fun variant =>
        size (tagged "enum" [("id", part layout "id"), ("variant", part variant "name"),
          ("fields", Json.arr #[])]) + fieldBytes (layoutBytes depth) (rows variant "fields")
      variants.foldl min (variants.headD 0)
    | _ => scalarBytes (text layout "type")

private structure Use where
  requests : Nat := 0
  staged : List (String × Nat) := []

private structure Plan where
  functions : Std.HashMap String Json
  witnesses : Std.HashMap String Json
  types : Std.HashMap String Nat
  ledgerSites : List String
  envelope : Nat

private def Plan.valueBytes (plan : Plan) (type : String) : Nat :=
  (plan.types[type]?).getD (scalarBytes type)

private def requirePrivateBytes (bytes : Nat) : Except String Unit := do
  if bytes > maxPrivateBytes then
    throw s!"no call can finish: it needs at least {bytes} bytes of private values and the host \
      limit is {maxPrivateBytes} bytes"

private def journalBytes (plan : Plan) (staged : List (String × Nat)) : Nat :=
  plan.envelope + (staged.map (·.2)).sum + (staged.length - 1)

private def request (plan : Plan) (name : String) (use : Use) : Except String Use := do
  let witness := (plan.witnesses[name]?).getD .null
  let arguments := (rows witness "parameters").map fun parameter =>
    size (part parameter "name") + 1 + plan.valueBytes (text parameter "type")
  let pending := size (Json.mkObj [("pendingArguments", Json.mkObj [])]) - 1
  requirePrivateBytes (journalBytes plan use.staged + pending + arguments.sum +
    (arguments.length - 1))
  requirePrivateBytes (plan.valueBytes (text witness "resultType"))
  if use.requests + 1 > maxRequests then
    throw s!"no call can finish: it asks the wallet more often than the host limit of \
      {maxRequests} requests"
  return {use with requests := use.requests + 1}

private def stage (plan : Plan) (statement : Json) (use : Use) : Except String Use := do
  let (key, type) := (text statement "key", text statement "type")
  let empty := Json.mkObj [("type", toJson type), ("value", toJson "")]
  let row := size (Json.mkObj [(key, empty)]) - 4 + plan.valueBytes type
  requirePrivateBytes (plan.valueBytes type)
  let staged := (key, row) :: use.staged.filter (·.1 != key)
  requirePrivateBytes (journalBytes plan staged)
  if staged.length > maxStagedCells then
    throw s!"no call can finish: it stages more private cells than the host limit of \
      {maxStagedCells}"
  return {use with staged}

private def join (yes no : Except String Use) : Except String Use :=
  match yes, no with
  | .ok yes, .ok no => .ok {
      requests := min yes.requests no.requests
      staged := yes.staged.filter fun row => no.staged.any (·.1 == row.1)}
  | .ok use, .error _ | .error _, .ok use => .ok use
  | .error message, .error _ => .error message

private def mayReturn : Nat → List Json → Bool
  | 0, _ => true
  | depth + 1, statements => statements.any fun statement => match text statement "tag" with
    | "return" => true
    | "if" => mayReturn depth (rows statement "yes") || mayReturn depth (rows statement "no")
    | _ => false

private def branch (value : Json) (evaluate : Json → Use → Except String Use)
    (run : String → Use → Except String Use) (use : Use) : Except String Use := do
  let condition := part value "condition"
  let use ← evaluate condition use
  match (condition.getObjValAs? Bool "value").toOption with
  | some true => run "yes" use
  | some false => run "no" use
  | none => join (run "yes" use) (run "no" use)

private def together (before after : Use) : Use :=
  {after with staged := after.staged ++ before.staged.filter fun row =>
    !after.staged.any (·.1 == row.1)}

mutual
  private def expression (plan : Plan) : Nat → Json → Use → Except String Use
    | 0, _, use => .ok use
    | depth + 1, value, use => do
      let all (children : List Json) : Except String Use :=
        children.foldlM (init := use) fun before child => do
          return together before
            (← expression plan depth child {use with requests := before.requests})
      match text value "tag" with
      | "call" =>
        let use ← all (rows value "arguments")
        block plan depth (rows ((plan.functions[text value "function"]?).getD .null) "body") use
      | "witnessCall" =>
        let use ← all (rows value "arguments")
        if plan.ledgerSites.contains (text value "site") then return use
        request plan (text value "name") use
      | "and" | "or" => expression plan depth (part value "left") use
      | "if" =>
        branch value (expression plan depth) (fun field => expression plan depth (part value field))
          use
      | _ => match value with
        | .obj fields => all (fields.toList.map (·.2))
        | .arr values => all values.toList
        | _ => return use

  private def block (plan : Plan) : Nat → List Json → Use → Except String Use
    | 0, _, use | _, [], use => .ok use
    | depth + 1, statement :: rest, use => do
      match text statement "tag" with
      | "if" =>
        let use ← branch statement (expression plan depth)
          (fun field => block plan depth (rows statement field)) use
        if mayReturn maxJsonNesting [statement] then return use
        block plan depth rest use
      | "stage" =>
        block plan depth rest
          (← stage plan statement (← expression plan depth (part statement "value") use))
      | "assert" =>
        block plan depth rest (← expression plan depth (part statement "condition") use)
      | _ => block plan depth rest (← expression plan depth (part statement "value") use)
end

/-- Refuse a plan whose every call passes a limit of the host. -/
def requireRunnable (span : SourceSpan) (ledgerSites : List String) (control : Json) :
    Except Diagnostic Unit := do
  let witnesses := rows control "witnesses"
  let hash := "".pushn '0' 64
  let journal := Json.mkObj [("attemptId", toJson hash), ("baseRevision", toJson "0"),
    ("contractAddress", toJson hash), ("entrypoint", toJson "0"), ("namespace", toJson "0"),
    ("protocolVersion", toJson (1 : Nat)), ("transactionId", toJson hash),
    ("writes", Json.mkObj [])]
  let arguments := witnesses.map fun witness => match text witness "privateKey" with
    | "" => Json.mkObj []
    | key => Json.mkObj [("key", toJson key)]
  let plan : Plan := {
    functions := .ofList ((rows control "functions").map fun row => (text row "id", row))
    witnesses := .ofList (witnesses.map fun row => (text row "name", row))
    types := .ofList ((rows control "types").map fun row =>
      ("Aggregate:" ++ text row "id", layoutBytes maxJsonNesting (part (part row "schema") "layout")))
    ledgerSites
    envelope := 128 + size (Json.mkObj [("journal", journal), ("arguments", toJson arguments)])}
  let run := do
    let entry := (plan.functions[text control "entry"]?).getD .null
    let use ← block plan maxWalk (rows entry "body") {}
    if use.requests + (if use.staged.isEmpty then 0 else 1) > maxRequests then
      throw s!"no call can finish: with the store of its staged cells it asks the wallet more \
        often than the host limit of {maxRequests} requests"
  run.mapError fun message => {span, message}

end Noctium.HostLimits
