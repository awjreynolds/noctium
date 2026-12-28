import Lean.Data.Json

namespace Noctium
open Lean (Json)

def nonAsciiName? (names : List String) : Option String :=
  names.find? fun name => name.any fun (letter : Char) => letter.toNat > 127

def nonAsciiMessage (name : String) : String :=
  s!"name '{name}' has a character outside ASCII; use ASCII letters, digits and '_'"

def isStringData (document : Json) (field : String) : Bool :=
  let has := fun other => (document.getObjVal? other).isOk
  (field == "message" && has "span") || (field == "file" && has "line") ||
    (field == "value" &&
      (document.getObjValAs? String "kind").toOption == some "opaqueStringLiteral")

def nonAsciiText? : Nat → Json → Option String
  | 0, document => some document.compress
  | depth + 1, document => match document with
    | .str text => nonAsciiName? [text]
    | .arr items => items.findSome? (nonAsciiText? depth)
    | .obj fields => fields.toList.findSome? fun (field, value) =>
      if isStringData document field then none
      else (nonAsciiName? [field]).orElse fun _ =>
        match field, value with
        | "binding", .str text => match Json.parse text with
          | .ok binding => nonAsciiText? depth binding
          | .error _ => nonAsciiName? [text]
        | _, _ => nonAsciiText? depth value
    | .null | .bool _ | .num _ => none

def nonAsciiWritten? (names : List String) (documents : List Json) : Option String :=
  (nonAsciiName? names).orElse fun _ => documents.findSome? (nonAsciiText? 1024)

end Noctium
