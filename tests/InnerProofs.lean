import Noctium.Backend.Zkir
import Noctium.EntryPointHash

namespace Noctium.InnerProofs

structure Key where
  processed : ByteArray
  sha256 : String
  fields : List String
  carriedAccumulators : Nat

structure Request where
  witness : String
  bindings : List (String × String)

structure VerifyProofs where
  key : Key
  requests : List Request

structure PublicField where
  private mk ::
  name : String
  identifier : String

structure Statement where
  witness : String
  operands : List PublicField

structure Checked where
  private mk ::
  key : Key
  first : Statement
  rest : List Statement

private def publicInputCount (bytes : ByteArray) : Except String Nat := do
  let b := bytes.data
  unless b.size ≥ 27 && b.extract 0 5 == #[0, 4, 0, 0, 0] do
    throw "expected a bare KZG MidnightVK with architecture version 4"
  unless (b.extract 5 18).all (· ≤ 1) && b[18]! ≥ 5 && b[19]! > 0 do
    throw "invalid inner key architecture"
  let k ← match b[20]! with
    | 0 => pure 21
    | 1 =>
      if b[21]! > 0 && b[21]! ≤ 63 then pure 22
      else throw "invalid inner key range-check width"
    | _ => throw "invalid inner key range-check option"
  unless b.size > k + 5 && b[k]! > 0 && b[k]! ≤ 32 do
    throw "invalid inner key domain or missing key body"
  return (List.range 4).foldl (fun n i => n + b[k + 1 + i]!.toNat * 256 ^ i) 0

private def checkStatement (entry : Entrypoint) (key : Key) (request : Request) :
    Except String Statement := do
  unless request.bindings.map Prod.fst == key.fields do
    throw "inner statement must bind every key field in declaration order"
  let operands ← request.bindings.mapM fun (_, name) => do
    let some input := entry.circuit.inputs.find? (·.name == name)
      | throw s!"unknown inner statement input '{name}'"
    unless input.visibility == .«public» && input.ty == .native do
      throw s!"inner statement input '{name}' must be a public Native field"
    let [identifier] := input.nativeIdentifiers | throw "expected one Native input slot"
    pure (⟨name, identifier⟩ : PublicField)
  return ⟨request.witness, operands⟩

def check (entry : Entrypoint) (effect : VerifyProofs) : Except String Checked := do
  let key := effect.key
  unless key.carriedAccumulators == 0 do
    throw "inner proofs carrying accumulators are unsupported"
  unless key.fields.length ∈ [1, 2, 3] && key.fields.all (· != "") &&
      key.fields.eraseDups == key.fields do
    throw "declare one to three distinct named Native fields"
  unless EntryPointHash.sha256Hex key.processed == key.sha256 do
    throw "inner key SHA-256 mismatch"
  unless (← publicInputCount key.processed) == key.fields.length do
    throw "inner key public input count disagrees with its declaration"
  let first :: rest := effect.requests | throw "verifyProofs requires at least one proof"
  let names := effect.requests.map Request.witness
  unless names.all (· != "") && names.eraseDups == names do
    throw "inner proof witness names must be nonempty and unique"
  return ⟨key, ← checkStatement entry key first, ← rest.mapM (checkStatement entry key)⟩

end Noctium.InnerProofs

namespace Noctium.Backend.InnerProofs

open Lean Noctium.InnerProofs

structure Artifact where
  program : Json
  witnessOrder : List String
  publicStatements : List (List String)

private def emitChecks (checked : Checked) : Array Json := Id.run do
  let mut rows := #[]
  let mut accumulators := #[]
  for (statement, i) in (checked.first :: checked.rest).zipIdx do
    let proof := s!"%p_{i}"
    let acc := s!"%a_{i}"
    let args := statement.operands.map PublicField.identifier
    rows := rows.push <| Json.mkObj [
      ("op", toJson "inner_proof"), ("guard", toJson "0x01"), ("output", toJson proof)]
    rows := rows.push <| Json.mkObj [
      ("op", toJson "prepare_verification"), ("guard", toJson "0x01"),
      ("vk_hash", toJson ("0x" ++ checked.key.sha256)), ("instance", toJson args),
      ("proof", toJson proof), ("output", toJson acc)]
    accumulators := accumulators.push acc
  let final := if checked.rest.isEmpty then "%a_0" else "%a"
  unless checked.rest.isEmpty do
    rows := rows.push <| Json.mkObj [
      ("op", toJson "accumulate"), ("inputs", toJson accumulators), ("output", toJson final)]
  return rows.push <| Json.mkObj [("op", toJson "verify_accumulator"), ("input", toJson final)]

def lowerEntrypoint (state : List StateDecl) (entry : Entrypoint) (effect : VerifyProofs) :
    Except Diagnostic Artifact := do
  let liftError {α : Type} (x : Except String α) := x.mapError fun message =>
    ({span := entry.span, message} : Diagnostic)
  entry.validate Capabilities.source state
  Disclosure.entrypoint entry
  let checked ← liftError (check entry effect)
  let base ← Zkir.lowerEntrypoint state entry
  let rows ← liftError (base.getObjValD "instructions").getArr?
  let some output := rows.back? | throw {span := entry.span, message := "missing output"}
  unless output.getObjValD "op" == toJson "output" do
    throw {span := entry.span, message := "expected terminal output"}
  let checks := emitChecks checked
  let program := (base.setObjVal! "instructions" (.arr ((rows.pop ++ checks).push output))).setObjVal!
    "inner_vks" (toJson [checked.key.processed.data.toList.map UInt8.toNat])
  let statements := checked.first :: checked.rest
  return {
    program
    witnessOrder := statements.map Statement.witness
    publicStatements := statements.map fun r => r.operands.map PublicField.name }

def validate (state : List StateDecl) (entry : Entrypoint) (effect : VerifyProofs)
    (program : Json) : Except Diagnostic Unit := do
  let expected ← lowerEntrypoint state entry effect
  unless expected.program == program do
    throw {span := entry.span, message := "inner proof program differs from the checked entrypoint"}

end Noctium.Backend.InnerProofs

open Lean Noctium Noctium.InnerProofs Noctium.Backend.InnerProofs

private def entry : Entrypoint := {
  name := "redeem"
  circuit := {name := "redeem", inputs := [
    ⟨"x", .native, .«public», {}⟩, ⟨"y", .native, .«public», {}⟩,
    ⟨"hidden", .native, .«private», {}⟩, ⟨"flag", .bool, .«public», {}⟩]} }

private def header : ByteArray :=
  ⟨#[0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,1,0,6,1,0,0,0,42]⟩

private def digest := "9e94f5c9a24c83ebe7501fa2e8c7e2138da9a5ed037165927f5039731c3a322d"
private def key : Key := ⟨header, digest, ["serial"], 0⟩
private def one : Request := ⟨"left", [("serial", "x")]⟩
private def two : Request := ⟨"right", [("serial", "y")]⟩
private def batch : VerifyProofs := ⟨key, [one, two]⟩

private def expect (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {label}")
  IO.println s!"PASS {label}"

private def refused (label : String) (effect : VerifyProofs) (message : String) : IO Unit := do
  match lowerEntrypoint [] entry effect with
  | .error e => expect label (e.message == message)
  | .ok _ => throw (IO.userError s!"FAIL {label}: accepted")

private def compileBatch (effect : VerifyProofs) : IO Artifact := do
  match lowerEntrypoint [] entry effect with
  | .error e => throw (IO.userError e.message)
  | .ok result => pure result

private def golden (artifact : Artifact) (label text : String) : IO Unit := do
  let expected ← IO.ofExcept (Json.parse text)
  let rows ← IO.ofExcept (artifact.program.getObjValD "instructions").getArr?
  let checks ← IO.ofExcept expected.getArr?
  let start := rows.size - checks.size - 1
  expect label (rows.extract start (rows.size - 1) == checks &&
    rows.back?.map (·.getObjValD "op") == some (toJson "output"))
  expect "one bare key as a byte array" (artifact.program.getObjValD "inner_vks" ==
    toJson [header.data.toList.map UInt8.toNat])
  let corrupt := [("unverified accumulator", rows.eraseIdx! (rows.size - 2)),
    ("unused proof", rows.eraseIdx! (start + 1)),
    ("different guard", rows.set! start (rows[start]!.setObjVal! "guard" (toJson "0x00"))),
    ("duplicate verification", rows.insertIdx! start rows[rows.size - 2]!)]
  for (name, bad) in corrupt do
    let effect := if checks.size == 3 then {batch with requests := [one]} else batch
    match validate [] entry effect (artifact.program.setObjVal! "instructions" (.arr bad)) with
    | .error e => expect name (e.message == "inner proof program differs from the checked entrypoint")
    | .ok _ => throw (IO.userError s!"FAIL {name}")

def main : IO Unit := do
  let single ← compileBatch ⟨key, [one]⟩
  golden single "single proof format" r#"[
    {"op":"inner_proof","guard":"0x01","output":"%p_0"},
    {"op":"prepare_verification","guard":"0x01","vk_hash":"0x9e94f5c9a24c83ebe7501fa2e8c7e2138da9a5ed037165927f5039731c3a322d","instance":["%input_x"],"proof":"%p_0","output":"%a_0"},
    {"op":"verify_accumulator","input":"%a_0"}]"#
  let result ← compileBatch batch
  expect "witness and disclosure order" (result.witnessOrder == ["left", "right"] &&
    result.publicStatements == [["x"], ["y"]])
  golden result "joined proof format" r#"[
    {"op":"inner_proof","guard":"0x01","output":"%p_0"},
    {"op":"prepare_verification","guard":"0x01","vk_hash":"0x9e94f5c9a24c83ebe7501fa2e8c7e2138da9a5ed037165927f5039731c3a322d","instance":["%input_x"],"proof":"%p_0","output":"%a_0"},
    {"op":"inner_proof","guard":"0x01","output":"%p_1"},
    {"op":"prepare_verification","guard":"0x01","vk_hash":"0x9e94f5c9a24c83ebe7501fa2e8c7e2138da9a5ed037165927f5039731c3a322d","instance":["%input_y"],"proof":"%p_1","output":"%a_1"},
    {"op":"accumulate","inputs":["%a_0","%a_1"],"output":"%a"},
    {"op":"verify_accumulator","input":"%a"}]"#
  refused "empty" ⟨key, []⟩ "verifyProofs requires at least one proof"
  refused "reused witness" ⟨key, [one, one]⟩ "inner proof witness names must be nonempty and unique"
  refused "carried" ⟨{key with carriedAccumulators := 1}, [one]⟩ "inner proofs carrying accumulators are unsupported"
  refused "digest" ⟨{key with sha256 := ""}, [one]⟩ "inner key SHA-256 mismatch"
  refused "arity" ⟨{key with fields := ["a", "b"]}, [one]⟩ "inner key public input count disagrees with its declaration"
  refused "schema" ⟨{key with fields := ["a", "a"]}, [one]⟩ "declare one to three distinct named Native fields"
  refused "field order" ⟨key, [⟨"p", [("wrong","x")]⟩]⟩ "inner statement must bind every key field in declaration order"
  for name in ["flag", "hidden", "unknown"] do
    refused name ⟨key, [one, ⟨"second", [("serial", name)]⟩]⟩
      (if name == "unknown" then "unknown inner statement input 'unknown'"
       else s!"inner statement input '{name}' must be a public Native field")
  let withBytes := fun (bytes : ByteArray) =>
    {key with processed := bytes, sha256 := EntryPointHash.sha256Hex bytes}
  refused "tagged key" ⟨withBytes ("midnight".toUTF8 ++ header), [one]⟩
    "expected a bare KZG MidnightVK with architecture version 4"
  refused "bad architecture" ⟨withBytes (header.set! 18 4), [one]⟩ "invalid inner key architecture"
  refused "bad option" ⟨withBytes (header.set! 20 2), [one]⟩ "invalid inner key range-check option"
  refused "bad width" ⟨withBytes ((header.set! 20 1).set! 21 64), [one]⟩
    "invalid inner key range-check width"
  refused "bad domain" ⟨withBytes (header.set! 21 0), [one]⟩ "invalid inner key domain or missing key body"
  refused "high arity byte" ⟨withBytes (header.set! 25 1), [one]⟩
    "inner key public input count disagrees with its declaration"
  let ranged := (header.extract 0 20) ++ ⟨#[1,8,6,2,0,0,0,42]⟩
  let pair := {withBytes ranged with fields := ["a", "b"]}
  refused "reversed field labels" ⟨pair, [⟨"p", [("b","x"), ("a","y")]⟩]⟩
    "inner statement must bind every key field in declaration order"
  let effect : VerifyProofs := ⟨pair, [⟨"p", [("a","y"), ("b","x")]⟩]⟩
  let paired ← compileBatch effect
  let rows ← IO.ofExcept (paired.program.getObjValD "instructions").getArr?
  expect "explicit width and ordered instance" (rows[rows.size - 3]!.getObjValD "instance" ==
    toJson ["%input_y", "%input_x"])
  match validate [] entry effect paired.program with
  | .ok _ => expect "checked program round trip" true
  | .error e => throw (IO.userError e.message)
