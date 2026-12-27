import Noctium.Backend.InnerProofs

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
