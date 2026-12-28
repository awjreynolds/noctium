import Noctium.Backend.Zkir

open Noctium
open Noctium.Backend.Zkir

example : nativeModulus = Field.modulus := rfl

def lowererFixture : Circuit := {
  name := "hash_claim_relation"
  inputs := [
    { name := "secret", ty := .native, visibility := .«private» },
    { name := "root", ty := .native, visibility := .«public» },
    { name := "direction", ty := .bool, visibility := .«private» }]
  constraints := [.eq
    (.poseidon2 256 (.select (.ref "direction") (.ref "secret") (.native 7)) (.native 0))
    (.ref "root")]
  outputs := [{name := "nullifier", ty := .native, value :=
    (.disclose {file := "tests/Zkir.lean", line := 16} (.poseidon2 2 (.ref "secret") (.native 0)))}]
}

def main : IO Unit := do
  unless fieldImmediate 0 == "0x00" && fieldImmediate 256 == "0x0001" do
    throw (IO.userError "noncanonical little-endian field immediate")
  let bad : Circuit := { name := "bad", constraints := [.eq (.ref "missing") (.native 0)] }
  match lowerCircuit bad with
  | .ok _ => throw (IO.userError "unknown reference accepted")
  | .error d => unless d.message == "missing disclosure origin rule for reference 'missing'" do throw (IO.userError d.message)
  let noncanonical : Circuit := { name := "noncanonical", constraints := [.eq (.native nativeModulus) (.native 0)] }
  match lowerCircuit noncanonical with
  | .ok _ => throw (IO.userError "noncanonical field constant accepted")
  | .error d => unless d.message == "noncanonical native constant" do throw (IO.userError d.message)
  let hash : Noctium.Expr .native := .poseidon2 1 (.native 42) (.native 7)
  let shared : Circuit := { name := "shared", constraints := [.eq hash hash] }
  match lowerCircuit shared with
  | .error d => throw (IO.userError d.message)
  | .ok json =>
    unless (json.compress.splitOn "transient_hash").length == 2 do
      throw (IO.userError "shared hash was emitted more than once")
  match lowerCircuit lowererFixture with
  | .error d => throw (IO.userError d.message)
  | .ok json => IO.println json.compress

private def emitted (action : StateM LowerState α) (expected : String)
    (initial : LowerState := {}) : Bool :=
  (Lean.Json.parse expected).toOption == some (.arr (action.run initial).2.instructions)

#guard fieldImmediate 0x12ab00ff == "0xff00ab12"

#guard emitted (lowerExpr (.sub (.native 17) (.native 6))) r#"[
  {"op":"neg","a":"0x06","output":"%v0"},
  {"op":"add","a":"0x11","b":"%v0","output":"%v1"}]"#

#guard emitted (lowerExpr (.select (.ref "ok") (.native 3) (.native 5))) r#"[
  {"op":"cond_select","bit":"%input_ok","a":"0x03","b":"0x05","output":"%v0"}]"#

#guard emitted (lowerExpr (.ult (.uint 15 7) (.uint 256 193))) r#"[
  {"op":"less_than","a":"0x07","b":"0xc1","bits":9,"output":"%v0"}]"#

#guard emitted (do
  discard (lowerExpr (.poseidon2 256 (.native 3) (.native 5)))
  discard (lowerExpr (.poseidon2 4 (.native 3) (.native 5)))
  discard (lowerExpr (.poseidon2 4 (.native 5) (.native 3)))
  discard (lowerExpr (.poseidon2 4 (.native 5) (.native 7)))) r#"[
  {"op":"transient_hash","inputs":["0x0001","0x03","0x05"],"output":"%v0"},
  {"op":"transient_hash","inputs":["0x04","0x03","0x05"],"output":"%v1"},
  {"op":"transient_hash","inputs":["0x04","0x05","0x03"],"output":"%v2"},
  {"op":"transient_hash","inputs":["0x04","0x05","0x07"],"output":"%v3"}]"#

#guard emitted (do
  discard (lowerExpr (.add (.native 3) (.native 5)))
  discard (lowerExpr (.mul (.native 3) (.native 5)))
  discard (lowerExpr (.mul (.native 3) (.native 7)))) r#"[
  {"op":"add","a":"0x03","b":"0x05","output":"%v0"},
  {"op":"mul","a":"0x03","b":"0x05","output":"%v1"},
  {"op":"mul","a":"0x03","b":"0x07","output":"%v2"}]"#

private def chunk (index : Nat) : Expr .native :=
  .bytesField (.bytesLiteral 32 ([5, 2] ++ List.replicate 29 0 ++ [7])) index

#guard ((lowerExpr (chunk 0)).run {}).1 == "0x07"
#guard emitted (lowerExpr (chunk 1)) r#"[
  {"op":"mul","a":"0x0001","b":"0x02","output":"%v0"},
  {"op":"add","a":"0x05","b":"%v0","output":"%v1"}]"#
#guard emitted (lowerExpr (chunk 2)) r#"[
  {"op":"noctium_invalid_lowering","message":"byte field chunk index is out of range"}]"#

private def packedChunk (index : Nat) (values : List String) :=
  (lowerExpr (.bytesField (.ref "b" : Expr (.bytes 32)) index)).run
    {byteAliases := [("b", {packed := true, values})]}

#guard (packedChunk 0 ["lo", "hi"]).1 == "hi" && (packedChunk 1 ["lo", "hi"]).1 == "lo"
#guard emitted (lowerExpr (.bytesField (.ref "b" : Expr (.bytes 32)) 0))
  r#"[{"op":"noctium_invalid_lowering","message":"byte chunk count mismatch"}]"#
  {byteAliases := [("b", {packed := true, values := ["lo", "hi", "extra"]})]}

#guard emitted (lowerConstraints [.bool false, .bool true]) r#"[
  {"op":"assert","cond":"0x00"},{"op":"assert","cond":"0x01"}]"#

#guard emitted (lowerLedgerOperations {
    operations := [.dup, .mapSize 2 [] (.uint (2^64-1) 7), .checkpoint]
    activityGuards := [none, some (.ref "enabled"), some (.bool false)]}) r#"[
  {"op":"impact","guard":"0x01","inputs":["0x30"]},
  {"op":"impact","guard":"%input_enabled","inputs":["0x30"]},
  {"op":"impact","guard":"%input_enabled","inputs":["0x50","0x01","0x01","0x02"]},
  {"op":"impact","guard":"%input_enabled","inputs":["0x04"]},
  {"op":"impact","guard":"%input_enabled","inputs":["0x0c","0x01","0x08","0x07"]},
  {"op":"impact","guard":"0x00","inputs":["0xff"]}]"#

#guard emitted (lowerLedgerRead {name := "balance", ty := .native, guard := some (.ref "enabled")})
  r#"[{"op":"public_input","guard":"%input_enabled","type":"Scalar<BLS12-381>","output":"%input_balance"},
    {"op":"cond_select","bit":"%input_enabled","a":"%input_balance","b":"0x00","output":"%v0"},
    {"op":"test_eq","a":"%input_balance","b":"%v0","output":"%v1"},
    {"op":"assert","cond":"%v1"}]"#

#guard match ((lowerLedgerRead {name := "payload", ty := .bytes 33}).run {}).2.byteAliases with
  | [("payload", bytes)] => bytes.packed &&
      bytes.values == ["%input__noctium_bytes_payload_1", "%input__noctium_bytes_payload_0"]
  | _ => false

private def shortSchedule : Backend.Impact.Plan :=
  {operations := [.dup, .checkpoint], activityGuards := [some (.bool false)]}

private def longSchedule : Backend.Impact.Plan :=
  {operations := [.dup], activityGuards := [none, none]}

private def rejectsLayout (total : Nat) (plan : Backend.Impact.Plan) : Bool :=
  match plan.nestRoot total with
  | .error "native activity guard schedule length mismatch" => true
  | _ => false

private def rejectsBinding (plan : Backend.Impact.Plan) : Bool :=
  emitted (lowerLedgerOperations plan)
    r#"[{"op":"noctium_invalid_lowering","message":"native activity guard schedule length mismatch"}]"#

#guard rejectsLayout 2 shortSchedule
#guard rejectsLayout 16 shortSchedule
#guard rejectsLayout 16 longSchedule
#guard rejectsBinding shortSchedule
#guard rejectsBinding longSchedule
#guard emitted (lowerLedgerOperations {operations := [.dup]})
  r#"[{"op":"impact","guard":"0x01","inputs":["0x30"]}]"#

#guard emitted (lowerLedgerOperations {operations := [.insert 15]})
  r#"[{"op":"impact","guard":"0x01","inputs":["0x9f"]}]"#
#guard emitted (lowerLedgerOperations {operations := [.insert 16]})
  r#"[{"op":"noctium_invalid_lowering","message":"storage path at instruction 0 exceeds the native operand limit of 15"}]"#
