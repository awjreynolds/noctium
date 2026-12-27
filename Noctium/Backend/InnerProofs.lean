import Noctium.InnerProofs
import Noctium.Backend.Zkir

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
