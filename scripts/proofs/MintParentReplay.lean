import proofs.ConfidentialTokenMintComposition

namespace MintParentReplay

open Lean
open Noctium.Verification.NativeRelationJson (exactFields)
open OpenZeppelinPort.ConfidentialTokenMintCaller (callerEntry mintSelector)
open OpenZeppelinPort.ConfidentialTokenMintComposition (PublicCall PublicClaim compositionParentsTwo)

private abbrev Parents := Option (List (Option Nat))

private structure ReplayCase where
  name : String
  first : PublicCall
  second : PublicCall
  parents : Parents

private def bytes32 (json : Json) (field : String) : Except String (List Nat) := do
  let bytes ← json.getObjValAs? (List Nat) field
  unless bytes.length == 32 && bytes.all (· < 256) do
    throw s!"{field} must contain 32 unsigned bytes"
  return bytes

private def commitment (json : Json) : Except String Nat := do
  let raw ← json.getObjValAs? String "communicationCommitment"
  let some value := raw.toNat? | throw "invalid communication commitment"
  unless toString value == raw && value < Noctium.Field.modulus do
    throw "noncanonical communication commitment"
  return value

private def decodeClaim (json : Json) : Except String PublicClaim := do
  exactFields json ["target", "entryPointHash", "communicationCommitment"]
  return ⟨← bytes32 json "target", ← bytes32 json "entryPointHash", ← commitment json⟩

private def decodeCall (json : Json) : Except String PublicCall := do
  exactFields json ["address", "entryPointHash", "communicationCommitment", "claims"]
  let claims ← (← json.getObjValAs? (List Json) "claims").mapM decodeClaim
  return ⟨← bytes32 json "address", ← bytes32 json "entryPointHash", ← commitment json, claims⟩

private def decodeParents (json : Json) : Except String Parents := do
  if json == .null then return none
  let parents ← json.getArr?
  if parents == #[.null, toJson (0 : Nat)] then return some [none, some 0]
  if parents == #[.null, .null] then return some [none, none]
  throw "invalid ordered parent vector"

private def decodeCase (json : Json) : Except String ReplayCase := do
  exactFields json ["name", "first", "second", "parents"]
  let name ← json.getObjValAs? String "name"
  let first ← decodeCall (← json.getObjVal? "first")
  let second ← decodeCall (← json.getObjVal? "second")
  let parents ← decodeParents (← json.getObjVal? "parents")
  return ⟨name, first, second, parents⟩

private def namedCase (cases : List ReplayCase) (name : String) : Except String ReplayCase := do
  let [row] := cases.filter (·.name == name) | throw s!"expected one {name} case"
  return row

private def checkCalls (row : ReplayCase) (first second : PublicCall) : Except String Unit := do
  unless row.first = first ∧ row.second = second do
    throw s!"{row.name} calls do not match the linked case mutation"

private def checkCases (cases : List ReplayCase) : Except String Unit := do
  unless cases.length == 8 do throw "expected eight replay cases"
  let linked ← namedCase cases "linked"
  let caller := linked.first
  let mint := linked.second
  let mintClaim : PublicClaim := ⟨mint.address, mintSelector, mint.communicationCommitment⟩
  unless caller.entryPointHash = Noctium.EntryPointHash.hash callerEntry.name ∧
      mint.entryPointHash = mintSelector ∧ caller.claims = [mintClaim] ∧ mint.claims = [] ∧
      caller.address ≠ mint.address ∧ caller.communicationCommitment ≠ mint.communicationCommitment do
    throw "linked case does not contain the source caller and matching mint"
  let burn := {mint with entryPointHash := Noctium.EntryPointHash.hash "burn"}
  checkCalls (← namedCase cases "reversed") mint caller
  checkCalls (← namedCase cases "selector") caller burn

  let commitmentCase ← namedCase cases "commitment"
  let changedCommitment := commitmentCase.second.communicationCommitment
  unless changedCommitment ≠ mint.communicationCommitment ∧
      changedCommitment ≠ caller.communicationCommitment do
    throw "commitment case must use a third commitment"
  let changed := {mint with communicationCommitment := changedCommitment}
  checkCalls commitmentCase caller changed
  checkCalls (← namedCase cases "duplicate") mint mint
  checkCalls (← namedCase cases "independent") mint changed
  checkCalls (← namedCase cases "reentry") {caller with address := mint.address} mint

  let targetCase ← namedCase cases "target"
  let changedAddress := targetCase.second.address
  unless changedAddress ≠ mint.address ∧ changedAddress ≠ caller.address do
    throw "target case must use a third address"
  checkCalls targetCase caller {mint with address := changedAddress}

  for row in cases do
    unless compositionParentsTwo row.first row.second == row.parents do
      throw s!"{row.name} Lean and Rust parent results differ"

def check (bytes : ByteArray) : Except String Unit := do
  let json ← Noctium.Verification.ArtifactBytes.parse bytes.data.toList
  let cases ← (← json.getArr?).toList.mapM decodeCase
  checkCases cases

end MintParentReplay

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one mint parent replay file")
  let bytes ← IO.FS.readBinFile path
  match MintParentReplay.check bytes with
  | .error message => throw (IO.userError s!"mint parent replay rejected: {message}")
  | .ok () => IO.println "Mint parent replay matched all 8 Rust cases."
