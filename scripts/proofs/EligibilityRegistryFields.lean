import proofs.EligibilityEscrowObserver

open Lean Noctium Noctium.Verification NativeRelation ImpactCallPreview

private def decimal (raw : String) : Except String Scalar := do
  let some n := raw.toNat? | throw "expected a decimal field"
  unless toString n == raw && n < Field.modulus do throw "noncanonical field"
  return scalar n

private def raw (j : Json) (key : String) : Except String ByteArray := do
  let hex ← j.getObjValAs? String key
  let bytes ← NativeRelationJson.decodeHexBytes hex.toList
  return ByteArray.mk (bytes.map UInt8.ofNat).toArray

private def partition (j : Json) (remaining : List (List Scalar)) :
    Except String (Option (Transcript (List Scalar)) ×
      Option ImpactPreviewBinding.PartitionMetadata × List (List Scalar)) := do
  if j == Json.null then return (none, none, remaining)
  let n ← j.getObjValAs? Nat "operationCount"
  unless n ≤ remaining.length do throw "oversized partition"
  let part : Transcript (List Scalar) := ⟨remaining.take n, ← j.getObjValAs? Nat "computeTime"⟩
  let details : ImpactPreviewBinding.PartitionMetadata := {
    readTime := ← j.getObjValAs? Nat "readTime"
    bytesWritten := ← j.getObjValAs? Nat "bytesWritten"
    bytesDeleted := ← j.getObjValAs? Nat "bytesDeleted"
    effects := ← raw j "effects" }
  return (some part, some details, remaining.drop n)

private def check (j : Json) (address : List Nat) (entryName : String)
    (expected : List (List Scalar)) : Except String (Scalar × ByteArray × List Scalar) := do
  let groups ← j.getObjValAs? (List (List String)) "groups"
  unless groups == expected.map (fun g => g.map fun x => toString x.val) do
    throw "verified groups differ from Lean"
  let (g, gm, rest) ← partition (← j.getObjVal? "guaranteed") expected
  let (f, fm, trailing) ← partition (← j.getObjVal? "fallible") rest
  unless trailing.isEmpty do throw "unassigned operations"
  let details : ImpactPreviewBinding.Metadata :=
    ⟨← raw j "address", ← raw j "entryPoint", gm, fm, ← raw j "parentPedersen"⟩
  unless details.address.data.toList.map UInt8.toNat == address && details.entryPoint == entryName.toUTF8 do
    throw "wrong contract address or entrypoint"
  let cost : ImpactPreviewGas.CostModel :=
    ⟨← j.getObjValAs? Nat "noopConstant", ← j.getObjValAs? Nat "noopCoefficient"⟩
  let digest ← decimal (← j.getObjValAs? String "communication")
  let rebuild := fun metadata d =>
    EligibilityEscrowHeaders.rebuild ⟨cost, metadata, ⟨g, f⟩⟩ expected.length d
  let statement ← (← j.getObjValAs? (List String) "statement").mapM decimal
  unless rebuild details digest == some statement do throw "verified statement differs from preview"
  let changed := {details with parentPedersen :=
    details.parentPedersen.set! 0 (details.parentPedersen[0]! ^^^ 1)}
  let some altered := rebuild changed digest | throw "parent mutation failed to serialize"
  unless altered.head? != statement.head? && altered.tail == statement.tail do
    throw "parent mutation failed to isolate binding"
  return (digest, details.parentPedersen, statement)

private def readCase (path : String) : IO (Scalar × Json) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let n ← IO.ofExcept (j.getObjValAs? String "tagOrCommitment")
  return (← IO.ofExcept (decimal n), j)

private def expectedAddress (j : Json) (key : String) : Except String EscrowVaultAddress.Address := do
  let hex ← j.getObjValAs? String key
  unless hex.length == 64 do throw s!"expected a 32-byte {key}"
  let bytes ← NativeRelationJson.decodeHexBytes hex.toList
  if valid : bytes.length = 32 ∧ ∀ b ∈ bytes, b < 256 then
    return ⟨bytes, valid.1, valid.2⟩
  else throw s!"invalid {key}"

private def addresses (paths : List String) : IO (EscrowVaultAddress.Address × List Nat) := do
  match paths with
  | [] =>
    return (⟨List.range 32, by simp, by intro b hb; simp at hb; omega⟩, List.replicate 32 187)
  | [path] =>
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let registry ← IO.ofExcept (expectedAddress j "registryAddress")
    let vault ← IO.ofExcept (expectedAddress j "vaultAddress")
    if registry.bytes == vault.bytes then
      throw (IO.userError "registry and vault addresses must differ")
    return (registry, vault.bytes)
  | _ => throw (IO.userError "expected registry and vault statements and optional expected.json")

def main (args : List String) : IO Unit := do
  let registry :: vault :: rest := args | throw (IO.userError "expected registry and vault statements")
  let (addr, vaultAddress) ← addresses rest
  let (tag, actual) ← readCase registry
  let groups := EligibilityRegistryRelation.groups (scalar 7) tag Bool.false
  let ops := EligibilityRegistryImpact.operations (scalar 7) tag Bool.false
  unless groups == NativeState.groups ops && groups.length == 12 && groups.flatten.length == 38 do
    throw (IO.userError "registry transcript mismatch")
  let (childDigest, parent, registryFields) ← IO.ofExcept (check actual addr.bytes "authorize" groups)
  let (commitment, payout) ← readCase vault
  unless childDigest == commitment do throw (IO.userError "registry commitment differs from vault claim")
  let expected := EscrowVaultGroups.groups (EscrowVaultAddress.high addr)
    (EscrowVaultAddress.low addr) EscrowVaultSelector.low
    commitment (scalar 42) zero (scalar 7)
  unless expected.length == 27 && expected.flatten.length == 85 do
    throw (IO.userError "vault transcript mismatch")
  let (_, vaultParent, vaultFields) ← IO.ofExcept (check payout vaultAddress "release" expected)
  unless parent == vaultParent do throw (IO.userError "parent commitments differ")
  let state : EligibilityEscrowPair.State :=
    ⟨addr, scalar 7, tag, Bool.false, scalar 42, .cell (NativeState.field zero)⟩
  let pair := (vaultFields, registryFields)
  let some x := EligibilityEscrowObserver.extract pair | throw (IO.userError "missing headers")
  let expand := EligibilityEscrowObserver.expand state
  unless expand x == pair do throw (IO.userError "escrow statement reconstruction failed")
  let bump := fun n : Scalar => scalar (n.val + 1)
  let changed := {x with registryDigest := bump x.registryDigest}
  for altered in [{x with vaultBinding := bump x.vaultBinding},
                  {x with vaultDigest := bump x.vaultDigest},
                  {x with registryBinding := bump x.registryBinding}, changed] do
    if expand altered == pair then throw (IO.userError "header change went undetected")
  if (expand changed).1 == vaultFields then throw (IO.userError "vault ignored registry digest")
  IO.println "Verified both escrow statements against Lean (40 registry fields, 87 vault fields)"
