import proofs.ConfidentialTokenMintRunExamples

/- Differential source replay. The group and hash oracles are deterministic
test doubles. Only public counters and the requested sequence leave this
process. Each input key and previous ciphertext comes from the current ledger. -/
namespace MintSequence

open Noctium OpenZeppelinPort
open ConfidentialTokenMintSupply (mintEntry uint128Max)
open ConfidentialTokenMintRunExamples (testContext)

private def word (n : Nat) := n :: List.replicate 31 0
private def recipient : Value := .bytes 32 (word 7)

private def initial : LedgerState := {
  cells := [("initialized", .bool Bool.true), ("totalSupply", .uint uint128Max 0),
    ("name", .opaqueString "Mint fixture"), ("symbol", .opaqueString "MFT"),
    ("decimals", .uint 255 18)]
  trees := ["encryptionKeys", "balances", "pending", "memos", "creditEpochs",
    "escrow", "escrowSpendEpochs"].map fun name => (name, .map [])
}

private def lookup (state : LedgerState) (name : String) : Except String (Option LedgerValue) := do
  let some (.map entries) := state.trees.lookup name | throw "missing map root"
  return entries.lookup recipient

private def registered : Except String LedgerState := do
  let register := ConfidentialToken.entrypoints[0]'(by decide)
  let (_, state) ← register.run testContext
    [("accountId", recipient), ("pk", .jubjubPoint 7 14),
     ("$helper2", .bytes 32 (word 11)), ("$helper4", .bytes 32 (word 13))] initial
  return state

private def inputs (state : LedgerState) (amount epoch ordinal : Nat) : Except String EvalEnv := do
  let some (.composite (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
      [.native x, .native y]) ← lookup state "encryptionKeys" | throw "missing registered key"
  let some (.composite (.structure "OpenZeppelinPort.ConfidentialToken.PendingCiphertext")
      [.native a, .native b, .native c, .native d]) ← lookup state "pending"
    | throw "missing pending ciphertext"
  return [("recipient", recipient), ("value", .uint uint128Max amount),
    ("recipientPk", .jubjubPoint x y),
    ("previousC1X", .native a), ("previousC1Y", .native b),
    ("previousC2X", .native c), ("previousC2Y", .native d),
    ("epoch", .uint (2 ^ 64 - 1) epoch), ("$helper8", .bytes 32 (word (17 + ordinal)))]

private def observe (state : LedgerState) (amount requestedEpoch : Nat) (accepted : _root_.Bool) :
    Except String Lean.Json := do
  let some (.uint maxSupply supply) := state.cells.lookup "totalSupply" | throw "missing supply"
  let some (.scalar (.uint maxEpoch epoch)) ← lookup state "creditEpochs" | throw "missing epoch"
  let some (.list memos) ← lookup state "memos" | throw "missing memo list"
  unless maxSupply == uint128Max && maxEpoch == 2 ^ 64 - 1 do throw "counter type mismatch"
  return Lean.Json.mkObj [("amount", Lean.toJson (toString amount)),
    ("requestedEpoch", Lean.toJson requestedEpoch), ("accepted", Lean.toJson accepted),
    ("supply", Lean.toJson (toString supply)), ("epoch", Lean.toJson epoch),
    ("memos", Lean.toJson memos.length)]

private def requests : List (Nat × Nat) := [(10, 1), (7, 1), (7, 2), (uint128Max, 3), (1, 3)]

def replay : Except String Lean.Json := do
  let mut state ← registered
  let mut rows := #[]
  for ((amount, epoch), ordinal) in requests.zipIdx do
    let env ← inputs state amount epoch ordinal
    let result := mintEntry.run testContext env state
    match result with
    | .ok (_, next) => state := next
    | .error message =>
      -- If either negative case fails earlier, the differential result is invalid.
      unless message == "state transition guard failed" ||
          message == "scalar conversion exceeds unsigned bound" do
        throw "unexpected mint rejection"
    rows := rows.push (← observe state amount epoch result.isOk)
  return .arr rows

end MintSequence

def main : IO Unit := do
  IO.println (← IO.ofExcept MintSequence.replay).compress
