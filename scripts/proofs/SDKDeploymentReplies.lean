import proofs.SDKApprovalIdentity
import proofs.SDKDeploymentReceipt
import Noctium.EntryPointHash
import Lean

namespace SDKDeploymentReplies

open Lean Noctium.SDKDeploymentReceipt Noctium.SDKReceiptIdentity

def record := "docs/development/k7-host-recovery-receipt.json"
def operation := "TypedWitness.ScalarWitness.claim"

def natural (raw : Json) (name : String) : Except String Nat := do
  let text ← raw.getObjValAs? String name
  let some value := text.toNat? | throw s!"{name} is not a height"
  unless toString value == text && value < 2 ^ 64 do throw s!"{name} is not a canonical height"
  return value

def digest (raw : Json) (name : String) : Except String String := do
  let text ← raw.getObjValAs? String name
  unless text.length == 64 && text.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw s!"{name} is not a digest"
  return text

def row (raw : Json) (event : String) : Except String Row := do
  unless (← raw.getObjValAs? String "event") == event do throw s!"expected a {event} receipt"
  return ⟨⟨event, ← digest raw "transactionId", ← digest raw "contractAddress",
      ⟨(← natural raw "height").toUInt64, ← digest raw "blockHash",
        ← digest raw "contractStateSha256"⟩,
      ← digest raw "extrinsicHash", (← raw.getObjValAs? Nat "extrinsicIndex").toUInt32⟩,
    ⟨(← natural raw "finalizedHeight").toUInt64, ← digest raw "finalizedHash"⟩⟩

structure Reply where
  included : Inclusion
  bytes : Nat
  state : String

def finalized (raw state : Json) (event : String) : Except String Reply := do
  unless (← raw.getObjValAs? String "event") == s!"Contract{event}" &&
      (← raw.getObjValAs? String "outcome") == "TxApplied" do
    throw s!"the node finalized no {event}"
  return ⟨⟨event, ← digest raw "transactionId", ← digest raw "contractAddress",
      ⟨(← raw.getObjValAs? Nat "height").toUInt64, ← digest raw "blockHash",
        ← digest raw "stateSha256"⟩,
      ← digest raw "extrinsicHash", (← raw.getObjValAs? Nat "extrinsicIndex").toUInt32⟩,
    ← state.getObjValAs? Nat "bytes", ← digest state "sha256"⟩

def node (replies : List Reply) : Node where
  tip := (replies.map (·.included.snapshot.height)).foldl max 0
  block height := (replies.find? (·.included.snapshot.height == height)).map
    (·.included.snapshot.blockHash)
  verified transaction := (replies.find? (·.included.transaction == transaction)).map (·.included)
  cold address block := (replies.find? fun r =>
    r.included.address == address && r.included.snapshot.blockHash == block).map
      fun r => (r.bytes, r.state)

def accepted (n : Node) (p : Pair) :
    Except String (PLift (Authenticated n p.deployment ∧ Authenticated n p.call)) :=
  if h : audit n p = true then
    .ok ⟨((audit_iff n p).mp h).2.2⟩
  else .error "the node replies do not confirm the receipts"

def load (raw : Json) : Except String (List Pair × List Reply) := do
  let rust ← raw.getObjVal? "rust"
  let browser ← (← raw.getObjVal? "browserResult").getObjVal? "localnet"
  let states ← raw.getObjVal? "nodeStates"
  let transactions ← raw.getObjVal? "nodeTransactions"
  let mut pairs := []
  let mut replies := []
  for (host, receipts) in [("rust", rust), ("browser", browser)] do
    pairs := ⟨← row (← receipts.getObjVal? "deployment") "Deploy",
      ← row (← receipts.getObjVal? "receipt") "Call"⟩ :: pairs
    for (name, event) in [("deployment", "Deploy"), ("call", "Call")] do
      replies := (← finalized (← (← transactions.getObjVal? host).getObjVal? name)
        (← (← states.getObjVal? host).getObjVal? name) event) :: replies
  return (pairs, replies)

def approval (raw : Json) : Except String (String × String) := do
  let rust ← raw.getObjVal? "rust"
  let request ← rust.getObjVal? "approvalRequest"
  unless (← request.getObj?).size == 2 do throw "the approval request has other fields"
  let attempt ← request.getObjValAs? String "attemptId"
  let address ← request.getObjValAs? String "contractAddress"
  unless Noctium.SDKApprovalIdentity.digest attempt &&
      Noctium.SDKApprovalIdentity.digest address do throw "the approval request has no digest"
  let deployed ← (← rust.getObjVal? "deployment").getObjValAs? String "contractAddress"
  unless address == deployed && attempt != address do
    throw "the approval request names another contract"
  return (attempt, address)

def approve (attempt address : String) : Except String Unit := do
  let subject : Noctium.SDKApprovalIdentity.Subject :=
    ⟨"midnight-ledger-10-zkir-4.0.0-rc.2", attempt, address, "Call"⟩
  let request : Noctium.SDKApprovalIdentity.Request :=
    ⟨subject, 1, "1", "approval.sign.v1", "signer", 0⟩
  let result := Noctium.SDKApprovalIdentity.run subject "prepare" [] request .clear (some false)
    (some request)
  unless decide (result = ⟨["1"], [.ask (Noctium.SDKApprovalIdentity.prompt request)]⟩) do
    throw "the approval model did not ask once"

def changes : List (Reply → Reply) := [
  fun r => {r with bytes := r.bytes + 1},
  fun r => {r with state := r.included.transaction},
  fun r => {r with included := {r.included with address := r.included.transaction}},
  fun r => {r with included := {r.included with extrinsicHash := r.included.transaction}},
  fun r => {r with included := {r.included with extrinsicIndex := r.included.extrinsicIndex + 1}},
  fun r => {r with included := {r.included with transaction := r.included.address}},
  fun r => {r with included := {r.included with snapshot :=
    {r.included.snapshot with blockHash := r.included.transaction}}},
  fun r => {r with included := {r.included with snapshot :=
    {r.included.snapshot with height := r.included.snapshot.height + 1}}}]

def check (raw : Json) : Except String Unit := do
  let (attempt, address) ← approval raw
  approve attempt address
  let (pairs, replies) ← load raw
  let [first, second] := pairs | throw "expected two hosts"
  for pair in pairs do
    let _ ← accepted (node replies) pair
    for included in [pair.deployment.included, pair.call.included] do
      let absent := replies.filter (·.included.transaction != included.transaction)
      if audit (node absent) pair then throw "accepted a transaction that the node does not hold"
  if audit (node replies) ⟨first.deployment, second.call⟩ then throw "accepted crossed hosts"
  for change in changes, index in [0:changes.length] do
    if audit (node (replies.map change)) first then throw s!"accepted changed node reply {index}"

end SDKDeploymentReplies

open SDKDeploymentReplies in
def main (args : List String) : IO Unit := do
  let [directory] := args | throw (IO.userError "expected the ScalarWitness directory")
  let raw ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile record))
  for (suffix, field) in [("zkir", "bundleCircuitSha256"), ("impact.json", "bundleImpactSha256")] do
    let bytes ← IO.FS.readBinFile (System.FilePath.mk directory / s!"{operation}.{suffix}")
    unless Noctium.EntryPointHash.sha256Hex bytes == (← IO.ofExcept (digest raw field)) do
      throw (IO.userError s!"the recorded run used another {operation}.{suffix}")
  IO.ofExcept (check raw)
  IO.println "The approval named the deployed contract. The node confirmed four transactions of the contract compiled now"
