import Noctium.Testing
import tests.OrderedSiblingCalls
import tests.PairContracts

open Noctium (LedgerState PendingCallClaim bytesFieldChunk runEffectsPendingLedger Expr)
open Noctium.Testing

test_interface Vault
test_interface Token
test_interface OrderedSiblingCaller

private def key (n : Nat) := List.replicate 32 n

private def account (n : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((key n).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def candidateCall (action : Action contract) (state : LedgerState := {}) :=
  action.request.entry.runPendingLedger context action.request.inputs state

private def transferClaim (opening sender receiver amount : Nat) : PendingCallClaim :=
  ⟨0, key 4, Noctium.EntryPointHash.hash "transfer", [opening] ++
    [sender, receiver].flatMap (fun n => [0, 1].map fun i => bytesFieldChunk 32 i (account n)) ++ [amount]⟩

private def vaultTrial : Check Unit := do
  let v ← Vault.deploy (key 4) (account 3)
  let t ← Token.deploy (account 1)
  let deposit := Vault.deposit (key 1) 11 (account 1) 20
  let .error "reference evaluator does not execute cross-contract claims" :=
    deposit.request.entry.run context deposit.request.inputs v.ledger | throw "ordinary call"
  let a ← liftM (candidateCall deposit v.ledger)
  unless a.claims == #[transferClaim 11 1 3 20] &&
      Vault.credits {v with ledger := a.candidate} (account 1) == some 20 do throw "deposit"
  let move ← liftM (candidateCall (Token.transfer (key 1) (account 1) (account 3) 20) t.ledger)
  let token := {t with ledger := move.candidate}
  unless move.claims.isEmpty && Token.balances token (account 1) == some 80 &&
      Token.balances token (account 3) == some 20 do throw "transfer"
  let b ← liftM (candidateCall (Vault.withdraw (key 1) 15 (account 1) 5) a.candidate)
  unless b.claims == #[transferClaim 15 3 1 5] &&
      Vault.credits {v with ledger := b.candidate} (account 1) == some 15 do throw "withdraw"

#guard (vaultTrial.run' #[]).toOption.isSome

private def siblings (second : Nat) :=
  OrderedSiblingCaller.run (key 4) 11 2 3 second 2 3

private def siblingClaim (i opening : Nat) : PendingCallClaim :=
  ⟨i, key 4, Noctium.EntryPointHash.hash "advance", [opening, 2, 3]⟩

#guard match candidateCall (siblings 11) with
  | .ok result => result.claims == #[siblingClaim 0 11, siblingClaim 1 11]
  | _ => false

#guard match candidateCall (siblings 17) with
  | .ok result => result.claims == #[siblingClaim 0 11, siblingClaim 1 17] &&
      result.outputs == [("firstObserved", .native 3), ("secondObserved", .native 3)]
  | _ => false

private def guardedTrial (active : Bool) :=
  let call := (siblings 17).request
  runEffectsPendingLedger context call.entry.effects [some (.bool active), none] call.inputs {}

#guard match guardedTrial false with
  | .ok (_, _, claims) => claims == #[siblingClaim 0 17]
  | _ => false

private def unsupported (target : Expr (.bytes 32)) (commitment : Expr .native) (active := true) :=
  runEffectsPendingLedger context [.claimContractCall target (.bytes32Literal (key 2)) commitment]
    [some (.bool active)] [] {}

#guard (unsupported (.ref "absent") (.native 7) false).toOption.isSome
#guard (unsupported (.ref "absent") (.transientHash [.native 7])) matches
  .error "cannot evaluate call address"
#guard (unsupported (.bytes32Literal (key 4)) (.native 7)) matches
  .error "cannot evaluate call commitment: expected a terminal transient_hash for call commitment"
#guard (unsupported (.bytes32Literal (key 4)) (.transientHash [.ref "absent"])) matches
  .error "cannot evaluate call commitment: missing value 'absent'"
#guard (runEffectsPendingLedger context
  [.claimContractCall (.bytes32Literal (key 4)) (.ref "absent") (.transientHash [.native 7])]
  [] [] {}) matches .error "cannot evaluate call selector"
#guard (runEffectsPendingLedger context [] [none] [] {}) matches
  .error "effect guard metadata length mismatch"
