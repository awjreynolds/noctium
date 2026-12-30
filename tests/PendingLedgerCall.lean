import Noctium.Semantics.PendingLedger
import Noctium.Testing
import tests.OrderedSiblingCalls

section
open scoped Noctium

noctium_circuit moveFunds where
  private secret : Bytes32
  private sender : Bytes32
  private receiver : Bytes32
  private amount : UInt 32
end

noctium_contract Token where
  map balances : Bytes32 => UInt 32
  constructor(founder : Bytes32) where
    insert balances[founder] := 100
  end
  entry transfer uses moveFunds arguments [sender, receiver, amount] where
    assert eq(persistentHash32(secret), sender), "wrong sender"
    assert amount > 0, "zero"
    assert boolNot(eq(sender, receiver)), "same"
    member balances[disclose(sender)] as funded
    when funded read balances[disclose(sender)] as held
    assert amount <= held, "balance"
    member balances[disclose(receiver)] as listed
    when listed read balances[disclose(receiver)] as into
    when disclose(amount <= held) insert balances[disclose(sender)] := disclose(sub(held, amount))
    insert balances[disclose(receiver)] := disclose(cast(UInt 32, add(into, amount)))
  end
end

noctium_circuit request where
  private secret : Bytes32
  private opening : Native
  public user : Bytes32
  public amount : UInt 32
end

noctium_contract Vault where
  sealed cell tokenAddress : Bytes32
  sealed cell custody : Bytes32
  map credits : Bytes32 => UInt 32
  constructor(target : Bytes32, keeper : Bytes32) where
    initialize tokenAddress := target
    initialize custody := keeper
  end
  entry deposit uses request where
    read tokenAddress as target
    read custody as keeper
    assert eq(persistentHash32(secret), user), "wrong user"
    assert boolNot(eq(user, keeper)), "same"
    assert amount > 0, "zero"
    member credits[user] as known
    when known read credits[user] as old
    assert add(old, amount) <= 4294967295, "overflow"
    claimContractCall(target, disclose(callCommitment(Token, "transfer", opening, [user, keeper, amount], [])))
    when add(old, amount) <= 4294967295 insert credits[user] := cast(UInt 32, add(old, amount))
  end
  entry withdraw uses request where
    read tokenAddress as target
    read custody as keeper
    assert eq(persistentHash32(secret), user), "wrong user"
    assert boolNot(eq(user, keeper)), "same"
    assert amount > 0, "zero"
    member credits[user] as known
    when known read credits[user] as old
    assert amount <= old, "excess"
    claimContractCall(target, disclose(callCommitment(Token, "transfer", opening, [keeper, user, amount], [])))
    when amount <= old insert credits[user] := sub(old, amount)
  end
end

end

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
