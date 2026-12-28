# An owner and a transfer

Mint 45 tokens for Alice. Send 15 to Bob, then send all 15 back. Try the first transfer again with Bob’s secret. Even with Alice’s public account and enough tokens, Bob must fail.

Deployment status: needs evidence. This example tracks public balances inside one contract. No wallet coins move.

Keep the faucet for the [next proof](proof.md). Start from inside `Faucet`.

```sh
cd ..
noctium new Owned
cd Owned
```

## Who gets to spend?

An account is the SHA-256 hash of a private 32-byte secret. The owner sets the mint authority once at construction. The `sealed` cell holds the public hash. For a transfer, the contract checks the hash of the caller’s secret against the same `sender` key used for the debit. Even the owner needs Alice’s secret to spend Alice’s tokens.

Replace `Owned/Contract.lean` with the [contract](../../examples/Owned/Contract.lean).

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit mintInputs where
  private secret : Bytes32
  public to : Bytes32
  public amount : UInt 32
end

noctium_circuit transferInputs where
  private secret : Bytes32
  public sender : Bytes32
  public receiver : Bytes32
  public amount : UInt 32
end

noctium_contract Mine where
  sealed cell owner : Bytes32
  cell supply : UInt 32
  map balances : Bytes32 => UInt 32
  constructor(ownerHash : Bytes32) where
    initialize owner := ownerHash
    initialize supply := 0
  end
  entry mint uses mintInputs where
    read owner as expected
    read supply as before
    assert eq(persistentHash32(secret), expected), "not the owner"
    assert add(before, amount) <= 4294967295, "supply overflow"
    member balances[to] as known
    when known read balances[to] as old
    insert balances[to] := cast(UInt 32, add(old, amount))
    write supply := cast(UInt 32, add(before, amount))
  end
  entry transfer uses transferInputs where
    assert eq(persistentHash32(secret), sender), "wrong spender"
    assert boolNot(eq(sender, receiver)), "same account"
    read balances[sender] as held
    assert amount <= held, "insufficient balance"
    member balances[receiver] as listed
    when listed read balances[receiver] as into
    when amount <= held insert balances[sender] := sub(held, amount)
    insert balances[receiver] := cast(UInt 32, add(into, amount))
  end
end
```

A missing receiver starts at zero. A sender needs an existing balance. Both reads happen before either write. Without the self-transfer check, sending 10 from Alice to herself with 40 in her account would write 30, then 50.

`UInt 32` stores up to 4,294,967,295. The sum in the mint check uses a wider type. The contract checks the limit before converting back to 32 bits.

## Try both keys

Replace `Owned/Tests.lean` with the [tests](../../examples/Owned/Tests.lean). The numbers 1, 2 and 3 stand for the owner, Alice and Bob. Each test key repeats one byte 32 times. Anyone reading this page knows all three secrets. Use independent random secrets outside tests.

```lean tests
import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Mine

private def key (byte : Nat) := List.replicate 32 byte

private def account (byte : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((key byte).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def start := Mine.deploy (ownerHash := account 1)

private def mint (signer recipient amount : Nat) :=
  Mine.mint (secret := key signer) (to := account recipient) (amount := amount)

private def send (signer sender receiver amount : Nat) :=
  Mine.transfer (secret := key signer) (sender := account sender)
    (receiver := account receiver) (amount := amount)

private def checkBooks (s : Snapshot) (alice bob : Nat) : Check Unit := do
  unless Mine.balances s (account 2) == some alice do throw "wrong Alice balance"
  unless Mine.balances s (account 3) == some bob do throw "wrong Bob balance"
  unless Mine.supply s == some (alice + bob) do throw "wrong supply"

def tests : List Test := [
  unit "mint and transfer" do
    let a ← call (← start) (mint 1 2 40)
    let b ← call a (mint 1 2 5)
    let c ← call b (send 2 2 3 15)
    checkBooks c 30 15
    checkBooks (← call c (send 3 3 2 15)) 45 0,
  unit "wrong spender" do
    let a ← call (← start) (mint 1 2 40)
    discard (refuse a "wrong spender" (send 3 2 3 15)),
  unit "insufficient balance" do
    let a ← call (← start) (mint 1 2 40)
    discard (refuse a "insufficient balance" (send 2 2 3 41)),
  unit "self transfer" do
    let a ← call (← start) (mint 1 2 40)
    discard (refuse a "same account" (send 2 2 2 10)),
  unit "supply overflow" do
    let a ← call (← start) (mint 1 2 4294967295)
    let b ← refuse a "supply overflow" (mint 1 3 1)
    unless Mine.supply b == some 4294967295 && Mine.balances b (account 3) == none do
      throw "overflow changed the books",
  unit "stranger mint" do
    discard (refuse (← start) "not the owner" (mint 2 2 40))
]
```

```sh
noctium check Contract.lean
noctium test
cd ../Faucet
```

Look for six passing tests. In `send 3 2 3 15`, Bob presents his own secret and tries to spend Alice’s 15 tokens. Change only the first argument to 2 and the transfer succeeds. The overflow test fills Alice’s balance, then tries to mint one token to a new account. Only the supply would overflow.

## Check the rule

From a repository checkout with Noctium built, run `bash tests/owned.sh` to check the example and repeat the missing-check experiment.

The [Lean proof](../../examples/Owned/Proof.lean) checks the order of the contract’s reads, assertions and writes. `transferAuthorized` proves every accepted source transfer passed the hash comparison. Remove the line containing `"wrong spender"` from the example and the wrong-spender test reports an accepted call. Lean also rejects `transferShape`, which the authorization proof needs. Restore the line before continuing.

`mintConserves` and `transferConserves` start with one row per account and supply equal to the sum of balances. Given the matching reads and successful evaluation of the write expressions, mint increases both totals by the same amount. Transfer between distinct accounts preserves the sum. The proof uses the source evaluator’s map update function. It assumes the read values match the map and does not prove the full sequence from deployment, the compiled circuit or a ledger transaction.

[Next, prove a rule about the faucet](proof.md)
