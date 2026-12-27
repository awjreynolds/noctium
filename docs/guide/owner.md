# An owner and a transfer

Keep the faucet for the proof on page 6. Start a second project from inside `Faucet`.

```sh
cd ..
noctium new Owned
cd Owned
```

Only the owner mints. Each mint or transfer moves at most 50 tokens. The owner cell is public, so store the hash of a secret and keep the secret private. `sealed` fixes the hash at deployment. For a real key, use 32 random bytes. The repeated bytes below are for tests only.

Anyone chooses the sender here. A public account number proves no right to spend. Use this example to learn balance updates. Keep real funds out.

Replace `Owned/Contract.lean` with this file.

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit mintInputs where
  private secret : Bytes32
  public to : UInt 8
  public amount : UInt 16
end

noctium_circuit transferInputs where
  public sender : UInt 8
  public receiver : UInt 8
  public amount : UInt 16
end

noctium_contract Mine where
  sealed cell owner : Bytes32
  cell supply : UInt 32
  map balances : UInt 8 => UInt 32
  constructor(ownerHash : Bytes32) where
    initialize owner := ownerHash
    initialize supply := 0
  end
  entry mint uses mintInputs where
    read owner as expected
    read supply as before
    assert eq(persistentHash32(secret), expected), "not the owner"
    assert amount <= 50, "over the limit"
    member balances[to] as known
    when known read balances[to] as old
    insert balances[to] := cast(UInt 32, add(old, amount))
    write supply := cast(UInt 32, add(before, amount))
  end
  entry transfer uses transferInputs where
    assert amount <= 50, "over the limit"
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

Both reads see the starting balances. With 40 in account 7, sending 10 to account 7 would write 30 and then 50 to the same key. `boolNot(eq(sender, receiver))` rejects the call before either write. A new receiver starts at zero. A sender needs an existing balance.

Replace `Owned/Tests.lean` with this file. The constructor takes the SHA-256 hash of the 32 test bytes. Mint takes the bytes themselves. The first test changes every byte from 7 to 8 and expects `not the owner`. With the right key, 51 fails and 50 succeeds.

```lean tests
import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Mine

private def key : List Nat := List.replicate 32 7

private def ownerHash : List Nat :=
  [75, 176, 111, 142, 78, 58, 119, 21,
   210, 1, 213, 115, 208, 170, 66, 55,
   98, 229, 93, 171, 214, 26, 44, 2,
   39, 143, 165, 108, 198, 210, 148, 224]

private def start := Mine.deploy (ownerHash := ownerHash)

private def mint (secret : List Nat) (amount : Nat) :=
  Mine.mint (secret := secret) (to := 7) (amount := amount)

private def transfer (sender receiver amount : Nat) :=
  Mine.transfer (sender := sender) (receiver := receiver) (amount := amount)

private def balance (s : Snapshot) (account : Nat) (expected : Option Nat) : Check Unit := do
  unless Mine.balances s account == expected do throw s!"wrong balance for {account}"

def tests : List Test := [
  unit "owner and limit" do
    let a ← refuse (← start) "not the owner" (mint (List.replicate 32 8) 40)
    let b ← refuse a "over the limit" (mint key 51)
    balance b 7 none
    let c ← call b (mint key 50)
    let d ← call c (mint key 10)
    balance d 7 (some 60)
    unless Mine.supply d == some 60 do throw "wrong supply"
    let e ← refuse d "over the limit" (transfer 7 8 51)
    balance e 7 (some 60),
  unit "transfer" do
    let a ← call (← start) (mint key 40)
    let b ← call a (transfer 7 8 15)
    balance b 7 (some 25)
    balance b 8 (some 15)
    let c ← refuse b "insufficient balance" (transfer 7 8 26)
    let d ← call c (transfer 8 7 15)
    balance d 7 (some 40)
    balance d 8 (some 0),
  unit "self transfer" do
    let a ← call (← start) (mint key 40)
    let b ← refuse a "same account" (transfer 7 7 10)
    balance b 7 (some 40)
]
```

```sh
noctium check Contract.lean
noctium test
cd ../Faucet
```

Expect three passing tests and `PASS compiled circuit replay (11 calls)`. The self transfer must leave 40 in account 7. To see the bug, remove the “same account” assertion in `Owned/Contract.lean` and run `noctium test` from the `Owned` directory. Look for `expected refusal: same account, actual: accepted`. Restore the assertion and return to `Faucet`.

[Next, prove a rule about the faucet](proof.md)
