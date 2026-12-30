# Give a spender an allowance

Use a separate project. This example tracks permission to spend units. No tokens move. The owner sets a limit for one spender. Only the spender consumes the limit. Each caller supplies a private secret whose hash must match the public account.

Save this as `Contract.lean`. The first set creates the owner's inner map. Later sets replace only the selected spender's limit. Zero revokes permission and leaves the key present.

```lean allowance
import Noctium
open scoped Noctium

noctium_circuit permission where
  private secret : Bytes32
  public owner : Bytes32
  public spender : Bytes32
  public amount : UInt 32
end

noctium_contract Allowance where
  tree limits : Bytes32 => Bytes32 => UInt 32
  entry approve uses permission where
    assert eq(persistentHash32(secret), owner), "wrong owner"
    assert boolNot(eq(owner, spender)), "same account"
    member limits[owner] as known
    when boolNot(known) insertDefault limits[owner]
    insert limits[owner][spender] := amount
  end
  entry spend uses permission where
    assert eq(persistentHash32(secret), spender), "wrong spender"
    assert amount > 0, "zero"
    member limits[owner] as known
    when known member limits[owner][spender] as allowed
    when allowed read limits[owner][spender] as remaining
    assert amount <= remaining, "allowance"
    if amount <= remaining then {
      insert limits[owner][spender] := sub(remaining, amount)
    } else {
    }
  end
end
```

Save this as `Tests.lean`. The repeated bytes serve as test secrets only. Spending 6 from 10 leaves 4. The second request for 6 fails. A different spender still has 3 after the owner revokes the first allowance.

```lean allowance tests
import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Allowance

private def key (n : Nat) := List.replicate 32 n
private def account (n : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((key n).map UInt8.ofNat).toArray⟩).map UInt8.toNat
private def approve (who limit : Nat) :=
  Allowance.approve (secret := key 1) (owner := account 1) (spender := account who) (amount := limit)
private def spend (who n : Nat) :=
  Allowance.spend (secret := key who) (owner := account 1) (spender := account who) (amount := n)

def tests : List Test := [
  unit "allowance" do
    let initial ← Allowance.deploy
    let a ← call initial (approve 2 10)
    let b ← call a (approve 3 3)
    let c ← call b (spend 2 6)
    let d ← refuse c "allowance" (spend 2 6)
    let e ← call d (approve 2 0)
    let f ← refuse e "allowance" (spend 2 1)
    discard (call f (spend 3 3))
]
```

Run `noctium test`. Expect seven calls, five accepted and two refused.

[Back to the owner example](owner.md)
