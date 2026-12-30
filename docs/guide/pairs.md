# Test a vault and a token in one transaction

In Solidity a user approves the vault, and the vault calls `token.transferFrom`. On Midnight the vault cannot run the token. The transaction holds two calls side by side. The vault claims one exact call of the token, and the ledger refuses the transaction if that call is missing. A pair test runs both calls and compares them with the offline ledger rules.

Use a separate project. Save the two contracts as `Contract.lean`.

```lean pair
import Noctium
open scoped Noctium

noctium_circuit approval where
  private secret : Bytes32
  public owner : Bytes32
  public spender : Bytes32
  public amount : UInt 32
end

noctium_circuit movement where
  private holder : Bytes32
  private receiver : Bytes32
  private amount : UInt 32
end

noctium_contract Token where
  map balances : Bytes32 => UInt 32
  tree limits : Bytes32 => Bytes32 => UInt 32
  constructor(founder : Bytes32, supply : UInt 32) where
    insert balances[founder] := supply
  end
  entry approve uses approval where
    assert eq(persistentHash32(secret), owner), "wrong owner"
    member limits[owner] as known
    when boolNot(known) insertDefault limits[owner]
    insert limits[owner][spender] := amount
  end
  entry transferFrom uses movement arguments [holder, receiver, amount] where
    requireContractCaller(disclose(receiver))
    member limits[disclose(holder)] as known
    when known member limits[disclose(holder)][disclose(receiver)] as listed
    when listed read limits[disclose(holder)][disclose(receiver)] as allowed
    assert amount <= allowed, "allowance"
    member balances[disclose(holder)] as funded
    when funded read balances[disclose(holder)] as held
    member balances[disclose(receiver)] as listing
    when listing read balances[disclose(receiver)] as into
    assert boolNot(eq(holder, receiver)), "same account"
    assert amount <= held, "balance"
    assert add(into, amount) <= 4294967295, "overflow"
    if disclose(boolAnd(listed, amount <= allowed)) then {
      insert limits[disclose(holder)][disclose(receiver)] := disclose(sub(allowed, amount))
    } else {
    }
    when disclose(amount <= held) insert balances[disclose(holder)] := disclose(sub(held, amount))
    when disclose(add(into, amount) <= 4294967295) insert balances[disclose(receiver)] := disclose(cast(UInt 32, add(into, amount)))
  end
  entry transfer uses movement arguments [holder, receiver, amount] where
    requireContractCaller(disclose(holder))
    member balances[disclose(holder)] as funded
    when funded read balances[disclose(holder)] as held
    member balances[disclose(receiver)] as listing
    when listing read balances[disclose(receiver)] as into
    assert boolNot(eq(holder, receiver)), "same account"
    assert amount <= held, "balance"
    assert add(into, amount) <= 4294967295, "overflow"
    when disclose(amount <= held) insert balances[disclose(holder)] := disclose(sub(held, amount))
    when disclose(add(into, amount) <= 4294967295) insert balances[disclose(receiver)] := disclose(cast(UInt 32, add(into, amount)))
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
  map credits : Bytes32 => UInt 32
  constructor(token : Bytes32) where
    initialize tokenAddress := token
  end
  entry deposit uses request where
    read tokenAddress as token
    readSelf as vault
    assert eq(persistentHash32(secret), user), "wrong user"
    member credits[user] as known
    when known read credits[user] as old
    assert add(old, amount) <= 4294967295, "overflow"
    claimContractCall(token, disclose(callCommitment(Token, "transferFrom", opening, [user, vault, amount], [])))
    when add(old, amount) <= 4294967295 insert credits[user] := cast(UInt 32, add(old, amount))
  end
  entry withdraw uses request where
    read tokenAddress as token
    readSelf as vault
    assert eq(persistentHash32(secret), user), "wrong user"
    member credits[user] as known
    when known read credits[user] as old
    assert amount <= old, "credit"
    claimContractCall(token, disclose(callCommitment(Token, "transfer", opening, [vault, user, amount], [])))
    when amount <= old insert credits[user] := sub(old, amount)
  end
end
```

- The vault owns its tokens. Its account in the token is its own contract address, from `readSelf`. No person holds a secret for it.
- `requireContractCaller` takes the place of `msg.sender` for a contract. `transferFrom` moves tokens only to the contract that calls it, within the limit from `approve`. `transfer` moves tokens only out of the contract that calls it. Without these lines anyone could take the tokens of the vault.
- A person has no address here. The account of a person is the hash of a secret. The person proves that they know the secret.

Save the tests as `Tests.lean` and run `noctium test`.

```lean pair tests
import Contract
import Noctium.Testing.Pair

open Noctium.Testing
test_interface Token
test_interface Vault

private def secret (n : Nat) := List.replicate 32 n
private def account (n : Nat) :=
  (Noctium.EntryPointHash.sha256Bytes ⟨((secret n).map UInt8.ofNat).toArray⟩).map UInt8.toNat

private def user := account 1
private def vault := List.replicate 32 5

private def approve (amount : Nat) :=
  Token.approve (secret := secret 1) (owner := user) (spender := vault) (amount := amount)
private def pull (amount : Nat) :=
  Token.transferFrom (holder := user) (receiver := vault) (amount := amount)
private def pay (amount : Nat) :=
  Token.transfer (holder := vault) (receiver := user) (amount := amount)
private def deposit (amount opening : Nat) :=
  Vault.deposit (secret := secret 1) (opening := opening) (user := user) (amount := amount)
private def withdraw (who amount opening : Nat) :=
  Vault.withdraw (secret := secret who) (opening := opening) (user := user) (amount := amount)

private def start : Check (PairState Vault Token) := do
  let token ← atAddress (List.replicate 32 4) (Token.deploy (founder := user) (supply := 100))
  let first ← atAddress vault (Vault.deploy (token := token.address))
  pair first token

private def books (p : PairState Vault Token) (credit held kept : Nat) : Check Unit := do
  unless Vault.credits p.left user == some credit do throw "wrong credit"
  unless Token.balances p.right user == some held do throw "wrong user balance"
  unless Token.balances p.right vault == some kept do throw "wrong vault balance"

def tests : List Test := [
  unit "deposit and withdraw" do
    let p ← callRight (← start) (approve 30)
    let p ← callPair p (deposit 20 11) (leg 11 (pull 20))
    books p 20 80 20
    let p ← refusePair p "unmatched claim: no call" (deposit 5 12) missing
    let p ← refusePair p "unmatched claim: arguments" (deposit 5 12) (leg 12 (pull 4))
    let p ← refusePair p "Token.transferFrom: allowance" (deposit 11 12) (leg 12 (pull 11))
    let p ← refuseRight p "Token.transfer: wrongCaller" (pay 20)
    let p ← refusePair p "Vault.withdraw: wrong user" (withdraw 2 15 13) (leg 13 (pay 15))
    let p ← refusePair p "Vault.withdraw: credit" (withdraw 1 21 13) (leg 13 (pay 21))
    books p 20 80 20
    let p ← callPair p (withdraw 1 15 13) (leg 13 (pay 15))
    books p 5 95 5,
  unit "token alone" do
    let token ← Token.deploy (founder := user) (supply := 100)
    let token ← call token (approve 20)
    discard (refuse token "wrong owner"
      (Token.approve (secret := secret 2) (owner := user) (spender := vault) (amount := 20)))
]
```

- `account 1` is the hash of the test secret 1, as in the contract. `vault` is the address that the test gives to the vault.
- `atAddress` gives a fresh deployment an address of your choice. `pair` puts the claiming contract first. In the result, `left` is the vault and `right` is the token.
- `callPair` sends both calls and expects success. `leg 11` adds the token call with the opening 11. The opening is a secret number that hides the arguments of the token call. In an application the user’s program draws a new random number for each pair and gives it to both calls. The vault takes it as its input `opening`. A repeated number lets others see that two calls are equal. The test does not warn about it.
- `callRight` and `callLeft` send one call of one contract without the other, as `approve` here. `refuseRight` and `refuseLeft` expect a refusal.
- `refusePair` expects a refusal of the whole transaction. Both books and both wallets stay as they were. Go on with the state that it returns. `missing` leaves the token call out.

## Text of a refusal

| Text | Who refuses |
| --- | --- |
| `"Token.transferFrom: allowance"`, a contract, an entry and an assertion message | The circuit of that call, or the offline ledger rules before the circuit for the names [of these three operations](testing.md#refusals-that-come-from-the-ledger) |
| `"Token.transfer: wrongCaller"` | The offline ledger rules, because `requireContractCaller` names another contract. The name is reserved. |
| `"unmatched claim: no call"` | The offline ledger rules, because the claimed call is missing |
| `"unmatched claim: arguments"` | The offline ledger rules, because the claim and the call differ there. The other parts are `address`, `selector`, `opening` and `results`. Write several as `"unmatched claim: opening, arguments"`. |
| `"duplicate claim"` | The offline ledger rules, because the vault made the same claim twice |

Always check both books, as `books` does here. A claim says that the token call happened with these arguments and results. It does not say that tokens moved. If the token returns `false` and the vault claims `false`, the ledger accepts both calls.

`PASS unit deposit and withdraw` appears after both circuits and the offline ledger rules agree with every step.

## What the command changes

The command then takes up to four accepted steps of each kind and changes values in the vault call and in the token call. If the new claim still names the same entry of the token, it also builds the token call that the claim describes, as an attacker would. It does not build a call of another entry. Read these lines for each pair.

| Line | Meaning |
| --- | --- |
| `child arguments from the changed claim: 6 tried, 2 valid` | The vault claimed other arguments and the token call followed them. The numbers vary. |
| `child address from the changed claim` | The vault claimed a contract at another address. If this is valid, the caller of the vault chooses the token. An attacker can bring an own one. |
| `child without the parent: 1 tried, 0 valid` | The token call was sent alone. If this is valid, anyone can make it. For `mint` that is a fault. |
| `block time` | Both calls ran at other times. |
| `valid with another value: parent.amount and child.amount` | Both amounts changed together, and the source of both contracts allows it. Ask for each such line whether you want it. |
| `one claim for different values, with another book: parent.amount` | Two values gave the same token call but different vault books. Check that the user cannot get more credit for the same tokens. |
| `child calls left out: 1 (the claim names another entry): parent.rented` | The claim changed, but no token call was built for it. The line gives the number, the reason and the changed values. Write a pair test for the other entry. |
| `NOT TRIED` | This has no verdict, for the reason in the line. With `not judged`, the source and the compiled call both refuse, but for different reasons or at different places. Often a read or a subtraction needs a guard with `when`. |

The test fails with `credits without a call: parent.amount` if a changed vault call makes no claim and still writes its book. It also fails if a circuit or the ledger disagrees with the source. These changes are samples. A fault that starts at an amount that nobody tried stays hidden, so test your limits by name.

## What a pair test does not cover

A pair test makes no proof, uses no verifier key, pays no fee and starts no node. It needs `claimContractCall`. A typed call, `call target.pay(...)`, does not run in a test yet. A pair has one parent and one child. A second child, a child that calls again, two calls of the same contract and coins are not covered. A refusal shows only the first rule that failed. The report counts pair tests apart from the tests of one contract.

[Next, try an owner and a transfer](owner.md)
