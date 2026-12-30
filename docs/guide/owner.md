# An owner and a transfer

Mint 45 tokens for Alice. Send 15 to Bob, then send all 15 back. Try the first transfer again with Bob’s secret. Even with Alice’s public account and enough tokens, Bob must fail.

Deployment status: needs evidence. This example tracks public balances inside one contract. No wallet coins move.

Keep the faucet for the [next proof](proof.md). Start from inside `Faucet`. For a standalone exercise, start in an empty folder. Skip `cd ..`, `cd ../Faucet` and the later `cd ../Owned`.

```sh
cd ..
noctium new Owned
cd Owned
```

For delegated spending, try [a two-key allowance](allowance.md).

## Who gets to spend?

An account is the SHA-256 hash of a private 32-byte secret. The person who deploys the contract supplies the hash of the owner’s secret once. The `sealed` cell holds this public hash. For a transfer, the contract checks the hash of the caller’s secret against the same `sender` key used for the debit. Even the owner must supply a secret with this hash to spend Alice’s tokens. The contract checks no signature.

Replace `Owned/Contract.lean` with the [contract](../../examples/Owned/Contract.lean).

```lean
import Noctium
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
    when add(before, amount) <= 4294967295 insert balances[to] := cast(UInt 32, add(old, amount))
    when add(before, amount) <= 4294967295 write supply := cast(UInt 32, add(before, amount))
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

`UInt 32` stores up to 4,294,967,295. The sum in the mint check uses a wider type. The assertion rejects overflow. The two write guards keep replay from converting an overflowing sum to 32 bits before checking the assertion.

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

private def checkBooks (s : Snapshot Mine) (alice bob : Nat) : Check Unit := do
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
    discard (refuse (← start) "not the owner" (mint 2 2 40)),
  unit "largest and zero transfer" do
    let a ← call (← start) (mint 1 2 4294967295)
    let b ← call a (send 2 2 3 4294967295)
    checkBooks b 0 4294967295
    checkBooks (← call b (send 2 2 3 0)) 0 4294967295,
  unit "third account" do
    let a ← call (← start) (mint 1 4 7)
    let b ← call a (mint 1 2 40)
    let c ← call b (send 2 2 3 15)
    unless Mine.balances b (account 4) == some 7 && Mine.balances b (account 3) == none do
      throw "the mint changed another account"
    unless Mine.balances c (account 4) == some 7 && Mine.balances c (account 2) == some 25 &&
        Mine.balances c (account 3) == some 15 && Mine.supply c == some 47 do
      throw "the transfer changed another account"
]
```

```sh
noctium check Contract.lean
noctium test
cd ../Faucet
```

Look for eight passing tests and `PASS compiled circuit replay (19 calls)`. Mint accepts nine calls and refuses two. Transfer accepts five and refuses three. In `send 3 2 3 15`, Bob supplies his own secret and tries to move 15 of Alice’s 40 tokens. With 2 as the first argument the contract accepts the transfer, so the test must then expect success. The overflow test fills Alice’s balance, then tries to mint one token to a new account. Only the supply would overflow.

## Check the rule

From a repository checkout with Noctium built, run `bash tests/owned.sh` to check the example and repeat the missing-check experiment.

The [Lean proof](../../examples/Owned/Proof.lean) checks the order of the contract’s reads, assertions and writes, and its inputs, returns and state. `transferAuthorized` proves every accepted source transfer passed the hash comparison. Remove the line containing `"wrong spender"` from the example and the wrong-spender test reports an accepted call. Lean also rejects `transferShape`, which the authorization proof needs. Restore the line before continuing.

Proved for the source contract, for the deployment and every accepted call after it:

- A deployment succeeds for every owner hash of 32 bytes and refuses every other value. The ledger then holds exactly that hash, a supply of zero and no balances (`firstState`). State this for your own contract too, [as the next page shows](proof.md): without it, a constructor that stores another owner passes every other theorem here.
- Only a secret whose hash is the stored owner can mint (`mintAuthorized`). No call changes the owner (`ownerKept`).
- A mint raises the supply and the total balance by the requested amount (`mintSound`).
- A transfer takes the amount from the sender and gives it to a different receiver. The sender had enough, and no other balance changes (`transferMoves`).
- A mint succeeds exactly when the secret is the owner's and the new supply still fits in 32 bits (`mintAllowed`). A transfer succeeds exactly when the secret is the sender's, the receiver is another account, and the sender has a balance that covers the amount (`transferAllowed`). Both are for inputs of the right size. Every other such call is refused.
- After deployment and any accepted calls, the balances add up to the supply (`alwaysBalanced`).

Not proved:

- That the circuit you compile follows these rules. The repository [joins its own compiled Owned files](../compatibility/compositions.md#plan-file) to them, under [stated assumptions about Midnight](../trust.md#our-models-of-midnight). The commands on this page do not run that check.
- That nobody finds a second secret with the same hash, or that the owner keeps the secret private.
- That Midnight’s prover and ledger work as expected, or that a deployed contract uses these files.

The same command plants ten faults in copies of the contract, such as an open mint, a reversed transfer and a sender who cannot spend the whole balance. Each fails the proof, even after the expected list of operations is changed to match the fault. Two more faults are in the constructor: one replaces a chosen owner, one refuses everybody. Only `firstState` fails for them. The tests do not notice the first one.

## Repeat with the installed tools

Skip this section to continue with the faucet. Otherwise return to the sibling `Owned` directory. Save the linked [Lean proof](../../examples/Owned/Proof.lean) as `Proof.lean` beside `Contract.lean`. Review all three sources first. The following commands use the Lean compiler inside the installation from the [start page](README.md).

```sh
cd ../Owned
export kit="$HOME/noctium-macos-arm64"
export LEAN_PATH=".:$kit/noctium/.lake/build/lib/lean"
"$kit/toolchain/bin/lean" -o Contract.olean Contract.lean
"$kit/toolchain/bin/lean" Proof.lean
```

A successful proof check prints no errors. Remove only the assertion ending in `"wrong spender"` from Contract.lean. Run the test again and expect “actual: accepted”. Repeat both Lean commands above. Rebuilding Contract.olean matters because the proof imports the compiled module. Expect an error about `transfer.effectGuards = transferGuards`. Restore the assertion, repeat both Lean commands and rerun the eight tests before continuing.

## Prove one transfer offline

First [fetch or import the six proving files](README.md). Run `noctium parameters check` before disconnecting. Use the fourth call of the first test. Bob sends 15 back to Alice. Both accounts exist, so every guarded operation runs. The installed proof tool requires one accepted call with no skipped operations. Start with a fresh output directory. Keep the two exports above in this shell.

```sh
rm -f return.json &&
noctium compile Contract.lean &&
noctium cost build/noctium &&
"$kit/toolchain/bin/lean" -o Contract.olean Contract.lean &&
cp Tests.lean Return.lean &&
cat >> Return.lean <<'LEAN' &&

#eval do
  let some first := tests.head? | throw (IO.userError "missing first test")
  let (_, rows) ← IO.ofExcept (first.check.run #[])
  let some row := rows[3]? | throw (IO.userError "missing return transfer")
  IO.FS.writeFile "return.json" (Lean.Json.arr #[row.json]).compress
LEAN
"$kit/toolchain/bin/lean" Return.lean &&
NOCTIUM_OFFLINE=1 noctium prove-one build/noctium < return.json
```

Expect a pass for `Mine.transfer`, the SHA-256 digest of its native circuit file and rejection of a changed commitment. This proves one call from a supplied starting state. No node checked the balances. Keep return.json private. The file contains the test secret.

## Give a reviewer a separate copy

Use these answers in Brief.json for the offline exercise. Use only the public test keys from this page.

```json
{
  "purpose": "Check mint authority and spending from the named account",
  "actors": "Owner, Alice and Bob",
  "assets": "Public test balances inside Mine",
  "privilegedRoles": "Only the owner mints",
  "circuitReplacement": "Undecided, no deployment",
  "privacy": "Public accounts, amounts and balances",
  "knownRisks": "Everyone knows the example secrets",
  "outOfScope": "Real assets and ledger settlement",
  "securityContact": "Local exercise author"
}
```

Review the named files before sharing. Create a fresh sibling folder so the copy survives removal of the project.

```sh
noctium report . --pack ../OwnedReview --public Contract.lean Tests.lean Proof.lean
cd ../OwnedReview
shasum -a 256 report.json
noctium report . --check report.json
```

Expect `Verification report matches local evidence.` Compare the digest independently as described in [review](audit.md). The check recompiles Proof.lean and repeats the tests. These theorems have no registered operation policy. The pack omits the offline proof run, deployment receipt and verifier keys. Return to the sibling Faucet directory for the next page.

[Next, prove a rule about the faucet](proof.md)
