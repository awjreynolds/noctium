# Test a sequence of claims

Generated `sequences` and the localnet test runner lack native hash evaluation, so use a `unit` with `noctium test` for `poseidon2` or `transientHash`.

Replace `Tests.lean` with this file. The test interface reads the names and types from `Contract.lean`. Each call starts with the state returned by the previous step. Use synthetic private inputs. Each `UInt 8` input must lie between 0 and 255. A base of 300 fails before any contract rule runs. The local message reads `call input 2 'base': use a UInt from 0 through 255.`, followed by `claim(account=7)`. Keep real secrets out of tests.

Run `noctium test examples/PrivateClaim.lean` to test one file. For `Name.lean`, put the suite in `Name/Tests.lean` and import `Contract`.

Source tests and compiled replay share Midnight’s pinned native hash implementation for `poseidon2` and `transientHash`, so agreement checks the inputs and their order without independently verifying the hash algorithm. See the [fixed digest for domain 3 and inputs 42, 9](../../runtime/tests/validation.rs#L90) and the [Compact comparison](../development/transient-hash.md).

In a test, write a `Bytes32` as a list of 32 numbers from 0 to 255. For example, `List.replicate 32 7` gives 32 copies of the byte 7.

Each test must record at least one typed call, refusal or refused deployment. A test with only Lean assertions fails with `no typed calls recorded`. Here `==` compares values. In a contract use `eq(a, b)`.

- `private def` names a helper local to this file. `Nat` means a whole number starting at zero. `claim 7 9 3` passes three arguments in order.
- A `Snapshot Token` holds the current test state of `Token`. A call or a reader of another contract does not compile with it. `(← Token.deploy)` starts a fresh one from the constructor without contacting a node.
- `do` runs steps in order. `let a ← call ...` expects success and names the resulting state `a`. `refuse` checks the exact refusal text and returns the unchanged ledger and wallet state for the next step. The outputs of the previous call are cleared.
- `Option Nat` distinguishes a stored number such as `some 0` from a missing key, `none`.
- `Check Unit` describes a check with no useful return value on success. `unless` runs the following action only when the condition fails. `throw` ends the test with your message.

```lean
import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Token

private def claim (account base bonus : Nat) :=
  Token.claim (account := account) (base := base) (bonus := bonus)

private def balances (s : Snapshot Token) (left : Nat) (eight : Option Nat) : Check Unit := do
  unless Token.reserve s == some left do throw "wrong reserve"
  unless Token.balances s 7 == some 12 do throw "wrong balance for 7"
  unless Token.balances s 8 == eight do throw "wrong balance for 8"
  unless Token.balances s 9 == none do throw "unexpected account 9"

def tests : List Test := [
  unit "six claims" do
    let a ← call (← Token.deploy) (claim 7 9 3)
    balances a 88 none
    unless Token.claim.amount a == some 12 do throw "wrong payout"
    let b ← refuse a "already claimed" (claim 7 4 1)
    balances b 88 none
    let c ← refuse b "empty claim" (claim 8 0 0)
    balances c 88 none
    let d ← refuse c "reserve too low" (claim 8 88 1)
    balances d 88 none
    let e ← call d (claim 8 80 8)
    balances e 0 (some 88)
    let f ← refuse e "reserve too low" (claim 9 1 0)
    balances f 0 (some 88)
]
```

```sh
noctium test
noctium cost build/token-guide
```

Expect `PASS unit six claims` and `PASS compiled circuit replay (5 calls)`. The first checks the source and each refusal message. Only the source identifies the failed rule. Replay checks whether the circuit refused the call. The line `Token.claim compiled replay: 2 accepted, 3 refused by the circuit, 1 refused before the circuit` separates the duplicate claim from the five calls the circuit checked. Replay makes no proof and sends no transaction. Offline replay uses the published default ledger parameters, including before a local deployment. `noctium cost build/token-guide` reports circuit size in rows and `k`. Use the output directory from [the previous page](checks.md). Expect a line starting with `Token.claim rows=`. A live chain sets its own cost limits, so a call within the offline limit might exceed the live limit. The output reader `Token.claim.amount` returns the last successful claim’s payout. After a refusal the reader returns `none`.

| Account | Base + bonus | Expected result | Reserve | Balances after the call |
| --- | --- | --- | --- | --- |
| 7 | 9 + 3 | Accept | 88 | 7 holds 12 |
| 7 | 4 + 1 | already claimed | 88 | 7 holds 12 |
| 8 | 0 + 0 | empty claim | 88 | 8 absent |
| 8 | 88 + 1 | reserve too low | 88 | 8 absent |
| 8 | 80 + 8 | Accept | 0 | 7 holds 12, 8 holds 88 |
| 9 | 1 + 0 | reserve too low | 0 | 9 absent |

Check both balances and the reserve after a refusal. The retry for 8 catches a failed call leaving a key behind. The exact payout catches a strict less-than check.

## Run one test

In the starter project, `noctium test --match "after stale"` selects one of three tests, `retry after stale update`. Names must contain this text exactly, including case and spaces. Empty text and no matches fail. Use the name you wrote for a sequence, without its seed or statistics. Omit selectors for coverage, reports and saved evidence.

Filtering changes which accepted calls come first, so the four-call sample per operation might reveal a failure the full run missed.

## When a build passes but tests never start

`noctium test` checks replay support for the whole project before any source test runs. Even an entry outside your test sequence counts. After `PASS build`, look for `PASS unit` and the compiled replay result.

## Values that a dishonest prover changes

The same command then takes up to four accepted calls of each operation. It changes private values, intermediate witness values, public inputs, ledger reads and the starting state, one or a few at a time. The compiled circuit or the ledger must refuse each change, or the result must be one that `Contract.lean` allows. Midnight’s ledger code then judges each changed public statement that it can read.

The first line counts different changes. The number of trials can be higher, because several trials sometimes end in the same change. Each reason names only values that really changed. For example, `amount (5, with others 24)` means 5 changes to `amount` alone and 24 together with other values. A group change appears under each value involved, so don’t add those counts.

An accepted change is not a fault by itself. There are four ordinary causes. The change is another valid call. The call is valid from another starting state. The operation never reads the changed state. Or the circuit accepts a read and the ledger itself checks the read against its own state.

| Line | Meaning |
| --- | --- |
| another call that the source accepts | The change gives a different, valid call. |
| accepted by the source with the same public result | The value has no public effect in this call, for example state the operation does not read. Check whether you expected a rule for it. |
| accepted by the circuit, refused by the ledger | The circuit accepts the change, but the ledger refuses it because it holds a different value. The replay makes no proof. |
| no statement that the ledger can read | The number does not fit the stored type, or the ledger stops before the first read. |
| duplicate rule not judged | The ledger stopped the trial. This gives no evidence about the circuit’s duplicate check. |
| skipped ledger read with no public effect | The call skips this read. |
| the test tool found no place for an input | Replay stopped because the runner found no circuit slot for a changed input. The trial has no verdict. |
| NOT CHECKED, NOT CHANGED or NOT JUDGED | No evidence for this operation or value. A changed input reaching a time comparison without a clock is NOT JUDGED. |

In this part, `FAIL` means that the circuit accepts something that the source refuses. The command then exits with an error. A source test also prints `FAIL` when its expectation is wrong. A pass is a sample. It does not prove that a circuit is fully constrained.

## Add a second test and watch one failure

Insert these lines immediately after `def tests : List Test := [`, before `unit "six claims"`. Keep the final comma to separate the tests. The expected reserve is deliberately wrong.

```lean insert
  unit "last token" do
    let a ← call (← Token.deploy) (claim 7 99 0)
    unless Token.reserve a == some 0 do throw "expected an empty reserve",
```

```sh reject
noctium test
```

Look for `FAIL unit last token: expected an empty reserve` and `1 passed, 1 failed`. The final “source tests failed” and Lean exit messages report the same failure. A failed source test stops replay. The first claim spent 99, leaving 1. Replace the inserted lines with these. Spend the last token and check the new balance too.

```lean replace
  unit "last token" do
    let a ← call (← Token.deploy) (claim 7 99 0)
    unless Token.reserve a == some 1 do throw "expected one token"
    let b ← call a (claim 8 1 0)
    unless Token.reserve b == some 0 do throw "expected an empty reserve"
    unless Token.balances b 8 == some 1 do throw "missing final token",
```

```sh
noctium test
```

Expect `2 passed, 0 failed` with seven calls checked by the circuit and one refused before the circuit. Each test starts fresh.

Follow `unexpected refusal: reserve too low (expected acceptance)` to the assertion at the printed file and line. Check the previous reserve. A typo in `refuse` gives `expected refusal: typo, actual: reserve too low`. If the call succeeds instead, look for `actual: accepted`.

## Check a refusal during preparation

For `assert missing(balances[account]), "already claimed"`, use the assertion text in `refuse`. A stored zero still counts as a duplicate. Three operations have fixed refusal names without an assertion.

| Operation | Text for `refuse` |
|---|---|
| Read an absent key from a `map` with scalar values | `"missingKey"` |
| Read the head of an empty list | `"emptyList"` |
| Decrement a counter below zero | `"counterUnderflow"` |

These three names are reserved. Choose a different message for an assertion. For a nested `tree` or a record, check membership, assert the result and guard the read with `when known`. An earlier assertion alone leaves the read active during preparation.

The ledger enforces all four rules. Only the duplicate check also constrains the absence result in the circuit. For each `assert missing` in a sampled successful call, replay adds the checked key to the starting map and leaves the other keys, inputs and time alone. Each key gets a separate trial. For example, a registration keeps its free seat, so a full room cannot hide a missing duplicate check. The other three refusals rely on the ledger alone. Without an accepted call, replay reports the missing circuit check. Add a successful case for each entry. In `sequences`, all four kinds count as refusals. An entry with no accepted call still fails the campaign.

For every refused call, replay also gives each sampled acceptance of the same contract entry the refused call’s starting state. Lean evaluates the accepted inputs and time on this state. If ledger rules prevent a circuit check, the result says `not judged`.

Replay checks each deployment against the native constructor, even when no call follows. Use `refuseDeploy` for a failed constructor assertion or a counter decrement below zero. The native refusal must match the source reason.

In report and evidence JSON, `calls` counts calls the circuit checked. Each entry splits those calls into `accepted` and `refused`. The separate `refusedBeforeCircuit` count covers calls stopped by ledger rules.

Replay counts a refusal only when source and native preparation agree on the kind, ledger field and occurrence of the operation, with unchanged state and no outputs. A preparation refusal stops before the circuit check. A different reason, a source success, an unguarded unsigned subtraction or an unknown preparation fault fails the test. Find the test name and step before the global call number. Steps count recorded calls and refused deployments from one in each test.

## Test a deadline

Use a separate project for this example. Save the contract as `Contract.lean`. A deadline of zero fails at deployment. At the deadline, `blockTimeBefore` returns false and `blockTimeAtOrAfter` returns true.

```lean deadline
import Noctium
open scoped Noctium

noctium_circuit tick where
end

noctium_contract Deadline where
  sealed cell cutoff : UInt 64
  constructor(second : UInt 64) where
    assert second > 0, "zero deadline"
    initialize cutoff := second
  end
  entry claim uses tick where
    read cutoff as limit
    blockTimeAtOrAfter(limit) as due
    assert due, "too early"
  end
end
```

Save the following as `Tests.lean` and run `noctium test`. Use `warp` before the first call which reads time. Both the clock and cutoff use whole seconds since the Unix epoch, from 0 through 18446744073709551615. Time holds until the next `warp` and must never go backwards. Each test and each property case starts without a time. A call reaching a time comparison needs `warp`. A skipped comparison needs no clock and tells you nothing about the deadline. For `sequences`, set the clock before deployment. The whole campaign runs at one second.

```lean deadline tests
import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Deadline

def tests : List Test := [
  unit "reject zero" do
    Deadline.refuseDeploy 0
    discard (Deadline.deploy 1),
  unit "deadline" do
    let s ← Deadline.deploy 100
    warp 99
    let early ← refuse s "too early" Deadline.claim
    warp 100
    discard (call early Deadline.claim)
]
```

Expect two passing tests. `Deadline.refuseDeploy` takes the same arguments as `Deadline.deploy` and returns no snapshot. Any failed constructor assertion passes this check. The runner does not compare messages or identify which assertion failed. Choose inputs breaking one rule at a time, then deploy with the nearest allowed value, here 1. Wrong types, out-of-range arguments and other errors fail the test.

[Next, try an owner and a transfer](owner.md)

## Wallet answers and point values

After the constructor arguments, supply one value per wallet cell in first-use order across the contract entries. Use named arguments when two cells have the same type. For example, `ConfidentialToken.deploy "Crédit" "CRD" 6 (Wallet_accountSecret := account) (Wallet_encryptionSecret := secret)` assigns both secrets explicitly.

An entry takes its inputs followed by the fixed wallet answers in compiled call order. Supply a value of the right type even for a skipped branch. Only the active branch asks the wallet. For a result with several fields, supply each leaf in declaration order. A refused call keeps the previous wallet. A read of a cell after staging a write to the same cell in one invocation is unsupported.

For a witness `pick(seed : Native) : Native`, the following call supplies 5 as the input and 9 as the answer. The list describes the arguments you expect the wallet to receive, one group per active provider in order. Use an empty group for a provider with no arguments. Private cell reads are automatic.

```lean
let next ← call s (expectWallet [[("seed", .native 5)]] (Probe.go 5 9))
```

Replay compares the arguments computed by the source with the native wallet requests. Without `expectWallet`, a fixed answer says nothing about which arguments you intended. The suite reports this once. Use test values only.

If a state cell and entry share a name, read the cell with the `state_` prefix. For example, `ConfidentialToken.state_totalSupply s` reads the cell and `call s ConfidentialToken.totalSupply` runs the entry.

Write a `JubjubPoint` as a pair of natural numbers `(x, y)`. The identity is `(0, 1)`. Use a natural number below the scalar order for a `JubjubScalar`. The native runner checks the coordinates and evaluates jubjubMulGenerator, jubjubMul, jubjubAdd and jubjubNeg. An entry constructing a point from invalid coordinates refuses with `no such point`. Source tests, wallet control and compiled replay share the same curve library. A fault in the shared curve library is invisible to this comparison.
