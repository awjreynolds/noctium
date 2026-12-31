# Test a sequence of claims

Replace `Tests.lean` with this file. The test interface reads the names and types from `Contract.lean`. Each call starts with the state returned by the previous step. Use synthetic private inputs. Each `UInt 8` input must lie between 0 and 255. A base of 300 fails before any contract rule runs. The local message reads `call input 2 'base': use a UInt from 0 through 255.`, followed by `claim(account=7)`. Keep real secrets out of tests.

For a contract in a single file `Name.lean`, put the suite in `Name/Tests.lean` and import `Contract`. Then give `noctium test` the path of that file, for example `examples/PrivateClaim.lean`.

In a test, write a `Bytes32` as a list of 32 numbers from 0 to 255. For example, `List.replicate 32 7` gives 32 copies of the byte 7.

With `open Noctium.Testing`, write `let hash ← context.persistentHash32 (List.replicate 32 7)` inside a test to get the fingerprint of that code.

Each test must record at least one typed call, refusal or refused deployment. A test with only Lean assertions fails with `This test makes no call. Use call or refuse at least once.` As in a contract, `==` compares values.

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

Expect `PASS unit six claims` and `PASS compiled circuit replay (5 calls)`. The first checks the source and each refusal message. Only the source names the failed rule. The replay checks that the circuit refused the call. The line `Token.claim compiled replay: 2 accepted, 3 refused by the circuit, 1 refused before the circuit` separates the duplicate claim from the five calls the circuit checked. Replay makes no proof and sends no transaction. Offline replay uses the published default ledger parameters, including before a local deployment. `noctium cost build/token-guide` reports circuit size in rows and `k`. Use the output directory from [the previous page](checks.md). Expect a line starting with `Token.claim rows=`. A live chain sets its own cost limits, so a call within the offline limit might exceed the live limit. The output reader `Token.claim.amount` returns the last successful claim’s payout. After a refusal the reader returns `none`.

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

Add `--match "after stale"` to `noctium test`. In the starter project this runs one of three tests, `retry after stale update`. A name must contain this text exactly. For a sequence, use the name you wrote, without its seed or counts. Leave the option out for a report or saved evidence. A selection also changes which accepted calls come first, so the changed values below may differ from the full run.

## Values that a dishonest prover changes

The same command then takes up to four accepted calls of each operation. It changes private and public inputs, ledger reads, the public statement and the starting state, one or a few at a time. It never changes a value that the circuit computes, such as a step inside a hash. Most trials use a copy of the circuit, adapted to accept what a real proof would accept. For each change the runner can judge, the circuit or the ledger must refuse it, or the result must be the one that `Contract.lean` gives for the changed values.

The first line counts different changes. The number of trials can be higher, because several trials sometimes end in the same change. Each reason names the changed values, except where the table says “Not tried”. For example, `amount (5, with others 24)` means 5 changes to `amount` alone and 24 together with other values. A group change appears under each value involved, so don’t add those counts.

An accepted change is not a fault by itself. The table names the ordinary causes.

| Line | Meaning |
| --- | --- |
| another call that the source accepts | The change gives a different, valid call, for example from another starting state. |
| accepted by the source with the same public result | The value has no public effect in this call, for example state the operation does not read. Check whether you expected a rule for it. |
| accepted by the circuit, refused by the ledger | The circuit accepts the change and the ledger refuses it. The replay makes no proof. |
| no statement that the ledger can read | Not tried. The runner could not build a statement with matching ledger reads. |
| duplicate rule not judged | Not tried. The ledger stopped the trial first, so it says nothing about the duplicate check of the circuit. |
| refused starting state not judged | Not tried. Each accepted call also runs on the starting state of each refused call of its entry. Here the ledger stopped that trial first. |
| skipped ledger read with no public effect | The call skips this read. |
| only one possible value, nothing to change | Not tried. The type has a single value, such as `Bytes 0` or `UIntRange 1`. |
| tried only with valid values of its type | Not tried. This counts the missing invalid values: the replay knows no range for this type, such as a curve point. |
| NOT CHANGED | Not tried. No evidence for this value. |
| NOT CHECKED or NOT JUDGED | No evidence for this operation or value. A changed input that reaches a time comparison without a clock is NOT JUDGED. |

In this part, `FAIL` means that a change passed which the source does not allow, or that the result differs from the source. It also means that the replay could not test a value: no wire of the circuit carries it, no trial gave its wires another valid value, or a private wire belongs to no value of the source. The command then exits with an error. A source test also prints `FAIL` when its expectation is wrong. A pass is a sample. It does not prove that a circuit is fully constrained.

## Was the circuit compared with the contract?

Before the test results, `noctium test` prints one line for each entry. This needs a source checkout. Build the comparison once with `lake build +proofs.EffectCallLine`. The first build took two to three minutes on our computer.

| Line | Meaning |
| --- | --- |
| `yes, in our model of Midnight, for this entry and this circuit file` | In that model, the circuit file of this run accepts the same calls as the entry, with the same results. |
| The same words, then `if Midnight gives the block time …` | The same, with one more [assumption about the block time](../trust.md#our-models-of-midnight). |
| `no.` with a line and a statement | The comparison stops there. The text says what it does not know. |
| `no. Not compared:` with a reason | No comparison took place. The comparison is not built, the files are not of this build, or the comparison itself contains a name of the contract, as for the ConfidentialToken example. |

The comparison covers [part of the language](../compatibility/whole-call-entries.md). For example, the comparison follows both copies of `amount` when two guarded writes subtract the same amount from different balances under the same `amount <= held` condition.

A “yes” belongs to one entry and to the files of that run. It also requires that the ledger plan file is the plan that the compiler writes for the contract. The digests, names and entries in `noctium.json` must match the files and the contracts of the source. The file of a standalone circuit has no digest there, so its content is not checked. The comparison does not relate that plan to the circuit, and it does not say that the contract does what you want. A “no” does not make the command fail. A comparison that gives no answer for an entry does.

A false `when` skips a write. For example, a withdrawal of 7 from a balance of 6 still succeeds if only `when amount <= held` guards the writes. The test report names each skipped write by entry and line. To refuse the withdrawal, put `assert amount <= held, "insufficient balance"` above both writes and test the refusal with `refuse`.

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

Look for `FAIL unit last token: expected an empty reserve` and `1 passed, 1 failed`. A failed source test stops replay. Only a failed `sequences` test still replays the short list of calls that shows its fault. The first claim spent 99, leaving 1. Replace the inserted lines with these. Spend the last token and check the new balance too.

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

## Read the test gaps

Open `report.json` in the [review pack](audit.md). “Rules without a test” lists rules which refused no test call, and rules which refused a call only together with another false rule. In such a call the other rule still refuses, so the tests don’t notice if the listed rule is lost. The report counts all unit, property and scenario calls and one run of each sequence. The source test gives the reason. For a refusal by the circuit, compiled replay checks only the outcome. An earlier rule might stop every input first.

For example, if the report lists `SharedPrice.reprice (Contract.lean:16:5) "stale price"`, add a `refuse` test with an outdated price and expect `"stale price"`. If it says `it refused a test call`, change the values until every other rule holds: for an unknown account, ask for an amount of 0. If one rule always implies another, such as `amount <= 5` below `amount <= 20`, no call can test the wider one alone. If it says that a cast failed in that call too, use values that fit every cast. In `assert amount <= 9` above `cast(UIntRange 10, amount)` no such call exists. Then the cast refuses every call that the rule refuses. Without `Tests.lean`, the report lists the gaps and marks the suite as missing. Gaps do not block a pack or a matching recheck.

Use distinct messages. If several rules share a refusal, the report lists the possible locations together. A separate list explains which rules the tests cannot run or identify, such as an `assert` inside an expression, the other rules of an entry that has one, and the refusals of a constructor. A rule that only a [pair test](pairs.md) reaches counts as tested there. This check covers assertions, not every possible error such as arithmetic failure or a missing key. A test result does not establish whether a rule is correct.

## Refusals that come from the ledger

Some calls stop at the ledger, before the circuit runs. For `assert missing(balances[account]), "already claimed"` put your own text in `refuse`. A stored zero counts as present. Three operations have a fixed name instead. You cannot use these names as assertion texts.

| Operation | Text for `refuse` |
|---|---|
| Read an absent key of a `map` with scalar values | `"missingKey"` |
| Read the head of an empty list | `"emptyList"` |
| Decrement a counter below zero | `"counterUnderflow"` |

For a nested `tree` or a record, check membership and assert the result with your own text. Then read without a condition.

The source and the compiled call must stop at the same field for the same reason, or the test fails. The circuit itself enforces only `assert missing`. Replay tries that rule from a successful call, so test one success for each entry. Without one it prints `circuit not checked for these refusals`.

## Test a deadline

Use a separate project. Save the contract as `Contract.lean`. The deadline is in Unix seconds, between 1700000000 and 100000000000. These bounds refuse zero and a time in milliseconds. A past date between them still deploys. At the deadline, `blockTimeBefore` returns false and `blockTimeAtOrAfter` returns true.

```lean deadline
import Noctium
open scoped Noctium

noctium_circuit tick where
end

noctium_contract Deadline where
  sealed cell cutoff : UInt 64
  constructor(second : UInt 64) where
    assert second > 1700000000, "deadline too early"
    assert second < 100000000000, "deadline too late"
    initialize cutoff := second
  end
  entry claim uses tick where
    read cutoff as limit
    blockTimeAtOrAfter(limit) as due
    assert due, "too early"
  end
end
```

Save the following as `Tests.lean` and run `noctium test`. `warp` sets the block time in whole seconds since 1970, like `vm.warp` in Foundry. It holds until the next `warp` and cannot go back. Each test and each property case starts without a time, and a call that compares time then fails. In `sequences`, put `warp` before the deployment. The whole sequence runs at that second. Replay also checks the calls and refused deployments of this setup, once, before the sequence.

```lean deadline tests
import Contract
import Noctium.Testing

open Noctium.Testing
test_interface Deadline

def tests : List Test := [
  unit "reject early date" do
    Deadline.refuseDeploy 1700000000
    discard (Deadline.deploy 1700000001),
  unit "deadline" do
    let s ← Deadline.deploy 1893456000
    warp 1893455999
    let early ← refuse s "too early" Deadline.claim
    warp 1893456000
    discard (call early Deadline.claim)
]
```

Expect two passing tests. `Deadline.refuseDeploy` takes the arguments of `Deadline.deploy` and passes when any assertion of the constructor fails. It also passes when the constructor decrements a counter below zero. It does not check which rule failed. Break one rule at a time, then deploy with the nearest allowed value, here 1700000001. Replay runs the native constructor for each deployment, also when no call follows. A wrong type or a value out of range fails the test.

## Switch wallets

Run the `two wallets` unit in the [token tests](../../tests/LocalnetToken/Tests.lean). Both wallets start at nonce 0. Alice mints 10. Bob tries to exceed the cap, then retries with the same nonce. Alice resumes from her own last successful call.

The expression `{ c with wallet := a.wallet }` keeps the ledger from `c` and takes Alice’s private cells from `a`. Give each wallet its own `deploy` even when the initial values match.

## Wallet answers, points and hashes

After the constructor arguments, supply one value per wallet cell in first-use order across the contract entries. Use named arguments when two cells have the same type. For example, `ConfidentialToken.deploy "Crédit" "CRD" 6 (Wallet_accountSecret := account) (Wallet_encryptionSecret := secret)` assigns both secrets explicitly.

Write a text (`OpaqueString`) as a Lean string. It can be an argument, a field, a map key, a map value or a result. The ledger keeps its UTF-8 bytes unchanged. `é` typed as one character and `e` followed by a combining accent are therefore two different texts. A failure shows invisible and combining characters as escapes. Midnight refuses a text that ends with a zero byte, and so does the test. Here the entry `keep` writes its argument to the field `note`:

```lean text
let s ← call (← Texts.deploy "Guest book") (Texts.keep "Zoë 😀")
unless Texts.note s == some "Zoë 😀" do throw "wrong note"
```

An entry takes its inputs followed by the fixed wallet answers in compiled call order. Supply a value of the right type even for a skipped branch. Only the active branch asks the wallet. For a result with several fields, supply each leaf in declaration order. A refused call keeps the previous wallet. A read of a cell after staging a write to the same cell in one invocation is unsupported.

For a witness `pick(seed : Native) : Native`, the following call supplies 5 as the input and 9 as the answer. The list describes the arguments you expect the wallet to receive, one group per active provider in order. Use an empty group for a provider with no arguments. Private cell reads are automatic.

```lean wallet
let next ← call s (expectWallet [[("seed", .native 5)]] (Probe.go 5 9))
```

Replay compares the arguments computed by the source with the native wallet requests. Without `expectWallet`, a fixed answer says nothing about which arguments you intended. The suite reports this once. Use test values only.

If a state cell and entry share a name, read the cell with the `state_` prefix. For example, `ConfidentialToken.state_totalSupply s` reads the cell and `call s ConfidentialToken.totalSupply` runs the entry.

Write a `JubjubPoint` as a pair of natural numbers `(x, y)`. The identity is `(0, 1)`. Use a natural number below the scalar order for a `JubjubScalar`. The native runner checks the coordinates and evaluates jubjubMulGenerator, jubjubMul, jubjubAdd and jubjubNeg. An entry constructing a point from invalid coordinates refuses with `no such point`. Source tests, wallet control and compiled replay share the same curve library. A fault in the shared curve library is invisible to this comparison.

Source tests and the replay use Midnight's pinned hash code for `poseidon2` and `transientHash`. Agreement therefore checks the inputs and their order, not the hash itself. See the [fixed digest for domain 3 and inputs 42, 9](../../runtime/tests/validation.rs) and the [Compact comparison](../development/transient-hash.md). `sequences` and the localnet run cannot compute these two hashes. Use a `unit` test.

If one contract calls another, [test a vault and a token in one transaction](pairs.md). Otherwise:

[Next, try an owner and a transfer](owner.md)
