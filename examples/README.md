# Noctium examples

If you know Compact, read [From Compact](../docs/guide/from-compact.md) first.
Then start with [SharedPrice](SharedPrice/Contract.lean).
A contract declares public ledger cells. An entry reads and writes those cells
and uses a circuit to check inputs. The constructor sets the price to 5.
The entry accepts a new price only if the caller names the current price.

## Build and test a project

Run from the clone root with the pinned Lean and Rust toolchains. Only run
trusted projects. Lean executes code during compilation, tests and reporting.

```sh
source scripts/noctium-dev-env.sh
lake build noctium
cargo build --locked --manifest-path runtime/Cargo.toml --features localnet --bin noctium-replay --bin noctium-bundle --example native_client
.lake/build/bin/noctium new Price
.lake/build/bin/noctium test Price
.lake/build/bin/noctium compile Price/Contract.lean --output build/Price
.lake/build/bin/noctium cost build/Price --save Price/cost.json
.lake/build/bin/noctium cost build/Price --baseline Price/cost.json
```

Choose a fresh directory. Start the name with an uppercase letter and use
ASCII letters and digits. The name becomes the contract name. Open
`Price/Contract.lean` to change the ledger or circuit and `Price/Tests.lean`
to change the expected behaviour. Keep the generated imports and version checks.

Expect three passes and 21 compiled calls. The [tests](SharedPrice/Tests.lean)
reject a stale request, check a range of prices and retry after a refused update.
Put `test_interface Price` after the imports. Lean generates the operation
and reader names from the contract. Use named arguments so an input rename
breaks the test build. For example, add this case to the `tests` list.

```lean
  unit "keep the last price" do
    let start ← Price.deploy
    let paid ← call start (Price.reprice (seen := 5) (next := 8))
    let kept ← refuse paid "stale price" (Price.reprice (seen := 5) (next := 9))
    unless Price.price kept == some 8 do throw "wrong price"
```

Use the exact assertion text in `refuse`. A refusal preserves ledger and wallet
state and clears the call outputs. For an entry named `Token.claim` with an
output named `amount`, check `Token.claim.amount paid == some 12` on the
snapshot returned by `call`. The reader returns `none` before a call, after a
refusal or after another entry runs. Entry returns use the same syntax.
Use disposable inputs. An out-of-range input fails with its name and its limit.
The runner compares the constructor result, acceptance, outputs and public
state with the native runtime and checks each recorded call on the compiled
circuit. Each test must record a call or refusal. No proof or network is involved.
The runner then [changes values in accepted calls](../docs/guide/testing.md#values-that-a-dishonest-prover-changes),
as a dishonest prover could. The report groups the changes that pass by value and reason.

Run `.lake/build/bin/noctium test examples/Token` for a [balance map](Token/Tests.lean).
Pass constructor arguments to `deploy`. A missing balance reads as `none`.
The [collection test](../tests/ReplayCollections/Tests.lean) also reads a set,
counter, list, nested map and record. Record readers use the cell and field names
joined by an underscore. The [private test](../tests/ReplayPrivate/Tests.lean)
supplies the initial wallet cell at deployment and a witness result per call.
The native controller checks scalar reads and staged writes. A refused call
discards the writes. Use disposable test values. Keep secrets out of test names,
error messages and logs.

Unsupported forms include Merkle trees, record keys, witness constructors,
branching private programs and private stages computed from arbitrary expressions.
Use direct scalar references for private stages. The runner reports unsupported
operations before replay.

`test` discards its build. `compile` keeps a bundle in a new or empty directory.
Save the cost baseline once. After edits, compile to an empty directory and
compare against the saved file. More rows, a higher k or a changed operation
list fail the comparison. Rows and k measure circuit size, not fees.

## Prove a price update and check the verification report

Use committed compiler and profile sources. Localnet needs Docker, the node
and relay images pinned in [development_chain.py](../scripts/development_chain.py),
`build/zkir/build-manifest.json` and verified public parameters in
`build/verified-params` (degrees 9 and 12 plus DUST).

Install Node 24 first. Fill every string in `Price/Brief.json`, because the report
refuses a blank answer. Disposable deployments always lock the verifier.

```sh
.lake/build/bin/noctium localnet Price --save-evidence
.lake/build/bin/noctium report Price --output price.json
.lake/build/bin/noctium report Price --check price.json
```

Localnet runs the last typed test on a disposable development node with
the public genesis seed. The starter deploys at 5, updates to 8, refuses a
stale update locally and updates to 9. See [the faucet](../docs/guide/localnet.md)
for a map and the lost reply drill. Look for Deploy and Call heights and transaction
IDs in `Price/localnet.txt` and the public verifier in
`Price/keys/Price.reprice.verifier`. Start with neither the file nor the keys
directory present. The command removes its containers, proving key and journal.
The node uses rc.0 rules. This run gives no rc.2 node qualification.

In `Price/Brief.json`, name the privileged roles, who controls circuit replacement,
what stays private and from whom, and a public security contact. The tool checks
for nonblank answers and includes your words verbatim. Keep secrets out.
See [the example brief](SharedPrice/Brief.json).

Run from the Git checkout with built Lake dependencies. Imported Lean packages
execute during compilation. The report records their revisions and hashes the
loaded Lean sources. Project modules such as `Rules.Price` live in
`Price/Rules/Price.lean`. Recheck in a trusted environment. Each operation lists
public arguments, private names, public outputs, returns and ledger effects.
Registration means at least one checked source policy registration for the
operation. Review scope, assumptions and circuit linkage separately.

Choose a new report file. The checker rebuilds the project, reruns tests and
compares every field. Lake rechecks the compiler and imported Noctium modules
against local build traces. Rebuild stale modules before requesting a report.
The report includes the target, source, plan and circuit hashes, test outcomes
and theorem axioms. The console names theorem dependencies. A failed suite or
a dependency on `sorryAx` stops the command with an error before it writes or confirms a report.

`frontExecutableSha256` and `replayRunnerSha256` identify the executable bytes.
A project without tests has no runner digest. Local hashes and build traces
give no independent authentication of the binaries. Each operation lists
accepted and refused calls from successful compiled replays. Source-only sequence runs contribute no calls.
A zero means no such call passed replay.
The separate `changedValues.checked` field lists each sampled operation with
its accepted sample size (`calls`), changes tried (`tried`) and circuit refusals
(`refused`). `changedValues.notChecked` names every other operation. A missing
suite earns no sample credit. A failed suite produces no report.
A sample gives no proof of full constraint coverage.

Missing attachments appear as missing. The checker compares saved transaction
IDs and hashes the receipt and verifier without querying a node or deriving
keys. The report ignores `mutations.json` because the suite does not run
those declarations. A match establishes local agreement. Axiom lists
depend on trusted imports. The report gives no signature or independent audit.

## Find a fault across calls

```sh
.lake/build/bin/noctium test examples/DoubleBooking
```

Expect exit 1. Each booking passes alone. [bookBob](DoubleBooking/Contract.lean)
omits the check for Alice's reservation. Seed 42 reaches both reservations
on step 5 of sequence 6, after 14 accepted and 31 refused calls. Replay checks
the two calls left after removing unnecessary steps.

```text
bookAlice(confirm=true) -> bookBob(confirm=true)
```

In a scratch copy, add the following before `write bob := true`.

```lean
    read alice as taken
    assert taken == false, "already booked"
```

Expect 30 acceptances and 66 refusals across 12 sequences after the fix.
Use [the booking tests](DoubleBooking/Tests.lean) as a template. Give each
entry a generator for synthetic inputs. Keep the seed, generator order,
bounds and toolchain fixed to reproduce a run. Anyone with the seed and
generators learns the inputs. Use public invariant labels.

Each sequence starts from the supplied deployment, including its constructor
arguments and initial private values. A failed constraint or guard consumes one step. After each accepted
call the runner checks the named predicates in order. Every named operation
needs an acceptance. The first violation stops the run. The runner removes
one call at a time while the same violation persists, keeping arguments fixed.
Counts exclude shrinking and replay. A passing campaign replays the first
sequence by default. A failed invariant replays the shortened sequence.
A replay pass leaves the invariant failure in place.

For a passing suite, look under `suite.tests` in the report for the seed and
sequence counts. If an invariant fails, read the failure, shortened calls
and replay result in the test output. The report command stops without writing a file.

## What is in this directory

- `BoundedScalars.lean`, `Disclosure.lean`, `StandardEvents.lean`: one feature each
- `SharedPrice/`, `Token/`, `Owned/`, [`Ballot/`](../docs/guide/ballot.md), [`Escrow/`](Escrow/README.md), [`Vault/`](Vault/README.md), `DoubleBooking/`: projects with tests
- `AggregateSerialization/`, `DirectedDisclosure/`, `EligibilityEscrow/`, `NoctiumPrivateClaim/`, `PrivateClaim/`, `PrivateStateCounter/`: tests for the single file with the same name
- `EitherKey/`: a stop that works once, with either of two codes. See [its rules](#the-rules-of-eitherkey)
- `TwoPersonBlind/`: a contract that counts as released after two different codes. See [what we claim](TwoPersonBlind/CLAIM.md). `CellProof/`: the smallest contract of the [circuit proof](../docs/guide/proof.md)
- [`CheckIn/`](CheckIn/README.md): a small web app on one contract. The same page runs in Node and in Chrome
- `NoctiumPrivateClaim.lean`, `PrivateClaim.lean`: a private claim, for teaching and as pinned by its proofs
- `PrivateStateCounter.lean`: private state in a wallet
- `EligibilityEscrow.lean`, `EligibilityEscrowComposition.lean`: a payment under a condition
- `DirectedDisclosure.lean`, `DirectedDisclosureProof.lean`: encryption to a sealed key, with a proof that a call uses this key
- `AggregateSerialization.lean`, `ScalarSerialization.lean`, `ScalarCellTranscript.lean`: how values become bytes and ledger data
- `openzeppelin/`, `midnight/`: contracts after OpenZeppelin and Midnight

## The rules of EitherKey

An emergency stop with two recovery codes. AI drafted the rules and the contract on 29 December 2026. The maintainer accepted the rules afterwards, on the same day. The [accepted claim](EitherKey/CLAIM.md) says what is proved, tested and only trusted.

1. The contract stores only the fingerprints (hashes) of code A and code B, and whether it is stopped. It starts running. The two fingerprints never change.
2. There is one action: stop. It is allowed exactly when the contract is still running and the fingerprint of the code given equals A or B. Either code is enough. Who sends it does not matter.
3. A successful stop stops the contract, answers "true" and changes nothing else. A second stop is refused. A refused call changes nothing in the contract.
4. What the contract reads and writes in public during a successful stop does not depend on which of the two codes was used.
5. Nobody can change or replace the installed contract. There is no key for it.

What carries each sentence:

| Rule | Carried by |
| --- | --- |
| 1. Stores only these three | Proof about the contract source |
| 1. Starts running | Proof about the constructor in the source. The first state on a network is read back, not proved |
| 1. The fingerprints never change | Proof about the exact circuit file: no successful stop changes them |
| 2. One action | Proof about the source. The installed operations are read back from the network |
| 2. Allowed exactly when; either code; no matter who | Proofs about the source, for every sender, and about the circuit file. The rules also say that the file accepts exactly the calls of this source |
| 3. A successful stop; a second stop | Proofs about the source and about the circuit file |
| 3. A refused call changes nothing | Proof about the source. The circuit proof speaks only of successful stops |
| 4. | Proof about the circuit file. A [comparison](../proofs/EitherKeyKernel.lean) of this file with the compiled form of this contract ties the two |
| 5. | Read back from the network, not proved |

The proofs use our [model of Midnight](../docs/trust.md). They are in [`EitherKeyProof.lean`](../proofs/EitherKeyProof.lean). The formal rule 4 [was changed](../proofs/README.md) after the contract was written. [The network check](../scripts/proofs/replay-either-key-localnet.sh) refuses a deployment that has a maintenance key.

**Stricter rules since 30 December 2026.** The accepted words did not change. A review found wrong contracts that passed the formal rules. Now `Same` says that source and circuit agree on outcomes in the circuit context, the source rules hold for every sender, time and balance, and `FirstState` names the exact cells. [WrongPairs.lean](../tests/EitherKey/WrongPairs.lean) shows three wrong pairs that passed before and fail now. The rules do not say that the two fingerprints differ, or that somebody knows a code for them. That depends on the deployment: [EarlierRules.lean](../tests/EitherKey/EarlierRules.lean) shows both cases.

**What the rules do not see.** `Same` compares the accepted calls, the secret inputs, the public reads, the end state, the events and the answer. It does not compare each public write. So `Rules` alone does not fully tie a circuit file to its contract. A review proved this in Lean with a changed contract: it first writes whether code A was used, and then writes that it is stopped. `Rules` accepts this contract together with our circuit file. The circuit file made from the changed contract breaks rule 4: one public field is 1 for code A and 0 for code B. Our own stop is not affected. [`EitherKeyKernel.checked`](../proofs/EitherKeyKernel.lean) compares our contract with our file, and the same comparison refuses the changed contract with our file.

Codes must be 32 random bytes, because a short code can be guessed from its public fingerprint. Every code with one of the two fingerprints works. A lost code cannot be replaced. If both codes are lost, nobody can make a new stop, so a contract that is still running stays running. A stop that was sent before can still arrive. That Midnight's proof hides the code is trust in Midnight. The sender, the time, the fee and failed attempts can be visible.

## Read another example

| Example | What to look for |
| --- | --- |
| [Bounded scalars](BoundedScalars.lean) | Private numeric inputs, arithmetic bounds and public writes. |
| [Disclosure](Disclosure.lean) | Release a derived value with `disclose(result)`. |
| [Private claim](NoctiumPrivateClaim.lean) | Public roots, nullifiers and a replay-prevention map. |
| [Private state counter](PrivateStateCounter.lean) | Read a wallet cell, constrain an untrusted callback and stage a private update. |
| [OpenZeppelin public supply](openzeppelin/PublicSupply.lean) | Checked 128-bit accounting. Public changes reveal the amount. |

A private input supplies a witness for one call. For persistent private state,
see the [typed witness guide](../docs/development/typed-witnesses.md).
An accepted proof reveals the asserted relationship. In the counter example,
the public expected value reveals both the new counter and its predecessor.
The generated `.observations.json` lists source-level releases and proof
conditions for review. Public ledger activity, failures and timing need
separate review.

The [CLI regression](../tests/cli.sh) covers imports from a separately built
circuit. [PrivateClaim.lean](PrivateClaim.lean) preserves the exact source of
[historical proof records](../docs/development/private-claim-proofs.md).
Those records do not cover the teaching copy.
