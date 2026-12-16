# Guarded typed witnesses

Typed witnesses inside structured branches use native binding schema 2. Each static call row carries a closed Boolean `guard`, its source call path and site, and its exact result slots. The control-plan format stays at version 2. Straight-line witness bindings retain schema 1.

The Rust Session evaluates call guards in static order. An active row must match the next source-executed provider call. An inactive row receives canonical slot defaults and makes no provider request. A missing active call, an unexpected call or an unavailable guard reference rejects execution. Completion processes trailing inactive rows before exporting the native input map.

This matters when a helper continues after a branch. Native lowering duplicates the continuation under the two branch guards. Both copies have distinct static ordinals and result slots. Only the selected copy invokes the provider. A witness used to decide a branch runs under the enclosing guard, before its result controls the branch calls.

## Slot values and disclosure

Inactive Native and unsigned slots use zero. Bool uses false. Bytes use zero-filled buffers of the declared length. JubjubScalar uses zero, and JubjubPoint uses the identity `(0,1)`. Foreign fields use zero and foreign points use their canonical identity. Checked aggregate results bind Native leaves, with zero defaults. Unit and empty aggregate calls still have call rows even though they have no result slots.

Native constraints enforce inactive defaults independently of the branch's ordinary constraints. Runtime zero filling alone would leave a malicious prover free to change unused private inputs. Provider results on active paths remain untrusted values subject to the contract's constraints.

Private values used to control public observations still require explicit disclosure. A private-state stage executes in its selected host branch. The circuit retains the corresponding computation, but does not prove persistence of the host's journal or private store. Provider callbacks and host timing remain visible to the host.

## Authoring and scope

The [Source fixture](../../tests/GuardedWitness.lean) uses `noctium_witness_circuit` and an ordinary contract entrypoint. Its flag provider selects an amount provider and a unit or empty-result provider. A shared tail call follows the branch. Each selected branch stages a private value, and the contract stores the checked public result.

Each readable conditional arm has its own scope. A branch-local `let` or
destructuring pattern may reuse an outer name. Its right-hand side resolves
before the new binding enters scope. The continuation sees the original
binding, and a duplicate name in one block fails elaboration.
[Branch shadowing fixture](../../tests/ReadableLazyConditional.lean)

Use `Witness.compile` for declared typed providers. Ordinary `Helpers.compile` retains its conservative guarded-witness gate. Untyped private witness placeholders do not acquire provider bindings through this format. Host-only `noctium_control` plans keep their separate qualification boundary.

The separate [structured state entry](structured-cells.md) route supports native cell and map statements inside helper bodies. A [nested scalar fixture](structured-cells.md#nested-hosted-branches-on-ledger-9) combines provider scheduling and private staging with native proving and finalized state checks. Broader ledger effects and compiler preservation have separate evidence requirements. [Guarded witness binding](https://github.com/awjreynolds/noctium/issues/84) · [Compiler preservation](https://github.com/awjreynolds/noctium/issues/21)

## Evidence boundary

The [focused Rust case](../../runtime/tests/guarded_witness.rs) drives both provider outcomes through a real Session and Source-generated native artifacts. It checks callback order, skipped calls, private staging, completed slot values, public results and exact state. An altered inactive raw witness slot must reject at the pinned checker. Guard metadata receives targeted rejection cases.

Existing straight-line schema-1 artifacts supply byte-comparison checks. These checks do not establish general lowering correctness, provider honesty or private-store persistence. The existing witness semantic model does not qualify the new guarded binding format.

The earlier retained relation contains 48 instructions, seven static calls
and five private witness fields. Its binding occupies 9,060 bytes. The
retained tests still cover this version.

## Comparison reuse in the current compiler

Run `bash scripts/proofs/replay-guarded-witness-comparison.sh` with the
pinned 3.2.1 tool build available locally. An optional argument selects
the build directory containing `build-manifest.json` and `bin/zkir`.

For `GuardedWitness.claim`, the default and `--dedup-range-checks` builds
both emitted 47 instructions, eight assertions and zero `less_than`
instructions. Both relations measured 4,200 bytes and 92 rows at K7 with
`zkir mock-compile`. The option saved no rows on this operation.

The [Lean checker](../../scripts/proofs/GuardedWitnessComparison.lean)
reconstructs both emissions from the selected source and compares the
ZKIR, Impact, witness binding and control bytes. The replay rejects a changed
binding, a dropped assertion and a changed write, including when both inputs
carry the same mutation. The native test exercises both provider branches,
inactive transcript tampering and malformed guards against both fresh builds.

The same replay tests both branches with expected value 7. An amount of
6 or 8 fails before staging. If the amount is 7, the tail provider sees
the private write to `guarded/last` before its own reply of 6 or 8 fails.
Both failures return only `execution_rejected` in the error object. A
failed session refuses private requests and completion, including access
to the native inputs. Repeated advance returns the same failure.

The callback order reveals the branch and which assertion failed. Within
each branch and failure site, replies 6 and 8 produce identical public
request and resume messages apart from process-wide request IDs. The test
checks increasing IDs and uses each original ID for the reply before
excluding IDs from comparison. This fixture gives no privacy guarantee
against the tail provider, who already observed the staged value.

## What each observer learns

The [disclosure proofs](../../proofs/GuardedWitnessDisclosure.lean) compare
two attempts with arbitrary field values and well-typed replies. Each row
gives the exact condition for equal observations on the checked function.

| Observation | When two observations match |
| --- | --- |
| Callback names in order and final success bit | Same branch and same outcome (amount rejected, tail rejected or completed) |
| Those observations plus the pending write at each callback | Same branch and outcome, and either both stop at the amount check or both expect the same value |
| A shared 22-field diagnostic statement admitted by the decoded circuit | Both complete and expect the same value |

For example, with expected value 7, both successful branches admit the
same statement. The second callback still identifies the branch. The
statement includes the expected value directly in its first Impact group.
The proof assumes a fixed return commitment function and zero binding.
No assumption about commitment injectivity is needed.

For each fresh compiler mode the Rust replay compares all 144 ordered
pairs of 12 runs across both choices, expected values 0 and 7, and all
three outcomes. The callback projections exclude return data, request
IDs, reply contents and timing. The statement comparison excludes proof
bytes, transaction headers and network activity. These results give no
timing or cryptographic privacy guarantee.

| Same in both builds | SHA-256 |
| --- | --- |
| Source | `ada1a784815f34f505be167b27e6650627ad97d7e775e0e86095dd182077cf66` |
| ZKIR | `ae9c1dfd4c301dec377089e4512645313677e304f72efc2b8f2821cd8fe36001` |
| Impact | `0cfe81d157a3ae1e9e723fbd9112ae3a7d55920efa20ae8d6aa65dc17ae89f3b` |
| Witness binding | `f98c78ccc326463c8858c2e6590fc913d2e03687d09028a423b7729eab9d2bb8` |
| Host control | `1ad46259922e34880380e948d0c9bf690c88657a68e390a6c319a67dca96775e` |
| Manifest | `c035689c6bd9192fe3c1197d8fbda1effc25225c4eef8f291f845157f4ddedc8` |

This check establishes byte identity for one source operation and profile.
Mock compilation omits proof generation, verification and timing.

## Accepted inputs for the emitted relation

The [Lean proof](../../proofs/GuardedWitnessRelation.lean) checks the 47
instructions of the shared emission. For any canonical field value `x`,
`decoded_iff` characterizes exactly two accepted private input lists.

| Flag | Yes amount | Yes tail | No amount | No tail |
| --- | --- | --- | --- | --- |
| 1 | x | x | 0 | 0 |
| 0 | 0 | 0 | x | x |

Both lists produce the same five active Impact groups. The output is `x`.
Soundness covers arbitrary assignments. Completeness supplies witnesses
for either choice, including when `x` is zero. The checker rejects edits
to a Boolean constant, a conjunction, an encoding and the final assertion.

The decoder fixes the six typed Boolean instructions by position and
operands. The model interprets conjunction as selection between a bit
and zero and the single-field encoding as equality. The other instructions
use the scalar decoder. The proof covers this interpretation of the
emitted relation. It excludes provider scheduling, persistence, transaction
headers and general equivalence with the native verifier.

## Source and ledger agreement

The explicit program form now supports the same opt-in circuit exposure
as authored witness declarations.

```lean
noctium_witness_circuit guardedWitnessValues from guardedWitnessProgram entry "claim" expose checkedCircuit
```

The frontend quotes the checked circuit so Lean can reduce the actual
entrypoint during a proof. Omitting the option keeps the previous
elaboration. Enabling the option on this fixture left the relation, plan,
binding, host control and manifest byte-for-byte unchanged.

For any canonical expected value and prior total, the
[operation proof](../../proofs/GuardedWitnessOperation.lean) compares the
[source call](../../proofs/GuardedWitnessSource.lean) and
[Impact execution](../../proofs/GuardedWitnessImpact.lean) on the same
private field list. `source_native_iff` proves both accept exactly the two
lists above. Source acceptance includes decoding the five fields and
checking the Boolean flag. The entrypoint returns `result` and `observed`,
both equal to the expected value, and replaces `total` with that value.

The native proof starts with independent values for the public input
and the proposed write in the plan. Transcript agreement forces both
to equal the circuit input. The five operations compare the public input
and replace slot zero without reading the old total. The checker rejects
a changed write and a substitution of the result for the public input.
The model covers a single Native cell, the Midnight field modulus and
the checked emission.

## Provider order and staged values

The [control proof](../../proofs/GuardedWitnessControl.lean) matches the
entry ID, complete function body and seven ordered site, provider and
input-slot triples in the fresh control file. Two static routes share
the tail site. The true branch uses `$helper9` for its reply and the
false branch uses `$helper16`. The checker rejects a crossed tail slot,
an early unit call, an early stage and a missing tail assertion.

For well-typed replies and an empty staged journal, `schedule` proves
which callbacks run and which staged value each sees. The true branch
requests flag, yesAmount, unit and tail. The false branch requests
flag, empty, noAmount and tail. A wrong amount stops execution immediately
after the amount callback. Only tail sees the staged amount. A wrong
tail reply prevents completion even though tail saw the write.

`completion_iff` characterizes the exact trace, staged value and private
fields for every successful path. `completed_native` proves acceptance
of those fields and the corresponding write by the matched circuit and
ledger plan. The Rust replay checks the private trace and pending writes
at every callback, including both failure paths. The Lean interpreter
covers this fixed function. Rust session equivalence, durable persistence
and transaction finality require separate evidence.

The [source replay](../../scripts/proofs/GuardedWitnessRecorder.lean)
also executes the original helper program through the Lean recorder and
both replay APIs. Six successes and eight assertion failures check provider
order, arguments, staged state, results and journal erasure. The false
branch consumes static rows 0, 4, 5 and 6 as tape entries 0 through 3.
Successful cases compare all six ordered input names and values. Tests
reject a flipped flag, an incorrect ordinal, a missing tail, an extra
callback and calls after a terminal provider failure.

A second fixture exercises nested branches and a local binding named
`expected`. The continuation returns the original 7 after a selected
arm binds 11. Skipping the outer arm leaves the inner flag false and
the amount zero in the complete circuit inputs. [Replay scope](typed-witnesses.md#guarded-native-binding-update)
lists the admission limits.

## From provider calls to a private journal

The [handoff proof](../../proofs/GuardedWitnessJournal.lean) uses the
pending value observed at the tail callback to reconstruct the single
stage event for this function. The journal model represents the value
as a decimal string under `guarded/last`. The proof assumes a valid
context, stage and commit grants for the key, and a well-formed digest.

An amount rejection stages nothing. A tail rejection follows a stage.
Both paths drop the journal and reach the same failed state for the
same context. Only repeated failure notices succeed from there. No
later event sequence produces a compare-and-swap request.

Success freezes exactly one write. [The lifecycle invariant](../../proofs/JournalLifecycle.lean)
keeps the ordered writes and digest together until the host clears both.
Any later commit request carries the original pair, including after retries.
Given a canonical transaction ID, binding, persistence, submission and
acceptance notices provide one path to issuance.

`issuance_possible_iff` relates two existence claims. A path to a commit
request exists exactly when the checked circuit admits a diagnostic
statement for the completed provider run. Host notices are model inputs.
The theorem verifies neither the digest computation nor a receipt,
durable storage or Rust implementation equivalence.

### Rust journal recovery

The [guarded journal test](../../runtime/src/control/completed_invocation_tests/guarded_journal.rs)
uses both fresh compiler modes and the completed-invocation handoff from
proof preparation. Each branch runs with expected values 0 and 7. The
test independently reconstructs the typed `guarded/last` write and
its journal digest. Amount and tail failures leave no host runtime to
hand off. On success, repeated acceptance preserves the pending request.
Replies with a different request ID, attempt, transaction, digest or
base revision leave the original request available.

The [restart test](../../runtime/src/client.rs) drops the live runtime
after an uncertain submission. Recovery restores the typed journal from
the saved record and recovery context. A retry sends identical transaction
bytes. A second restart follows a successful store update whose terminal
record failed to persist. Recovery requires a fresh observation before
retrying the commit. Two compare-and-swap calls produce one store update.

Recovery once selected the first textual prefix, so an exact key
`guarded` before the directory grant `guarded/` broke restoration of
`guarded/last`. Recovery now uses the live staging rule. The exact
parent key alone still fails.

These tests use a synthetic call transaction, a simulated chain and an
in-memory store. The transaction carries a placeholder proof. The separate
native proof replay below checks the actual circuit. No ledger submission
or physical storage recovery occurs here.

## Native proofs for both branches

Run `bash scripts/proofs/replay-guarded-witness-comparison.sh --with-proofs`
with the official K7 parameters in
`build/verified-params/ledger-9-zkir-321/bls_midnight_2p7` in the main checkout.
The optional ZKIR build directory follows the flag. The replay checks both
emissions for byte equality before using one key pair for both branches.
The pinned CLI regenerates the verifier from the text relation in a fresh
directory. The script removes temporary keys and compiler outputs on exit.

The replay covers four pairs of initial total and expected value.
With M equal to the field modulus minus one, the pairs are (0, 7),
(7, 0), (M, M) and (7, 7). Both branches run for each pair. For expected
value x, the private transcripts are `[1,x,x,0,0]` and `[0,0,0,x,x]`.
The flag distinguishes the branches even when x is zero.

The test reconstructs all 22 public fields from the binding, return
commitment and five Impact groups. All eight proofs verified on 16 December
2026. Both branches produced identical statements for each pair. Replacing
0 or 7 with 7 also produced identical statements because the operation
overwrites the cell without reading the prior value. Changing one field
at a time yielded 176 rejections. Each proof also failed against every
case with a different statement, giving 40 cross-case rejections.
The CLI and Rust verifier keys matched byte for byte by SHA-256.

| Input or product | SHA-256 |
| --- | --- |
| K7 parameters | `e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d` |
| Tagged verifier key | `bf9e2b98ec1639ff4bb411c5e9f5878776dcd684fbe51b36fc38472fc9c1a535` |

This local check uses zero binding and zero commitment opening. The prover
uses fresh randomness. No transaction was submitted. Equal public fields
for this example leave the provider callback order observable.

## Funded guarded calls

Run from the repository root with Docker running and port 39944 free.
The replay uses the cached [node and relay images](../../scripts/proofs/replay-bounded-scalars-finality.py),
the K7 parameters above and the [funding parameters](../../scripts/proofs/replay-eligibility-escrow-funded.py).
The development chain uses synthetic funds.

```sh
source scripts/noctium-dev-env.sh
python3 -B scripts/proofs/replay-guarded-witness-finality.py
```

The [launcher](../../scripts/proofs/replay-guarded-witness-finality.py) assembles
the bundle from the offline proof run. The [Rust client test](../../runtime/tests/typed_witness_localnet/guarded.rs)
deploys once at total 0. The first call selects the yes branch and writes 7.
The second starts from the first call's finalized state, selects the no
branch and writes 0. Both branches use the same verifier and journal
entry, `guarded/last`.

After broadcasting the first call, the host drops the client before
returning the submission acknowledgement. The replacement client uses
the retained contract target, descriptor, attempt ID and private recovery
context to reload the signed attempt from a reopened directory. The test
rejects a second broadcast and compares the recovered transaction digest
with the original. The second call uses the recovered state token.

Before each private commit, the client checks the finalized state against
the node and reads the previous private value. The test decodes the signed
transaction, checks the installed verifier against the pinned key and
verifies the proof using the intent binding, communication commitment and
20 expected Impact fields. Changing each field in turn gives 44 rejections
across the two calls. After each commit the test reopens the directory
journal and checks the typed value and revision. The launcher compares
inclusion and finalization hashes with the node before teardown.

The replay removes the chain, journal, generated bundle and temporary keys
on exit. This test drops a client inside one running process. A machine
restart, disk failure and loss of the private recovery context fall
outside this check.

On 16 December 2026, revision `f23a20254c58b177a94387ee0ebef8e7d4681579`
produced bundle manifest SHA-256
`2f3132527843911979ce8da03b1a2b79f5cb23928f7bfec01a1646a179966e90`.
The following identifiers belong to one disposable chain. A fresh run
generates new transactions.

| Action | Block | Private revision | Transaction ID |
| --- | ---: | --- | --- |
| Deploy | 5 | r1 | `dff79be60e62048e8ef92e304357e6579da13b67c3a4ee16e4951846feaca6ae` |
| Yes, recovered | 8 | r2 | `bcab7e7f74b0bba4067bbabf770618da2dac49fbcaeea47b6c3d74a62e93991f` |
| No | 11 | r3 | `de74c2e9f827d8863086ef26619e6bc4045582662a2d8fe6fe81b5bb8a6369fc` |

The finalized contract state at total 7 had SHA-256
`6b057f18f73e819cbb113c8b093ae783522686172b3ea952186dd427e5a48ac2`.
Deployment and the final call both produced the zero-state digest
`e2f912181d33b45f16389c59fcaeeef10031f87a270c9f9e5138aa608e98908c`.
