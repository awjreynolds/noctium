# SDK Pair deployment replay

Run these commands from the repository root. The bundle replay uses the
existing Lean compiler for source revision
`6aa2e53fa40eeca70a112cafb236d306c88c4362`, the locked Rust 1.100.0 bundle
tool with `zkir-321`, and the cached Darwin ARM64 ZKIR build under
`build/experiments/1608-zkir` in the shared checkout. The ZKIR build manifest
records native revision `7a51b3385bbf4bce3604df87a7c70867c9ab43c0`. The builder
checks the manifest digest, binary digest, and reported CLI version. The
compiler revision argument records the source revision, and the separate
registry check verifies the compiler output bytes.

## Generate the bundles offline

Use the shared caches selected by `scripts/noctium-dev-env.sh`. Install the
toolchain and populate those caches before running the replay. The existing
`noctium-bundle` executable must support the `zkir-321` target. If it needs
rebuilding from the local Cargo cache, run the following after sourcing the
environment script.

```sh
cargo +1.100.0 build --locked --offline --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --bin noctium-bundle
```

The commands below create a fresh output directory per run and retain the
same directory structure as the original replay.

```sh
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
w=$(mktemp -d "$(pwd -P)/build/experiments/sdk-pair-deployment.XXXXXX")
mkdir -p "$w/scalar-conformance" "$w/constructor-conformance/full"

.lake/build/bin/noctium compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --emit control --bindings typescript \
  --output "$w/scalar-conformance/first"

bash scripts/proofs/check-sdk-inventory.sh "$w/constructor-conformance/full" \
  "$w/scalar-conformance/first"

python3 -B scripts/proofs/build-sdk-pair-deployments.py \
  --registry "$w/constructor-conformance/full/sdk-registry.json" \
  --artifacts "$w/scalar-conformance/first" \
  --parameters "$NOCTIUM_CHECKOUT/build/verified-params/ledger-9-zkir-321" \
  --zkir "$NOCTIUM_CHECKOUT/build/experiments/1608-zkir/bin/zkir" \
  --bundle-cli "$CARGO_TARGET_DIR/debug/noctium-bundle" \
  --compiler-revision 6aa2e53fa40eeca70a112cafb236d306c88c4362 \
  --output "$w/pair-deploy-bundles"
```

The original run used the reviewed registry and compiler artifacts under
`build/experiments/bb11`. A fresh emission from the existing compiler matched
`scalar-conformance/first` byte for byte before bundle assembly. The registry
SHA-256 is
`64472b8eb1e7057c31c8f7712746ce6c48f6ee9f80c0057737160e8b0414b6ac`.
The builder checks the source, full compiler metadata, operation Impact
plan, ZKIR and TypeScript bytes against the registry. It also checks the
witness binding and witness control bytes for each claim. All three bundles
retain the original `noctium.json`. The builder checks the target profile,
runtime header, and `tests/deployment57-public/ledger.params` separately.

| Operation | Bundle directory | Circuit size |
| --- | --- | --- |
| `TypedWitness.PairWitness.claim` | `pair-witness` | K7, 86 rows |
| `TypedWitness.PairCallArguments.claim` | `pair-arguments` | K7, 108 rows |
| `TypedWitness.PairCaller.forward` | `pair-caller` | K8, 234 rows |

Key generation uses copies of only the checked `bls_midnight_2p7` and
`bls_midnight_2p8` files in an isolated `MIDNIGHT_PP` directory. The Rust
bundle CLI assembles each bundle and verifies it against its manifest digest.
The final `deployments.json` maps each qualified operation to its absolute
bundle directory and `manifestSha256`. The finality runner checks those
manifest digests and verifier keys against its own pins.

## Check the negative controls

```sh
NOCTIUM_PAIR_DEPLOYMENT_REGISTRY="$w/constructor-conformance/full/sdk-registry.json" \
NOCTIUM_PAIR_DEPLOYMENT_ARTIFACTS="$w/scalar-conformance/first" \
NOCTIUM_PAIR_DEPLOYMENT_CONFIG="$w/pair-deploy-bundles/deployments.json" \
python3 -B tests/test_sdk_pair_deployments.py -v
```

All four focused tests passed. The tests reject a changed registry, changes
to a circuit, witness control or TypeScript binding, and a verifier key
copied from the other claim bundle. The crossed verifier produces
`digest_mismatch`. During mutation testing, bypassing the registry check
failed the altered-registry test. Bypassing the selected artifact check
failed all three altered-artifact subcases. Both mutations ran separately
in memory. The unchanged builder passed all four tests again.

## Run the deployment replay

Preflight checks the registry, pair bundle pins and local funding inputs,
then runs the Rust bundle preflight offline.

```sh
python3 -B scripts/proofs/replay-sdk-pair-finality.py \
  "$w/pair-deploy-bundles/deployments.json" "$w/constructor-conformance/full/sdk-registry.json" --preflight
```

The live run additionally requires the pinned node and relay Docker images
in the local image cache, an available Docker daemon, and a free loopback
port 39944. The runner creates a disposable Ledger 9 development node and
its relay. A successful run writes the validated deployment report to stdout.

```sh
python3 -B scripts/proofs/replay-sdk-pair-finality.py \
  "$w/pair-deploy-bundles/deployments.json" "$w/constructor-conformance/full/sdk-registry.json" \
  > "$w/pair-deployment-finality.json"
```

The runner verifies three ordered deployment receipts, the
installed V3 verifier bytes, initial totals of zero, and the caller route
pointing to the deployed PairCallArguments contract. Two independent builds produced identical bundle files. Three fresh
ledgers finalized all three deployments, first at heights 12, 15 and 18
then at 5, 8 and 11, and finally at 5, 8, 11. Each run used three new
addresses. All three produced the same verifier digests. The [retained third
run](sdk-pair-finality.json) includes the three addresses, block and
extrinsic identities and final state digests. The claim states each occupied
1,482 bytes. The caller state occupied 1,552 bytes.

The Python runner rechecked starting and finalized block identities, exact
extrinsic positions and state bytes at inclusion and finality. The ledger
supplied finality. No claims or foreign calls were dispatched. These
development receipts grant no release credit.

The last run also checked the aligned cell in each finalized ledger directly
against the expected zero field or the raw callee address bytes. This
comparison does not reuse the plan-driven state constructor.

## Funded PairWitness call

Use the bundles built above. Run each funded replay separately so the
disposable Ledger 9 node owns port 39944 for the duration of its run.

```sh
python3 -B scripts/proofs/replay-sdk-pair-witness-call.py \
  "$w/pair-deploy-bundles/pair-witness" "$w/constructor-conformance/full/sdk-registry.json" \
  > "$w/witness-call.json"
```

The [retained call](sdk-pair-witness-call.json) used a new ledger. The
deployment finalized at height 9 and the call at 12. The typed provider
ran once. The client dropped the submission acknowledgement, reopened
its journal and recovered the original transaction without rebroadcast.
The Rust host verified the K7 proof against the installed key and checked
20 Impact fields before the private commit. The ledger total reached 14.
The reopened journal confirmed a single commit after finality. The report
records the equality check without exporting the private value or revision.
The replay uses the Rust client and an isolated development provider.

## Funded caller and callee

Use the same bundles and registry. The composed preflight checks both
parameter sets, the bundle inventory and the witness response before
starting a node. Add `--preflight` to stop after those checks.

```sh
python3 -B scripts/proofs/replay-sdk-pair-finality.py \
  "$w/pair-deploy-bundles/deployments.json" "$w/constructor-conformance/full/sdk-registry.json" \
  --composed > "$w/pair-composed.json"
```

The [retained run](sdk-pair-composed-call.json) deployed PairCallArguments
at block 4 and PairCaller at block 7 on a separate ledger. One intent
called forward and claim in order at block 10. Rust checked the transaction
binding and one event per contract. The caller kept its route. The callee
total rose from 0 to 14. Both installed verifier keys matched their bundles.

Python checked the canonical extrinsic hash and both contract snapshots
at the same inclusion. Rust supplies the transaction and intent IDs.
The offline check pins the report bytes. This fixture uses direct witness
execution. Private journal recovery belongs to the separate PairWitness
run above. General caller authorization and crash recovery across both
contracts need separate evidence.

The expanded offline preflight also verifies four mismatches before
dispatch. Both offers pass individually. The join rejects a changed
request flag even though the callee returns the same amount and writes
the same total. A wrong opening, reversed order and a different route
also fail the join.

## Independent inclusion check

A [second funded replay](sdk-pair-cold-audit.json) deployed the same
artifacts at blocks 5 and 8 and settled at block 11. A separate Rust
process opened a read-only connection. It decoded each included extrinsic,
re-encoded the envelope with the node metadata and reconstructed the
transaction and intent IDs from the native bytes. The observer checked
the ordered forward and claim actions, events and both state snapshots.
The original and second runs share no transaction IDs, intent IDs,
contract addresses or extrinsic hashes.

The observer checks inclusion. The submitting Rust test checks the link
between the two calls, installed keys and decoded total. Both processes
trust the local development node for finality.

## Callee journal recovery

The current composed command runs a [third schedule](sdk-pair-callee-recovery.json).
The caller owns the public transaction. Only the callee stages a private
write. Rust binds the completed invocation to the second of two ordered,
linked actions and persists a version 2 record. A fresh process needs the
trusted immutable digest and must observe both finalized states before
requesting a private commit. The ordinary single-call loader refuses
this record.

After the independent inclusion check, three fresh processes reopen the
journal. The first writes once and loses the acknowledgement. The second
retrieves the original receipt and checks the host revision. The third
restores the terminal state without a store exchange. The public report
omits the journal, staged value and recovery context. The test trusts
the local recovery directory and exercises process restarts, not power loss.

The [Lean model](../../proofs/SDKPairCalleeFinality.lean) connects the staged
batch to the native call checks and finality conditions. The replay exports
five theorem roots for a separate kernel check. The model assumes host
authentication, route binding, atomic compare-and-exchange and retained
receipts. Its snapshot comparison concerns one observation. The funded
test checks actual reobservation. Recovery of two private journals in one
transaction remains open.

## Interrupting the callee writer

Add `--kill-after-cas` to the composed command to run the
[process interruption schedule](sdk-pair-callee-interruption.json).
On a new ledger the deployments finalized at blocks 5 and 8. The call
settled at block 11. The parent launched the Rust test directly and
checked the child PID on a flushed checkpoint line. The writer reached
the checkpoint after syncing the private write and receipt and checking
the stored value. The parent sent SIGKILL before the host received a reply
and verified the exit status. A new process recovered the cached response.
The terminal process issued zero exchanges. This test covers process
loss on a running machine. Power failure needs a separate test.

## Two private writers in the development store

Sharing a transaction ID does not make two private writes atomic.
The [journal proof](../../proofs/SDKTwoWriterRecovery.lean) starts with
two accepted attempts in different namespaces. It assumes distinct
attempt IDs, an atomic exchange for each request and retained receipts.
The first revision matches. After a lost reply, retrying returns the
first receipt without another write. The second request commits if its
own base still matches and there is revision space. A stale base leaves
the first commit in place and records a conflict for the second.
Either receipt survives subsequent requests under the model assumptions.

The [filesystem tests](../../runtime/src/localnet_store.rs) bind two host
journals to one sealed single-action test transaction. The names caller
and callee identify storage namespaces only. The tests supply the submitted and
accepted phases directly. Reopening the directory recovers both commits
in one schedule. In the other, a competing write changes the second
namespace before the second exchange. The conflict keeps revision 1
after a later write advances the namespace to revision 2.

Run `bash sdk/typescript/test/journal.sh "$archive"` to check the two
Lean roots, [three examples](../../scripts/proofs/SDKTwoWriterRecovery.lean)
and both filesystem schedules. The funded composition above still has
one private writer. A protocol for dispatch and recovery with two
authorized writers requires separate work.

## One dispatch with two private journals

The Rust [ComposedPair client](../../runtime/src/client/composed_pair.rs)
accepts an already prepared native transaction with one caller linked
to one callee. Each host runtime must have finished staging writes for its
own address and entrypoint. The two attempt IDs and namespaces must differ.
The host keeps both preparation contexts and the ordered immutable digest
in trusted storage before dispatch.

The caller and callee records use versions 3 and 4. The previous loaders
refuse both. Each record binds its peer through the pair digest. The
client persists both records before submission. If only the first
preparation reached disk, the host must reconstruct the same inputs.
After both Submitted writes, recovery only observes. A crash immediately
before broadcast can therefore leave an unknown outcome until the host
resolves submission. There is no automatic rebroadcast.

One full observation must match the entire sealed transaction and both
predicted states. A partial result authorizes neither private exchange.
After a lost reply, reopening both journals and reobserving finality
allows either exchange to return its original receipt. A rejection
recorded for one participant completes the other rejection on recovery.
The caller and callee have independent outcomes. A stale namespace can
conflict even when the other write succeeds.

The [dispatch tests](../../runtime/src/client/composed_pair_dispatch.rs)
interrupt each of the four pre-dispatch acknowledgements. The
[recovery tests](../../runtime/src/client/composed_pair_tests.rs) and
[refusal cases](../../runtime/src/client/composed_pair_refusals.rs) use a
sealed two-action fixture, a simulated chain adapter and real directory
journals.
