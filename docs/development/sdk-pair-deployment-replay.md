# SDK Pair deployment replay

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Run these commands from the repository root. The bundle replay uses the
Lean compiler of this checkout, the locked Rust 1.100.0 bundle
tool, and the cached Darwin ARM64 ZKIR build under
`build/zkir` in the shared checkout. The ZKIR build manifest
records native revision `57039d9cb4648424f563197b07be89dd198df704`. The builder
checks the manifest digest, binary digest, and reported CLI version. The
manifest names the compiler of this checkout by its
[content digest](portable-artifacts.md#which-compiler-a-bundle-names), and the separate
registry check verifies the compiler output bytes.

## Generate the bundles offline

Use the shared caches selected by `scripts/noctium-dev-env.sh`. Install the
toolchain and populate those caches before running the replay. Build
`noctium-bundle` from the local Cargo cache after sourcing the environment
script.

```sh
cargo +1.100.0 build --locked --offline --manifest-path runtime/Cargo.toml \
  --bin noctium-bundle
```

The commands below create a fresh output directory per run and retain the
same directory structure as the original replay.

```sh
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
w=$(mktemp -d "$(pwd -P)/build/experiments/sdk-pair-deployment.XXXXXX")
mkdir -p "$w/scalar-conformance" "$w/constructor-conformance/full"

.lake/build/bin/noctium compile tests/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --emit control --bindings typescript \
  --output "$w/scalar-conformance/first"

bash scripts/proofs/check-sdk-inventory.sh "$w/constructor-conformance/full" \
  "$w/scalar-conformance/first"

python3 -B scripts/proofs/build-sdk-pair-deployments.py \
  --registry "$w/constructor-conformance/full/sdk-registry.json" \
  --artifacts "$w/scalar-conformance/first" \
  --parameters "$NOCTIUM_CHECKOUT/build/verified-params" \
  --zkir "$NOCTIUM_CHECKOUT/build/zkir/bin/zkir" \
  --bundle-cli "$CARGO_TARGET_DIR/debug/noctium-bundle" \
  --output "$w/pair-deploy-bundles"
```

Two builds produced the same registry and bundle files. The registry SHA-256 is
`8824961be754eb33c005254a8bceb5774aed545e5ef5fa107b6fe26075b96275`.
The builder checks the source, full compiler metadata, operation Impact
plan, ZKIR and TypeScript bytes against the registry. It also checks the
witness binding and witness control bytes for each claim. All three bundles
retain the original `noctium.json`. The builder checks the target profile
and runtime header separately.

| Operation | Bundle directory |
| --- | --- |
| `TypedWitness.PairWitness.claim` | `pair-witness` |
| `TypedWitness.PairCallArguments.claim` | `pair-arguments` |
| `TypedWitness.PairCaller.forward` | `pair-caller` |

Key generation uses copies of only the checked
`bls_midnight_2p9` file in an isolated `MIDNIGHT_PP` directory. The Rust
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
port 39944. The runner creates a disposable Ledger 10 development node and
its relay. A successful run writes the validated deployment report to stdout.

```sh
python3 -B scripts/proofs/replay-sdk-pair-finality.py \
  "$w/pair-deploy-bundles/deployments.json" "$w/constructor-conformance/full/sdk-registry.json" \
  > "$w/pair-deployment-finality.json"
```

The runner verifies three ordered deployment receipts, the
installed verifier bytes, initial totals of zero, and the caller route
pointing to the deployed PairCallArguments contract. The [retained run](sdk-pair-finality.json)
finalized the three deployments at heights 5, 8 and 11. Each claim state
occupied 1,486 bytes. The caller state occupied 1,556 bytes.

The Python runner rechecked starting and finalized block identities, exact
extrinsic positions and state bytes at inclusion and finality. The ledger
supplied finality. No claims or foreign calls were dispatched. These
development receipts grant no release credit.

The last run also checked the aligned cell in each finalized ledger directly
against the expected zero field or the raw callee address bytes. This
comparison does not reuse the plan-driven state constructor.

## Funded PairWitness call

Use the bundles built above. Run each funded replay separately so the
disposable Ledger 10 node owns port 39944 for the duration of its run.

```sh
python3 -B scripts/proofs/replay-sdk-pair-witness-call.py \
  "$w/pair-deploy-bundles/pair-witness" "$w/constructor-conformance/full/sdk-registry.json" \
  > "$w/witness-call.json"
```

The [retained call](sdk-pair-witness-call.json) used a new ledger. The
deployment finalized at height 5 and the call at 8. The typed provider
ran once. The client dropped the submission acknowledgement, reopened
its journal and recovered the original transaction without rebroadcast.
The Rust host verified the K9 proof against the installed key and checked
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

The [retained run](sdk-pair-callee-recovery.json) deployed PairCallArguments
at block 4 and PairCaller at block 7 on a separate Ledger 10 network. One
intent called forward and claim in order at block 10. Rust checked the transaction
binding and one event per contract. The caller kept its route. The callee
total rose from 0 to 14. Both installed verifier keys matched their bundles.

Python checked the canonical extrinsic hash and both contract snapshots
at the same inclusion. Rust supplies the transaction and intent IDs.
The offline check pins the report bytes. This fixture uses direct witness
execution. The same run [recovers the callee journal](#callee-journal-recovery).
General caller authorization and crash recovery across both contracts need
separate evidence.

The expanded offline preflight also verifies four mismatches before
dispatch. Both offers pass individually. The join rejects a changed
request flag even though the callee returns the same amount and writes
the same total. A wrong opening, reversed order and a different route
also fail the join.

## Independent inclusion check

After the call settles, a separate Rust process opens a read-only
connection. It decodes each included extrinsic, re-encodes the envelope
with the node metadata and reconstructs the transaction and intent IDs from
the native bytes. The observer checks the ordered forward and claim actions,
events and both state snapshots. A new record names this observer and the
SHA-256 of the evidence that it confirmed. A record whose call differs from
that evidence is refused.

The observer then decodes the states of both contracts after their deployments
and after the call. It opens the pinned bundles for the plan and the verifier
key. The called contract must hold total 0 before the call and 14 after it, in
the one byte that the plan gives a `UInt 8`. The caller must hold the address
of the called contract as its route both times. The verifier key must be the
one in the bundle, and the call may change nothing else in either contract. The
result in the evidence must be equal to these decoded values. All four records,
with one private writer and with two, name this observer.

The runs with and without a killed writer share no transaction IDs, intent
IDs, contract addresses or extrinsic hashes.

The submitting Rust test checks the link between the two calls. Both processes
trust the local development node for finality.

## Independent PairWitness receipt and proof audit

The [retained PairWitness audit](sdk-pair-witness-audit.json) covers
deployment at block 4 and claim at block 7 on a new development ledger.
The auditor checked the proof with the pinned K9 parameters and the
ledger verifier parameters. It then changed each of the 22 public fields
separately and confirmed rejection. The deployed identity section of the
[SDK coverage report](sdk-operation-coverage.md) links this audit only
to PairWitness. A fresh replay produces new transaction identities.

Build the standalone Rust auditor from the locked toolchain and offline Cargo
cache. The command requires the localnet feature.

```sh
cargo +1.100.0 build --locked --offline --manifest-path runtime/Cargo.toml \
  --features localnet \
  --example sdk_pair_witness_receipt_audit
```

Use the PairWitness bundle and registry generated above. The script runs its
bundle, registry, parameter and Rust selector preflight before starting a
fresh disposable Ledger 10 node. `--preflight` stops after those checks and
prints nothing.

```sh
python3 -B scripts/proofs/audit-sdk-pair-witness.py \
  "$w/pair-deploy-bundles/pair-witness" \
  "$w/constructor-conformance/full/sdk-registry.json" \
  "$CARGO_TARGET_DIR/debug/examples/sdk_pair_witness_receipt_audit" \
  --preflight
```

Run the full replay without `--preflight`. It needs the local node and relay
images, a working Docker daemon, and loopback port 39944. The Python runner
sends the deployment and call receipt projection to the separate Rust auditor
while the disposable node is available. The auditor receives the node endpoint
and K9 parameter path as arguments. It checks the PairWitness key, pinned state
hashes, the total transition from 0 to 14, and the call proof public statement.
It also checks fresh finalized chain, block and extrinsic identities, the full
success receipt, and cold state. Its JSON response must match the input
projection exactly. The Python runner validates the report against the pinned
bundle, checks the new contract address and receipt identities against the
retained PairWitness report, and compares the auditor binary digest before and
after use. Before accepting the valid pair, it sends a pair with a corrupted
call extrinsic hash and requires failure with empty stdout. The accepted output
must echo the valid projection exactly, including JSON value types. Save the
output if you want to retain a replay result.

```sh
python3 -B scripts/proofs/audit-sdk-pair-witness.py \
  "$w/pair-deploy-bundles/pair-witness" \
  "$w/constructor-conformance/full/sdk-registry.json" \
  "$CARGO_TARGET_DIR/debug/examples/sdk_pair_witness_receipt_audit" \
  > "$w/pair-witness-independent-audit.json"
```

The report uses `auditScope: independentPublicLedgerReceiptAndProof` and
sets `releaseCredit` to false. This audit covers the public deployment and
call receipt pair and the proof check performed by the separate Rust example.
It does not establish the private provider argument, journal revision or commit
ordering. It does not provide release credit or replace the local node's
finality.

## Callee journal recovery

The composed command also recovers the journal of the callee in the [same run](sdk-pair-callee-recovery.json).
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
test checks actual reobservation for the single callee journal.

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
and both filesystem schedules. These schedules start after both journals
reach the accepted phase.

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

## Replay one funded call with two private writers

Run from the repository root with the standard Pair bundles and registry
in `$w`, as generated above. The private caller imports
`tests/WitnessSource.lean` and uses the same ordered claim ABI as
`TypedWitness.PairCaller.forward`. The caller authenticates the amount
with a typed provider, stages one write to its own namespace and reads
the callee address from route slot 0. The replay uses the existing
`TypedWitness.PairCallArguments.claim`
bundle. The private caller bundle has its own config and manifest pin
outside the six-operation SDK registry.

Use the Lean compiler from this checkout and the same native ZKIR and
bundle tools as above. The source check compares the caller's emitted
claim and route read with the standard caller and checks the witness
binding, private write and constrained reply.

```sh
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
private_run=$(mktemp -d "$(pwd -P)/build/experiments/private-pair.XXXXXX")

bash tests/pair-private-caller.sh "$private_run/emitted"

python3 -B scripts/proofs/build-private-pair-caller.py \
  --artifacts "$private_run/emitted/caller" \
  --parameters "$NOCTIUM_CHECKOUT/build/verified-params" \
  --zkir "$NOCTIUM_CHECKOUT/build/zkir/bin/zkir" \
  --bundle-cli "$CARGO_TARGET_DIR/debug/noctium-bundle" \
  --output "$private_run/private-caller-bundle"

NOCTIUM_PRIVATE_CALLER_ARTIFACTS="$private_run/emitted/caller" \
NOCTIUM_PRIVATE_CALLER_CONFIG="$private_run/private-caller-bundle/deployments.json" \
python3 -B tests/test_private_pair_caller_bundle.py -v
```

The replay pins both bundles and verifies the installed verifier bytes
against them. The private manifest covers both Lean sources, compiler
metadata, ZKIR, Impact plan, witness binding, witness control, target,
runtime ABI, toolchain and keys. The builder checks
its source and ABI pins before checking the K9 parameters and generating keys.
The [builder](../../scripts/proofs/build-private-pair-caller.py) rejects the
current copies of `tests/PairPrivateCaller.lean`, `tests/WitnessSource.lean`
and `runtime/include/noctium_native.h` at the pin check. The table describes
an earlier build. Reproduction with current sources needs evidence.

| Artifact | Retained build SHA-256 |
| --- | --- |
| Private caller bundle manifest | `597db899a0e74585330fcb0cfe2616619f582f4c20e72342eb50be7ca53c4968` |
| Private caller verifier key | `486563b925b3f1820294a46ac42b544966b92c07f4fad9f23d8a8bf90a46a456` |
| `tests/PairPrivateCaller.lean` | `6856d66d61595ae3060944393972b507b744f306edc08cffe0a6c4604a587d04` |
| Imported `tests/WitnessSource.lean` | `2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8` |
| Caller compiler metadata | `2df7d65e928e46cdeb40c088a91a43e68ecc96ec2eadd6985301df2e03d17dd6` |
| Caller ZKIR | `00bc65b746d6b04de69d9e4bcadcc526817da3f047c1981040b2afa99f69ee7f` |
| Caller Impact plan | `3bd6e21fc38848c9f412fd6cdeb0581b9c8db2870845e2658cde607b13bfe204` |
| Caller witness binding | `f213ec1fa010e6dcadc762bbd3699d0db88b7b5aa30e93d47df71adccbe5bb52` |
| Caller witness control | `21602a33c5773022642e9cc753e6b09431f312702c32ba21cb10be6f0692c2e6` |
| Ledger 10 ZKIR 4.0.0-rc.2 target | `3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871` |
| Runtime ABI header | `5378ce6a1fca470af460a58164872612ac3a6a6c3fc5f388465ca8e04ce84e84` |
| Local native ZKIR build manifest | `fbdc52edfc3e677ea27c4281951ad9df0ac4cc15992c00433269958bc12e4ec9` |
| K9 proving parameters | `b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd` |
| Existing callee bundle manifest | `8b325c5d29ff2c8f02f9f8b96ee77fabd0bda0e0723f6920452482a082108274` |
| Existing callee verifier key | `3bc10c07d8b3a3156ac39d6b291888549e825a4c874f0feffc91cf213452bca3` |

Preflight checks the registry, bundle files, development parameters and
native witness paths without starting a node. The live command also
requires the cached node and relay images, Docker and free loopback port
39944. Run one live replay at a time.

```sh
pair_config="$w/pair-deploy-bundles/deployments.json"
pair_registry="$w/constructor-conformance/full/sdk-registry.json"
private_config="$private_run/private-caller-bundle/deployments.json"

python3 -B scripts/proofs/replay-private-pair-finality.py \
  "$pair_config" "$pair_registry" "$private_config" --preflight

python3 -B scripts/proofs/replay-private-pair-finality.py \
  "$pair_config" "$pair_registry" "$private_config" \
  > "$private_run/private-pair-finality.json"
```

The live runner requires both deployments and one finalized transaction
with the ordered caller and callee actions. It checks both contract states
and invokes a separate, read-only inclusion observer. Three fresh Rust
processes then reopen the private journals and reobserve finality. The
first syncs the caller write and receipt before injecting a store reply
failure. The second retrieves that receipt and commits the callee. The
third confirms both terminal receipts with zero exchanges. The public
report omits the journal, recovery contexts and private values.

The schedule exercises one lost store reply on a disposable development
ledger. Each namespace has an independent compare-and-exchange. The
fixture trusts the local node for finality and the private recovery
directory for authority. Power-loss durability and deployed-network
qualification require separate evidence.

The [26 December development run](sdk-private-pair-finality.json)
deployed the callee at height 4 and the caller at height 7. Their shared
call finalized at height 10. The three recovery processes issued 1, 2
and 0 store exchanges. The second process retrieved the first receipt
without advancing the caller revision again. Both revisions ended at r1.

## Interrupt the caller before its first reply

With the same configs and registry, run a second disposable ledger.

```bash
python3 -B scripts/proofs/replay-private-pair-finality.py \
  "$pair_config" "$pair_registry" "$private_config" --interrupt-writer \
  > "$private_run/private-pair-interruption.json"
python3 -B tests/test_private_pair_finality.py
```

The [interruption record](sdk-private-pair-interruption.json) covers a
different transaction at heights 5, 8 and 11.
After one successful exchange, the writer checked the caller at r1
and the callee at r0. The parent matched the sync marker to its child
PID and required a SIGKILL exit. The next process checked both pending
journal records and the caller receipt before recovering both writes.
Terminal replay issued zero exchanges. The test covers process death.
The host and development node kept running.
