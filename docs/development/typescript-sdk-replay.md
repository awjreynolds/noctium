# Ledger 9 TypeScript SDK replay

This development check covers the ScalarWitness.claim fixture. Issues
[#95](https://github.com/awjreynolds/noctium/issues/95) and
[#98](https://github.com/awjreynolds/noctium/issues/98) still govern release
assurance and private-state evidence. The replay carries no release approval.

## Run the check

From the repository root, set NOCTIUM_REPLAY_FIXTURE to the absolute K7
fixture directory containing the pinned bundle, web/srs and web/client.json.
Set NOCTIUM_REPLAY_PARAMETERS to the development funding parameter cache and
CHROME to the Chrome executable. Install the tools listed in the
[SDK guide](../../sdk/typescript/README.md#install-the-private-proof-sdk).
Keep loopback port 39944 free and load the development node and relay images
pinned by [the disposable node helper](../../scripts/proofs/replay-bounded-scalars-finality.py).
The helper starts a private Docker network with a loopback RPC relay. Each
scenario uses the public development wallet on its own new ledger.

```sh
sdk/typescript/test/qualify.sh
```

The command builds Lean, checks type errors, builds the package and runs
proof and transaction tests. The installed transaction check generates one
[Lean contract](../../tests/WitnessSource.lean) module. The
[shared build](../../sdk/typescript/test/shared-client.mjs) compiles the
[client](../../sdk/typescript/test/proof/app.ts), [recovery code](../../sdk/typescript/test/proof/recover.ts)
and generated binding once against one installation. Node imports the same
JavaScript files the loopback server serves to Chrome. Each worker supplies
its host setup and providers. The WASM driver retains
a proved call to start its deployment. The stateful Node driver uses the
finalized deployment state as the input to the call proof.

The source workflow and installed transaction replay check the reviewed
SHA-256 digests of all three TypeScript inputs before bundling. Changing a
client requires reviewing its source and updating its pin. The check rejects
a platform branch, a duplicate ABI type and a handwritten binding change.
It also restricts the build inputs to those files and the two portable SDK
modules, and rejects external imports. These checks cover the reviewed
fixture. They do not classify arbitrary TypeScript programs.

The two clean proof installs still check Node and browser module resolution
separately. The shared `protocolVersions` object describes SDK support.
It does not query a running native library. The proof workers check their
own wire format separately.

The worker checks the public input projection and dispatches five typed
witness requests. The development provider refuses the first signing request.
The next preparation receives approval. Each host submits normally and on a
separate ledger loses the call submission acknowledgement. A new process or
worker reloads the attempt, observes the original transaction and checks
the finalized receipt and state. The typed cell read checks the plan and
state pins. A retry must preserve the private revision. Only the application
journal handles private values. The evidence excludes private data, transaction
bodies, wallet material, recovery bytes and provider arguments.

## Operation identity

The [offline check](../../sdk/typescript/test/operation-profile.mjs) pins the
compiler registry and the K7 bundle manifest independently. It verifies all
twelve payloads against the pinned manifest. The compile step
includes host control plans to match the original fixture. Removing only the
four TypeScript binding rows must reproduce the complete K7 metadata as JSON.
The check verifies each ABI 1 binding file against its registry digest.
For ScalarWitness.claim the fresh circuit, Impact plan, witness binding and
witness control bytes must also match the bundle. The Lean source and Ledger
9 target must match their manifest entries.

Before starting a ledger, the [inventory check](../../scripts/proofs/check-sdk-inventory.sh)
reads the Lean declarations and checks the same WitnessSource compiler output
used by the client. It also checks ConstructorPreflight as part of the pinned
inventory. The replay checks all 22 WitnessSource files against this inventory,
including files for operations outside the transaction.

Each result carries a version 2 `operationProfile` with the registry digest,
Lean declaration, entrypoint index, source digest, target digest and scope
`development-replay`. The runner compares both hosts' manifest pins and the
browser plan pin with the record. PairWitness.claim, PairCallArguments.claim
and PairCaller.forward appear in the registry but have no transaction evidence
from this replay. The record grants no release approval or proof of privacy.

To check identity and the thirteen rejection cases without starting a ledger,
run the following from the repository root after building the compiler.

```sh
(
  set -eu
  mkdir -p build/experiments
  work=$(mktemp -d "$PWD/build/experiments/sdk-profile.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  .lake/build/bin/noctium compile tests/WitnessSource.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit ledger --emit witness --emit control --bindings typescript \
    --output "$work/compiled"
  bash scripts/proofs/check-sdk-inventory.sh "$work" "$work/compiled"
  node sdk/typescript/test/check-operation.mjs "$work" "$NOCTIUM_REPLAY_FIXTURE/bundle"
  python3 -B sdk/typescript/test/check-replay-evidence.py "$work/operation.json"
  cat "$work/sdk-registry.txt" "$work/operation.json"
)
```

## Recovery and read access

A recovery source supplies the expected contract address, transaction ID,
attempt ID and plan digest. Starting a new recovery immediately disables
reads. Only the latest uncancelled completion matching all identifiers
restores access. The first valid result fixes the block hash, height and
state digest for the lifetime of this transport.

The [finality model](../../proofs/SDKFinality.lean) separates a durable
observation from the later commit response. The store checks the attempt,
transaction, authenticated namespace and digest before applying a fresh
write. A retry after a lost store acknowledgement returns the cached
receipt. The live lost-acknowledgement run drops a submission response,
a different failure point.

A commit response with changed finality leaves the exposed attempt
uncertain. The caller has no evidence of rollback. The
[driver tests](../../sdk/typescript/test/transaction.test.mjs) distinguish
this outcome from rejection and conflict on both fresh and restored calls.
The model assumes atomic persistence, retained receipts, authenticated
request digests and decoded finality. In particular, a new recovery
transport has no previous pin. Equality with a previous commit receipt
requires separate evidence. The model includes a counterexample where
the first recovery accepts a different snapshot for the same target.

The [Lean recovery model](../../proofs/SDKRecovery.lean) checks these
decisions after receipt authentication. `ready_iff` states the conditions
for success. `immutable_pin` protects the first accepted snapshot.
`late_sequence` covers any number of earlier completions in arbitrary
order. `crossed_two_run` observes the error class and read permission for
two mismatched targets. The model assumes fresh tokens and one settlement
per callback. It excludes timing, provider errors and host storage. Rust
checks plan and snapshot digests when reading each cell.

Both hosts replay a pair of synthetic callbacks using the real finalized
receipt after a successful read. The newer callback changes the contract
address. The original reply arrives last. The caller must see
`invalid_reply`, then `uncertain`, with zero subsequent cell requests.
This check runs locally inside each worker without another submission.

## Journal observer and shared results

The [observer replay](observer-policy.md) connects these checks to the
claim, conditional mint and composed call policies.

The [journal proof](../../proofs/SDKJournal.lean) covers the sequence of
refusals, conflicts, commits and returned revisions. In `history_two_run`,
two runs start with equal revisions and corresponding cached receipts.
Each pair of requests shares the attempt ID, transaction, namespace, base
revision and acceptance decision. One injective renaming relates the opaque
digests across the entire history. The private writes and their counts
may differ. Lean proves equal observations and preserves the relation on
revisions and caches after every paired history. Counterexamples show how
a different acceptance decision or a collapsed digest changes the result.

This observer excludes scheduling, timing, provider traffic, storage contents
and the cryptographic construction of the digest. The model assumes atomic
persistence and authenticated requests. The host tests exercise those
boundaries separately.

The [replay reporter](../../sdk/typescript/test/replay_evidence.py) checks
the exact development operation record before exposing any of its fields.
It accepts canonical positive 64-bit decimal heights and checks the fixture's
commit and recovery outcomes. Both scenarios must pass before the first
result prints. Only the two JSON results are intended for sharing. Local
build logs and subprocess diagnostics fall outside this projection.
The offline tests inject extra private fields, malformed heights, changed
scope, wrong artifact digests and inconsistent commit evidence.

## Tested inputs

The tested archive used the SDK at `636f5a82`.
The local build used macOS arm64, Node 24.14.1, npm 11.11.0, TypeScript
5.9.3, esbuild 0.28.2, Chrome 159.0.8154.107, Lean 4.35.0, Rust 1.100.0
and wasm-bindgen 0.2.130. The target was midnight-ledger-9-zkir-3.2.1,
binding and runtime ABI 1, witness protocol 2. Binary hashes identify one
build. Rebuilds on other machines need fresh evidence.

| Input | SHA-256 |
| --- | --- |
| SDK inventory (canonical JSON including final newline) | `64472b8eb1e7057c31c8f7712746ce6c48f6ee9f80c0057737160e8b0414b6ac` |
| Development operation profile v2 (compact JSON without final newline) | `b388c76c9f1a5a1f21c3d32a946f4e7134422837c6ff237723b6f545bdd032fa` |
| Ledger target | `02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093` |
| Lean source | `2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8` |
| Manifest | `700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc` |
| K7 SRS | `e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d` |
| Generated module | `3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d` |
| Shared application | `9ecc8ccc4fd6be66614f1467a92c675fbc604d9db98faba1196aa760eb3cbccd` |
| Shared recovery | `302a4d24d6db435c04f1cd021ae3841964ab57ea8b7095770fb4e8c11b5b7cbd` |
| Installed tarball | `668dd8cb0afa868b85d8e30e583b589f08fbbf54433d5a052d15171b07b8774a` |
| Node addon | `4b0525e5159fda0231b1f39daeada19808d157ad5881ba298ea24e7395f36938` |
| Native library | `701f7e300ecff0271fa6d64d8c2567fe70c0901d2d23b09c965b01a54500edbc` |
| WASM | `baceaaf6f726caaa737dddc5975debcf3f5b1171162a156aa8d7db584c3889d8` |

The installed transaction build produced the following shared files.
Both workers loaded these files from the same directory.

| Module | SHA-256 |
| --- | --- |
| `web/app.js` | `8ba19109a960040b88cf86b1eb6833e7a2ebbeb8e3df05a03fd059f8663c216d` |
| `web/recover.js` | `08e733cc5904b39fb634fb68a6416da2c8462c1a7c66ee4783a0d534f22ba163` |
| `web/TypedWitness.ScalarWitness.claim.js` | `c30f3a1c544a104ae88ff247dd15b7ba31f8d6e68c43159e713db431a82ed429` |
| `web/chunk-FTH6OTEV.js` | `1d4f6ff8f6582188272a55eea8eaa79cfc767ae2c1702a42bda6e1c5e64603c3` |

## Local results on 17 December 2026

The two clean installs ran the same proof client and dispatched cache,
cache, lookup, cache, lookup in order. Both returned a verified 4,126-byte
public projection. Missing native components and damaged WASM produced
`unavailable_capability`. The generation check rejected stale callers
after a Lean input rename. A second generated schema, ConstructorPreflight,
read initialAmount and spent through an in-memory provider. The installed
ScalarWitness check uses the same SDK helper against authenticated Rust
cell reads. Both derive the field list from the generated state codec.

The localnet tests use internal worker adapters from the installed package.
The public host export covers proof execution. The transaction harness
supplies the development providers. The Node recovery test advances the
private revision in a separate journal copy, expects a conflict and checks
the copy for private changes. Recovery continues from the untouched journal.
The browser checks a stale IndexedDB revision and an altered receipt.

The version 2 replay reused the tested archive and checked the Lean inventory
before starting four fresh chains. Each height below belongs to a different
development chain. The comparison
uses a typed total of 14 and the full finalized state digest
`f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600`.

| Submission | Node finalized height | Chrome finalized height | Private commits per call |
| --- | ---: | ---: | ---: |
| Normal | 8 | 8 | 1 |
| Lost acknowledgement | 8 | 8 | 1 |

The [public projection](sdk-scalar-localnet-2026-12-17.json) retains the
two comparisons above. Run the [ScalarWitness proof replay](proof-profiles.md#scalarwitnessclaim-development-profile)
to rebuild the four proof roles and check both records against the SDK
inventory, source, binding, plan, target and manifest. The final step rejects
changed outcomes, crossed artifact hashes and reordered proof roles. This
offline comparison neither starts a chain nor authenticates the original
receipts. The evidence covers development runs only.

### Receipt identity across restarts

A [second set of four live runs](sdk-scalar-recovery-2026-12-17.json)
used the same tarball, application, recovery code and generated module.
The [Node process](../../sdk/node/tests/localnet-replay.mjs) and
[browser worker](../../sdk/web/tests/transaction-replay.mjs) compared
attempt ID, transaction ID, contract address, finalized height, block hash
and contract state digest within each run. After normal submission each
host compared the acknowledged receipt with recovery in a fresh process
or worker. After a lost acknowledgement the first recovery supplied the
initial receipt. Both paths checked the repeated recovery against the
first one. The test retained no individual transaction IDs in the public
projection.

| Submission | Node finalized height | Chrome finalized height | Private commits per call |
| --- | ---: | ---: | ---: |
| Normal | 9 | 9 | 1 |
| Lost acknowledgement | 8 | 8 | 1 |

Each ledger returned total 14 and the same state digest as the first set.
The offline checker pins each set separately. Fresh ledgers need positive
finalized heights and matching effects. Heights vary with block production.
