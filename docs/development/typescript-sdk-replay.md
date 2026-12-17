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
[Lean contract](../../tests/WitnessSource.lean) module. Both workers compile
the same [client](../../sdk/typescript/test/proof/app.ts) and
[recovery code](../../sdk/typescript/test/proof/recover.ts) against one
installation. Only host setup and providers differ. The WASM driver retains
a proved call to start its deployment. The stateful Node driver uses the
finalized deployment state as the input to the call proof.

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

Each result carries a versioned `operationProfile` with scope
`development-replay`. The runner compares both hosts' manifest pins and the
browser plan pin with the record. PairWitness.claim, PairCallArguments.claim
and PairCaller.forward appear in the registry but have no transaction evidence
from this replay. The record grants no release approval or proof of privacy.

To check identity and the eleven rejection cases without starting a ledger,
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
  node sdk/typescript/test/check-operation.mjs "$work" "$NOCTIUM_REPLAY_FIXTURE/bundle"
  python3 -B sdk/typescript/test/check-replay-evidence.py "$work/operation.json"
  cat "$work/operation.json"
)
```

## Recovery and read access

A recovery source supplies the expected contract address, transaction ID,
attempt ID and plan digest. Starting a new recovery immediately disables
reads. Only the latest uncancelled completion matching all identifiers
restores access. The first valid result fixes the block hash, height and
state digest for the lifetime of this transport.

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

The tested archive used the SDK at `e1f6d1dd`, before the README clarification.
The local build used macOS arm64, Node 24.14.1, npm 11.11.0, TypeScript
5.9.3, esbuild 0.28.2, Chrome 159.0.8154.107, Lean 4.35.0, Rust 1.100.0
and wasm-bindgen 0.2.130. The target was midnight-ledger-9-zkir-3.2.1,
binding and runtime ABI 1, witness protocol 2. Binary hashes identify one
build. Rebuilds on other machines need fresh evidence.

| Input | SHA-256 |
| --- | --- |
| Ledger target | `02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093` |
| Lean source | `2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8` |
| Manifest | `700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc` |
| K7 SRS | `e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d` |
| Generated module | `3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d` |
| Shared application | `f839fdea3b445ecc7235cf7fc84b359652e1716eccd6c0fc6602c07bbd2509b9` |
| Shared recovery | `21956084497ede1902c5c54e0975b1ad0e113b46f7e16e2b86790d7a6d4bf93a` |
| Installed tarball | `ba27350dfe5492108276a16e307354e42384ef29bc4bb2b26d1be75e960d5d7e` |
| Node addon | `8c2cc976eda01cea7ba3625e435fe1804b5c745b9bb17620902642c31d545639` |
| Native library | `701f7e300ecff0271fa6d64d8c2567fe70c0901d2d23b09c965b01a54500edbc` |
| WASM | `baceaaf6f726caaa737dddc5975debcf3f5b1171162a156aa8d7db584c3889d8` |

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

Each height below belongs to a different development chain. The comparison
uses a typed total of 14 and the full finalized state digest
`f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600`.

| Submission | Node finalized height | Chrome finalized height | Private commits per call |
| --- | ---: | ---: | ---: |
| Normal | 8 | 8 | 1 |
| Lost acknowledgement | 8 | 8 | 1 |
