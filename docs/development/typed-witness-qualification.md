# Typed-witness qualification

This record covers the source revision [`b1afd9f`](https://github.com/awjreynolds/noctium/commit/b1afd9f4afa9525a5031820ab7eeaaddbee7e299), with Git tree `c8569dd55f441cbed7bade7394b304cb038e175c`. The qualification used a fresh archive of that commit: 477 exact Git blob and mode entries. Independent snapshots matched 152 runtime files and 32 formal-review files. The machine-readable receipts and evidence summary are in [`qualification-evidence.json`](../../tests/witness62-public/qualification-evidence.json).

## Source and formal checks

`bash scripts/check-lean.sh` passed on the exact revision in 118.964 seconds. This suite covers 62 library modules and 45 standalone Lean tests. Fresh source compilation also matched all 50 retained artifact byte identities across profiles 3.2.0 and 3.2.1. The module and CLI regression check passed separately.

The formal review covered the actual invocation wrapper and input-map preservation theorem. The wrapper requires successful recording and replay validation, actual source-boundary admission, and both syntactic preflights. It derives equal results, cursors and tapes, and preserves the replay's initial private store with an empty journal. The reviewed public theorems use `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx` was present. The failure theorem uses a one-shot model. Rejected source-only stage checks and malformed or contradictory callbacks fall outside its admitted runs. Native callback retries have separate runtime tests.

The scalar proof audit checked both current scalar roles against the previously reviewed model pin. It reported compatibility only. It adds no new model pin and no whole-compiler guarantee.

## Native qualification

Fresh native keys, authenticated nonzero-revision bundles, and runtime builds were checked for both supported profiles. Rust public-API proof and client tests ran separately from source-driven C++ lifecycle tests. The C++ Scalar workload completed proof, deployment, CALL and private compare-and-exchange (CAS) on the isolated development localnet. Five providers ran in each profile. An independent observer matched the complete 1,482-byte contract state at deployment and after CALL.

| Profile | Source target | Contract address | Deployment / CALL heights | Contract state after CALL |
| --- | --- | --- | --- | --- |
| 3.2.0 | [`midnight-ledger-9.json`](../../profiles/midnight-ledger-9.json) | `96978b3d73bb2ff0d372cd541a2aaebddd63258dc11129721587c3f32304a7a1` | 11285 / 11288 | `f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600` |
| 3.2.1 | [`midnight-ledger-9-zkir-3.2.1-target.json`](../../profiles/midnight-ledger-9-zkir-3.2.1-target.json) | `9b6f61451ca60d14f8eed8f38b4f1ef1c48c616122d743a79f4f6b121cfcab91` | 11302 / 11305 | `f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600` |

Both receipts report applied deployment and CALL events. The recorded before/after library hashes also match the independently checked resolved C++ library files. The separate public Rust integration test is [`witness_execution_public.rs`](../../runtime/tests/witness_execution_public.rs). For setup and profile-specific build steps, use the existing [native contract workflow](native-contract.md) and [3.2.1 integration guide](zkir-3.2.1-integrated.md), with the exact source commit and profile manifests above.

## Native Rust K7 localnet

On 16 December 2026, Rust revision `1adcc87d` deployed and called the scalar
witness contract on a disposable Ledger 9 development chain.
Deployment finalized at block 4 and the call at block 7. The Rust
provider received `cache`, `cache`, `lookup`, `cache`, `lookup` in order. The
client committed `cache/last = 14` after finality. [Rust receipt](rust-typed-witness-localnet-receipt.json)

The circuit SHA-256 matches the Swift K7 qualification. The complete
1,482-byte finalized state matches the browser and Swift receipts. The Rust
run reused the authenticated [Android and Rust K7 bundle](android-rust-k7-replay-1663.md#recorded-artifact-hashes).
[Browser receipt](web-localnet-receipt.json) · [Swift receipts](swift-localnet-receipts.json)

The host discarded the client after one broadcast, before delivering
the acknowledgement. A new client used the retained private context
and target to reload the signed transaction from a reopened journal.
Both transaction digests matched. The host observed finality before
committing revision `r2`. This exercises client replacement in one process.

Run `python3 -B scripts/proofs/check-k7-retained-sdk-evidence.py` to compare
six retained host records against the tracked state bytes. The checker
also compares the Rust bundle, Impact plan, parameters, compiler revision
and chain with the [K7 host reference](k7-host-recovery-receipt.json).
Both Chrome records must show one broadcast and one private commit.
The [Android record](android-localnet-receipt.json) must show rejection
of a crossed signing request and an attempt to detach an active client.
The historical C++ record lacks restart evidence and a circuit digest.
The checker keeps those results separate from the funded C++ replay below.
Offline consistency checks do not authenticate chain history.

The [Chrome worker run](k7-host-recovery-receipt.json) at blocks 49019
and 49022 used the Rust and C++ bundle. The worker restarted with a
pending transaction, recovered without another proof and recorded one
broadcast and one private commit. The [earlier browser receipt](web-localnet-receipt.json)
names a different bundle and omits its circuit digest. Matching state
alone does not identify the earlier circuit.

All six host records use the same K7 proof parameter digest. For these
records, inclusion and finalization share a height, so their block hashes
must agree. Deployment and call must use different transaction, intent,
block and extrinsic hashes. These are checks on the recorded examples.
Other deployments and calls could share a block.

Compile `tests/WitnessSource.lean` for ZKIR 3.2.1 and assemble the scalar
`TypedWitness.ScalarWitness.claim` bundle with its witness binding and
control files. Use a trusted parameter cache and a journal directory with
owner-only permissions. [Bundle workflow](portable-artifacts.md)

```sh
NOCTIUM_TYPED_WITNESS_BUNDLE=PATH_TO_BUNDLE \
NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256=TRUSTED_MANIFEST_DIGEST \
NOCTIUM_TYPED_WITNESS_PARAMETER_CACHE=PATH_TO_TRUSTED_PARAMETER_CACHE \
NOCTIUM_TYPED_WITNESS_NODE=http://127.0.0.1:19944 \
NOCTIUM_TYPED_WITNESS_JOURNAL=PATH_TO_OWNER_ONLY_JOURNAL \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321,localnet --test typed_witness_localnet \
  rust_typed_witness_k7_finalizes_and_commits -- --ignored --exact --nocapture
```

## C++ scalar recovery

The [C++ host](../../runtime/tests/witness_cpp_smoke.cpp) at `311ed3ff`
used the same authenticated K7 bundle as Rust on a separate disposable
development chain. The [public record](cpp-scalar-k7-recovery.json)
shows deployment at block 5 and the call at block 8. Both full-state
digests match the tracked 3.2.1 bytes.

Rust drops the client before delivering an acknowledgement. C++ replaces
the acknowledgement with a service failure and checks for `Uncertain`.
The C++ test detaches the client, reopens the local adapter, reloads the
journal and compares the signed transaction byte for byte. The recovered ID
matches the finalized receipt. The private entry stays absent until commit.
Both tests retain the recovery context in process memory.

Run from the repository root with Docker, Clang, Rust 1.100.0, the cached
[development images](../../scripts/proofs/replay-bounded-scalars-finality.py),
the [funding cache](../../scripts/proofs/replay-eligibility-escrow-funded.py),
K7 and K8 parameters, and port 39944 free.

```sh
source scripts/noctium-dev-env.sh
python3 -B scripts/proofs/replay-cpp-scalar-recovery.py
```

The [runner](../../scripts/proofs/replay-cpp-scalar-recovery.py) reads
`build/experiments/1657-k7/web/bundle` in the main checkout by default.
Set `NOCTIUM_TYPED_WITNESS_BUNDLE` to another location for the same pinned
bundle. The build reuses the shared Rust target and requests only a dynamic
library. The runner removes the C++ executable, journal, temporary files
and chain on exit.

## Guarded calls on one deployment

The [funded GuardedWitness replay](guarded-witnesses.md#funded-guarded-calls)
uses a separate K7 circuit. The Rust host selects a different provider
sequence for each branch. The two calls replace the same ledger cell
and stage a scalar private write. Unit and empty aggregate results occur
inside those calls. This example does not qualify the Pair fixture.

## Rust and C++ offline K7 statement

### Replay the 1657-k7 fixture

Run the [offline comparison](../../scripts/proofs/replay-cpp-rust-k7.sh) on
macOS ARM64 with Xcode, APFS, Rust 1.100.0 and cached Cargo dependencies.
Supply a `zkir-321` runtime dylib and its independently trusted SHA-256.
The optional final argument selects a directory containing `bundle/` and
`srs`. The default is `build/experiments/1657-k7/web` in the main checkout.

```sh
bash scripts/proofs/replay-cpp-rust-k7.sh "$runtime_dylib" "$trusted_dylib_sha256"
```

This fixture uses manifest `700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc`.
The runner checks the manifest, 3.2.1 profile, public K7 parameters and
staged library before running the hosts. Xcode links through a text stub
so the library bytes stay unchanged. Cargo uses a private build directory.

The C++ host rejects a reply from a different attempt and replays the first
accepted cache reply on the second request. Both rejections must preserve
the pending public and private request bytes. The verifier checks two
22-field statements against the same key, compares the 20 transcript fields
with an independent expected sequence, and rejects each crossed commitment
field separately and both together. This check ends before funding or submission.

On 2026-12-18 the comparison passed on macOS 26.7.3 ARM64 with Apple
Clang 21.0.0, Rust 1.100.0 and the `localnet,zkir-321` dylib
`ef1cfa71713313f3fa25fc4d4df5852ce0c10d6eafe89a7450254f4a35e2d2c3`.
Both hosts rejected the stale reply, completed `cache, cache, lookup, cache, lookup`
and returned `"14"`. The verifier rejected all three header substitutions.

### Historical comparison

The 2026-11-30 comparison ran `TypedWitness.ScalarWitness.claim` through both public hosts on macOS 26.7.3 ARM64. Rust 1.100.0 (`0ef1bc386`) built the runtime. Apple Clang 21.0.0 (`clang-2100.4.1.1`) built the C++17 smoke against the packaged C headers. The smoke loaded the staged dylib with SHA-256 `f90837de9fa03c5d632196fd88cefcbd56f7289b0f604d02eef9d2ec269277e3`.

Both hosts returned the decimal string `"14"` after `cache, cache, lookup, cache, lookup`. The C ABI rejected a reply from a different attempt and preserved the pending request. The test decoded both public intents, matched the entrypoint and transcripts, and verified both complete 22-field statements with one verifier and one SRS. The 20 transcript fields matched across runs. The separately randomized binding input and communication commitment occupy the first two fields. The verifier rejected the C++ proof against the Rust statement.

| Input | SHA-256 |
| --- | --- |
| Authenticated bundle manifest | `9884b9e33407a5a7e5e3317ce6ad8fefb2813801bf5f956f2e58539ed4e22c33` |
| ZKIR 3.2.1 scalar circuit | `2633a900cefbc639c58b1fea4b8b003c145f637854543239ac832c243a45a0f7` |
| Witness control plan | `d3af07dc7d3c8afcba3b1685079a48760b815ecd8f34f7a1a50219d12249dfd6` |
| Verifier key | `68158626b25f84549786a1b5f75d993b1a9ae02853e8a1dd4bc3fd08befc8482` |
| Public K7 SRS | `e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d` |

Assemble the scalar bundle as above. Stage the `zkir-321` runtime library and its public headers under `sdk/lib` and `sdk/include` in the experiment directory. On macOS, set the staged dylib's install name to `@rpath/libnoctium_runtime.dylib` and link the smoke with `-Wl,-rpath,@loader_path/sdk/lib`.

```sh
c++ -std=c++17 -Wall -Wextra -Werror -I "$experiment/sdk/include" \
  runtime/tests/witness_public_cpp_smoke.cpp -L "$experiment/sdk/lib" \
  -lnoctium_runtime -Wl,-rpath,@loader_path/sdk/lib -o "$experiment/witness_public_cpp_smoke"

NOCTIUM_WITNESS_PUBLIC_CPP="$experiment/witness_public_cpp_smoke" \
NOCTIUM_WITNESS_PUBLIC_BUNDLE=PATH_TO_BUNDLE \
NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256=TRUSTED_MANIFEST_DIGEST \
NOCTIUM_WITNESS_PUBLIC_PARAMETERS=PATH_TO_K7_SRS \
NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256=TRUSTED_K7_SRS_DIGEST \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test witness_execution_public \
  packaged_cpp_and_rust_verify_the_same_scalar_witness_statement -- --ignored --exact --nocapture
```

## Rust and packaged Swift offline K7 statement

Run the [macOS replay](swift-rust-k7-replay.md) for automated package builds,
input checks and proof comparison. The steps below describe the manual path.

The Rust and macOS ARM64 Swift comparison uses the same authenticated scalar
bundle, K7 SRS and [public input corpus](../../tests/fixtures/k7-rust-swift-corpus.json).
Assemble the bundle above, build `sdk/swift/package.sh` for
`aarch64-apple-darwin`, and stage `target.json` with its absolute
`bundleDirectory`, manifest and SRS digests, `k: 7`, profile, and TTL
`2000000000`. Put the matching SRS at `srs` beside the descriptor. Run the
Swift `testAuthenticatedWitnessProvesLocally` with
`NOCTIUM_SWIFT_PROOF_FIXTURE` and `NOCTIUM_SWIFT_CROSS_HOST_CORPUS` set. Save
its `NOCTIUM_SWIFT_STATEMENT` JSON line as a local report. Pass the same
bundle, SRS, corpus and report to the ignored Rust test
`packaged_swift_and_rust_verify_one_scalar_witness_statement` through its
`NOCTIUM_WITNESS_PUBLIC_*` and `NOCTIUM_SWIFT_RUST_*` variables.

Both hosts observed `cache, cache, lookup, cache, lookup` and returned the
canonical string `"14"`. Their independently randomized proofs verified with
the same native verifier. All 20 logical transcript fields matched in the
22-field statement; the two commitments differed. The Swift test rejected
altered control and bundle pins, incomplete witness preparation, malformed
and crossed replies, and stale replay. The Rust test rejected a crossed reply,
a mismatched bundle and proof verification against the other statement.
[Exact hashes and results](rust-swift-k7-statement-receipt.json)

## Rust block-time witness on localnet

After the typed provider completes, `Node::prepare_contract_witness_proof` fetches the verified finalized snapshot. It checks the chain identity and exact contract state against the invocation's checkpoint before using the snapshot's clock. A rejected preparation preserves the completed invocation for retry.

The focused guard test rejects missing block context, a mismatched policy, an independently valid snapshot from a different chain, and mismatched contract state. The same completed invocation then prepares successfully with the matching snapshot.

`TypedWitnessBlockTime.checkTime` deployed at block 58815 on Ledger 9.1.0.1 and finalized its call at block 58818. Its provider and Rust proof used the ZKIR 3.2.1 K7 circuit. The call wrote `total = 14`. The finalized state SHA-256 was `f6f7cf934b3c52fb4833bef3ef023f659e993031a97238c238a5319991e67c43`.

Compile `tests/TypedWitnessBlockTime.lean` with `--emit ledger --emit witness` for the 3.2.1 profile. Assemble the `checkTime` bundle and use the same parameter cache, localnet and owner-only journal setup as above. The pinned manifest digest comes from your assembled bundle. [Bundle workflow](portable-artifacts.md)

```sh
NOCTIUM_BLOCK_TIME_WITNESS_BUNDLE=PATH_TO_BUNDLE \
NOCTIUM_BLOCK_TIME_WITNESS_MANIFEST_SHA256=TRUSTED_MANIFEST_DIGEST \
NOCTIUM_BLOCK_TIME_PARAMETER_CACHE=PATH_TO_TRUSTED_PARAMETER_CACHE \
NOCTIUM_BLOCK_TIME_WITNESS_NODE=http://127.0.0.1:19944 \
NOCTIUM_BLOCK_TIME_WITNESS_JOURNAL=PATH_TO_OWNER_ONLY_JOURNAL \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321,localnet --test typed_witness_localnet \
  rust_typed_witness_block_time_uses_finalized_node_context -- --ignored --exact --nocapture
```

## Limits and reproduction

To reproduce the source suite, check out the exact commit, use its pinned Lean toolchain, and run:

```sh
git clone https://github.com/awjreynolds/noctium.git noctium-witness62
cd noctium-witness62
git checkout b1afd9f4afa9525a5031820ab7eeaaddbee7e299
bash scripts/check-lean.sh
```

The native qualification used Lean 4.35.0, Rust 1.100.0, pinned profile-specific ZKIR sources and tools, fresh keys, and the isolated development localnet. Follow the linked native workflow to recreate those prerequisites. Ledger receipts depend on a running isolated chain and a funded development identity.

Source stage statements currently support scalar private writes. The Scalar fixture has localnet proof and deployment evidence. Pair has fresh keys, authenticated bundles and checker coverage, without a ledger deployment claim. Unit and empty nominal results have source and runtime checks. These results do not establish general Helpers-to-circuit preservation, a verified Rust or FFI implementation, full ZKIR support, frontend preservation, complete privacy, or completion of project goals G1–G6. Private writes rely on truthful host persistence and are not circuit-proved state transitions. Committed-state reads also rely on the host storage service. The localnet receipts do not qualify public networks.

## Packed TypeScript and Rust offline K7 statements

On macOS, build the compiler and install the locked TypeScript tools as
in the [SDK replay](typescript-sdk-replay.md). Supply the packed archive,
the debug runtime built with `localnet,zkir-321`, their independently recorded
SHA-256 digests and the public K7 directory. Use a Chrome executable path.

```sh
python3 -B scripts/proofs/replay-typescript-rust-k7.py \
  "$ARCHIVE" "$ARCHIVE_SHA256" "$NOCTIUM_RUNTIME" "$RUNTIME_SHA256" \
  "$NOCTIUM_REPLAY_FIXTURE/web" --chrome "$CHROME"
```

The [runner](../../scripts/proofs/replay-typescript-rust-k7.py) compiles
one pinned generated binding and application for Node and Chrome. Each
host rejects a stale reply, cancels a pending callback and returns a
fresh public proof through a private temporary directory. The browser
uses a single-use loopback upload outside the served directory. Ordinary
proof tests skip capture.

Rust decodes and reserializes each intent, verifies all three proofs and
compares the entrypoint and both transcripts. Each host matches 20 of
22 public fields with Rust. The two randomized header fields differ
between all three runs. Replacing either field or both with the Rust
values must invalidate the proof. The report includes only digests,
counts and outcomes. This offline comparison covers no ledger submission
or recovery.

The run on 18 December 2026 used archive
`7671052d5a9376a0255b7137b74858b7cc951aba148514427adae4777f5cd951`
and runtime
`ef1cfa71713313f3fa25fc4d4df5852ce0c10d6eafe89a7450254f4a35e2d2c3`.
Both hosts passed five callbacks and all three header controls each.

The CALL proof alone does not authenticate every intent field. The
independent decoder also requires the fixed TTL of 2000000000 seconds
and the absence of guaranteed offers, fallible offers and dust actions.
Each host rejected four separately re-encoded changes to these fields.
The Chrome result endpoint rejected two duplicate JSON keys, including
one with an escaped spelling. These restrictions describe this unfunded
fixture. Funded transactions have a separate ledger audit.

The [second offline comparison](sdk-k7-rust-comparison-2026-12-18.json)
ran at revision `e3ff5b89` with the [four-ledger SDK build](sdk-scalar-unique-config-2026-12-18.json).
The [profile checker](../../sdk/typescript/test/check-scalar-profile.py)
matches eight digests across both records. They identify the archive, shared
application, generated binding, fixture, native runtime, Node addon, WASM
binary and proof parameters. The offline run used archive
`f5f9e5c3cdc42764b55906515986fc1ba8960d102d0b8bc0a339ed765decc14a`.

Rust verified three distinct intents. Node and Chrome each matched the
20 Rust transcript fields and rejected both individual header changes,
the combined change and four envelope changes. The three offline intent
digests identify fresh randomized proofs. The four-ledger run supplies
separate evidence for submission, recovery and finality.
