# Swift and Rust K7 replay on macOS ARM64

Run from the repository root on an Apple silicon Mac with Xcode selected.

```sh
bash scripts/proofs/replay-swift-rust-k7.sh
```

The [runner](../../scripts/proofs/replay-swift-rust-k7.sh) reads
`build/experiments/1657-k7/web` in the main checkout. To supply an existing
copy, pass its directory as the only argument.

```sh
bash scripts/proofs/replay-swift-rust-k7.sh /path/to/1657-k7/web
```

The directory must contain `bundle/`, `srs` and `target.json`. The replay
checks the manifest, public parameters and [input corpus](../../tests/fixtures/k7-rust-swift-corpus.json)
against fixed SHA-256 digests. The script checks the target profile, ABI version, K
and both target digests before building. The staged descriptor uses the
absolute bundle path and the same fixed TTL of `2000000000` as Rust.

Install Rust 1.100.0 for `aarch64-apple-darwin`, Python 3 and Xcode with
Swift 6. The Cargo cache needs the locked dependencies for `zkir-321` and
`zkir-321,localnet`. Cargo runs offline. The runner builds static packages
and the Rust verifier in a fresh directory under `build/experiments`.
The exit handler removes the packages, caches, logs and Swift proof report.
Allow about 4 GiB of temporary space.

## What the replay checks

[Swift](../../sdk/swift/Tests/NoctiumTests/WitnessSessionTests.swift) and
[Rust](../../runtime/tests/witness_execution_public.rs) run
`TypedWitness.ScalarWitness.claim` with `seed=7`, `expected=14` and
`total=0`. The public profile is `midnight-ledger-9-zkir-3.2.1`.

The first two requests both read the cache. Each host replays the first
reply against the second request and requires a refusal before retrying.
Swift checks native status 4 and byte-for-byte preservation of the public
and private pending requests. Its report includes only the Boolean result
of this check alongside the callback names, result and public intent.
The Rust selector requires the Boolean to equal true.

Rust independently verifies both native V3 CALL proofs and checks each
22-field public statement against the expected 20 transcript fields.
The first two fields depend on proof randomness. Rust substitutes its
binding input, communication commitment and then both into the Swift
statement. Each substitution must fail verification.

The [handoff tests](../../sdk/swift/Tests/NoctiumTests/WitnessHandoffTests.swift)
cover cancellation before proving and refusal of an incorrect parameter
pin without losing the completed witness. A second macOS package enables
`--localnet` solely for the transaction API. The test fails the first
snapshot request directly, retries, rejects the stale request ID and
cancels before funding. No wallet, node, signing or submission participates.
These checks cover one scalar operation and one corpus. They leave iOS,
ledger execution, restart recovery and private-state commit outside scope.

## Local observation on 2026-12-18

The replay host ran macOS 26.7.3 ARM64, Xcode 27.2 (27B52), Swift 6.4.2,
Rust and Cargo 1.100.0, and Python 3.15.1. Three Swift tests and one Rust
test passed without skips. Both hosts returned the string `"14"` after
`cache, cache, lookup, cache, lookup`. All 20 transcript fields matched.
The two individual substitutions and the combined substitution failed as
expected. The runner prints both archive digests and the public Rust
summary. Fresh intent digests vary on each run.

| Replay input | SHA-256 |
| --- | --- |
| Bundle manifest | `700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc` |
| K7 public parameters | `e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d` |
| Input corpus | `8785e2106e7a952af9accd5094ac3617f7b433edb15850676504f4f20d220da0` |
| Scalar circuit | `2633a900cefbc639c58b1fea4b8b003c145f637854543239ac832c243a45a0f7` |
| Verifier key | `68158626b25f84549786a1b5f75d993b1a9ae02853e8a1dd4bc3fd08befc8482` |

The following SHA-256 values identify the local build and test sources.
They describe this run. Only the manifest, parameter and corpus hashes
serve as fixed replay inputs.

| File | Observed SHA-256 |
| --- | --- |
| Swift proof archive | `f4d1ff58a32157252e3a1a64679b22f2e6028523f7da7307437d490a3108e737` |
| Swift transaction archive | `18325899f5c5cf9bfbf473b705ca2567ae8676fb109ffe83da86c9f8f7778d13` |
| `WitnessSessionTests.swift` | `b31077b76d19d6ddd41f9d9655e07ffc7bc4e0a113300985754bc3653436550b` |
| `WitnessHandoffTests.swift` | `c12a61e565494c132f765af05f9d2a879a69cc821c892ea78423cefad3057dd4` |
| `witness_execution_public.rs` | `aec916f644c335b9b36919c47ef51e6d8de618c2bf33824985a96ba8504e5170` |
| `runtime/Cargo.lock` | `4bc3c5b2ecef7ff69d5d600a310601ef19ca257bc077d1b5aa1bde9b75a2cd90` |

In separate negative runs, the Rust selector refused seven altered Swift
reports. Three variants omitted `staleReplyRejected`, set the value to
false or used the string `"true"`. The others changed the result, callback
sequence, public intent digest or appended a byte to the intent and
recomputed the digest.
