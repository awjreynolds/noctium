# Swift and Rust proof replay on macOS ARM64

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

Run from the repository root on an Apple silicon Mac with Xcode selected.

```sh
bash scripts/proofs/replay-swift-rust-k7.sh
```

The [runner](../../scripts/proofs/replay-swift-rust-k7.sh) reads
`build/experiments/scalar-witness/fixture` in the main checkout. To use another
copy, pass its directory as the only argument.

```sh
bash scripts/proofs/replay-swift-rust-k7.sh /path/to/scalar-witness/fixture
```

To write the [record of the run](rust-swift-k7-statement-receipt.json), put
`--record FILE` before the directory. The checkout must have no other local changes
and a current build of `noctium`. The record names the commit, the compiler digest
and the target.

```sh
bash scripts/proofs/replay-swift-rust-k7.sh \
  --record docs/development/rust-swift-k7-statement-receipt.json
```

[prepare-qualification.py](../../sdk/typescript/test/prepare-qualification.py) writes
this directory. The runner refuses a bundle manifest or K9 parameters that differ from
the SHA-256 digests pinned in that file. Swift and Rust use the same
[inputs](../../tests/fixtures/k7-rust-swift-corpus.json) and the same fixed TTL.
The names of the runner and the inputs keep the K7 of ZKIR 3.2.1.

Install Rust 1.100.0 for `aarch64-apple-darwin`, Python 3 and Xcode with
Swift 6. The Cargo cache needs the locked dependencies, also for the feature `localnet`.
Cargo runs offline. The runner builds static packages
and the Rust verifier in a fresh directory under `build/experiments`.
The exit handler removes the packages, caches, logs and Swift proof report.
Allow about 4 GiB of temporary space.

## What the replay checks

[Swift](../../sdk/swift/Tests/NoctiumTests/WitnessSessionTests.swift) and
[Rust](../../runtime/tests/witness_execution_public.rs) run
`TypedWitness.ScalarWitness.claim` with `seed=7`, `expected=14` and
`total=0`. The target profile is
`midnight-ledger-10-zkir-4.0.0-rc.2`.

The first two requests both read the cache. Each host replays the first
reply against the second request and requires a refusal before retrying.
Swift checks native status 4 and byte-for-byte preservation of the public
and private pending requests. Its report includes only the Boolean result
of this check alongside the callback names, result and public intent.
The Rust selector requires the Boolean to equal true.

Rust independently verifies both native V4 CALL proofs and checks each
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

## Output

The runner prints the digests of both static archives and the public Rust summary.
Intent digests differ between runs. No record of a run on Ledger 10 and ZKIR 4 is in the
repository yet.
