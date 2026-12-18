# Native K7 transaction recovery

The [four-host run on 18 December 2026](native-k7-all-2026-12-18.json)
used a separate disposable Ledger 9 node for each host. All four deployed
the same K7 bundle and called `TypedWitness.ScalarWitness.claim`. Each
host restored the original transaction and checked the expected private
value after finality.

| Host | Starting finalized height | Deployment height | Call height | Recovery point |
| --- | ---: | ---: | ---: | --- |
| Rust | 1 | 5 | 8 | Lost submission acknowledgement |
| C++ | 1 | 5 | 8 | Lost submission acknowledgement |
| Swift on macOS arm64 | 1 | 5 | 8 | Acknowledged submission, seedless reload |
| Kotlin on the AOSP Android 35 ARM64 emulator | 1 | 8 | 11 | Acknowledged submission, seedless reload |

Every native receipt recorded the same height for inclusion and its
finalized head. Swift and Kotlin checked durable submission before
reopening the journal without a wallet seed. Only Rust and C++ discarded
the submission acknowledgement. This run excludes iOS and physical
Android devices.

The [earlier two-host run](native-k7-audit-2026-12-18.json) covered Rust
and C++ separately. Both started at height 1, deployed at 5, called at 8
and recovered after losing the submission acknowledgement. Both reports
record five callbacks each for Rust and C++.

## Reproduce the run

Use the public K7 bundle under `build/experiments/1657-k7/web` in the main
checkout, Rust 1.100.0 with cached dependencies, a C++17 compiler and the
development Docker images. Set the parameter directory to the existing
K7, K8, K9, K10, K13, K15 and dust cache. Reserve loopback port 39944.
The four-host run also needs Xcode on Apple silicon and the
[Android tools](../../scripts/proofs/native_k7_android.py) under
`$NOCTIUM_CHECKOUT/build/toolchains`. Leave `emulator-5554` free for
the disposable `noctium-api35-arm64` virtual device.

```sh
source scripts/noctium-dev-env.sh
export NOCTIUM_REPLAY_PARAMETERS=/private/tmp/noctium-proof-params
python3 -B scripts/proofs/replay-native-k7-audit.py --swift --android --preflight
python3 -B scripts/proofs/replay-native-k7-audit.py --swift --android
```

Omit both platform flags for Rust and C++ alone. Preflight builds the
clients and receipt auditor without starting a ledger. The
[full run](../../scripts/proofs/replay-native-k7-audit.py) starts each node
in turn and records the finalized tip before starting its client. Before
teardown, a [separate auditor](../../runtime/examples/sdk_scalar_receipt_audit.rs)
reads the included transactions, checks the receipts and public states,
and verifies the K7 call proof against the deployed key. The runner checks
the identity of each client binary again after execution. Public output excludes journal
contents, witness values and raw worker diagnostics.

Rust reported one broadcast and one private commit after finality. The
C++ test checked the recovered bytes and expected private value. The
retained report records the common outcomes. The executable digests
identify this build. Subsequent runs generate new transaction identifiers
and contract addresses.

## Offline comparison

Pass a [six-operation replay directory](proof-profiles.md) to the
[offline checker](../../sdk/typescript/test/check-k7-hosts.py).

```sh
python3 -B sdk/typescript/test/check-k7-hosts.py "$REPORT"
```

The top-level result pairs the earlier Rust and C++ receipts with the
[earlier SDK audit](sdk-scalar-audit-2026-12-18.json). Its six deployments
account for twelve receipts. The `allNative` result pairs the four-host
run with the [delayed-write SDK audit](sdk-scalar-delayed-2026-12-18.json).
Node and Chrome each ran normal and dropped-acknowledgement scenarios.
This second comparison covers eight distinct deployments, sixteen
transaction IDs and sixteen extrinsic hashes.

Each comparison requires the same manifest, circuit, witness control
plan, Impact plan, K7 parameters, receipt auditor and public state
digests for totals 0 and 14. To check the second pair directly without
a proof replay directory, supply both reviewed file digests.

```sh
python3 -B scripts/proofs/check-native-k7-audit.py docs/development/native-k7-all-2026-12-18.json \
  --sha256 b7c54f4a826c391dddfc2c1d164a63205953bc6d4bd8c833977095d01ff74316 \
  --sdk docs/development/sdk-scalar-delayed-2026-12-18.json \
  --sdk-sha256 6ee886bd030b44d23b91311ab01d82009b68a70696cddde1b821730db298ed9d
```

Offline review checks the pinned reports and their consistency. The
original live audit relied on each development node for finality and on
each client for private state assertions. The retained reports alone
do not establish inclusion, private state or release approval.
