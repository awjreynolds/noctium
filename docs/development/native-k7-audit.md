# Native transaction recovery

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

Four native hosts deploy the same bundle and call `TypedWitness.ScalarWitness.claim`,
each on its own disposable node. Each host restores the original transaction and checks
the expected private value after finality.

| Host | Recovery point |
| --- | --- |
| Rust | Lost submission acknowledgement |
| C++ | Lost submission acknowledgement |
| Swift on macOS arm64 | Acknowledged submission, seedless reload |
| Kotlin on the AOSP Android 35 ARM64 emulator | Acknowledged submission, seedless reload |

The runs of December 2026 were made on Ledger 9 and their records are deleted. Both runs
on this page need new evidence on Ledger 10. They exclude iOS and physical Android devices.

## Run the replay on Ledger 10

The commands use Ledger 10, ZKIR 4 and K9.

[prepare-qualification.py](../../sdk/typescript/test/prepare-qualification.py)
writes the bundle. The runner reads it from
`build/experiments/scalar-witness/fixture/bundle` in the main checkout. Set
`NOCTIUM_TYPED_WITNESS_BUNDLE` to use another copy. You also need Rust 1.100.0
with cached dependencies, a C++17 compiler and the development Docker images.
The parameter directory needs `bls_midnight_2p9`, `2p10`, `2p12`, `2p15` and the
`dust/11` files. The runner names a file that is missing or different. Reserve
loopback port 39944.
The four-host run also needs Xcode on Apple silicon and the
[Android tools](../../scripts/proofs/native_k7_android.py) under
`$NOCTIUM_CHECKOUT/build/toolchains`. Leave `emulator-5554` free for
the disposable `noctium-api35-arm64` virtual device.

```sh
source scripts/noctium-dev-env.sh
export NOCTIUM_REPLAY_PARAMETERS="$NOCTIUM_CHECKOUT/build/verified-params"
python3 -B scripts/proofs/replay-native-k7-audit.py --swift --android --preflight
python3 -B scripts/proofs/replay-native-k7-audit.py --swift --android
```

Omit one or both platform flags for a trial on fewer hosts. Only a run with all four
hosts can become a record. Lost submission tests on the mobile packages require both
platforms.

Every host and the receipt auditor compare the finalized state with
[one record](../../tests/fixtures/scalar-witness/states.json). It holds the size of the
state and its digests after the deployment, the first call and the second call. After a
change of the bundle, write the record again from the prepared `fixture` directory:

```sh
python3 -B scripts/proofs/write-scalar-states.py build/experiments/scalar-witness/fixture
```

The command builds the states from the plan and the verifier key of the bundle, without a
ledger. It also corrects the copies of these values in the Swift, Kotlin and Node tests.
Use `--check` to compare without writing.

Preflight builds the
clients and receipt auditor without starting a ledger. The full run needs the
[signed source part](sdk-operation-coverage.md#the-two-parts-of-the-scalarwitness-review)
of the review and writes its digest into the record. The
[full run](../../scripts/proofs/replay-native-k7-audit.py) starts each node
in turn and records the finalized tip before starting its client. Before
teardown, a [separate auditor](../../runtime/examples/sdk_scalar_receipt_audit.rs)
reads the included transactions, checks the receipts and public states,
and verifies the call proof against the deployed key. The runner checks
the identity of each client binary again after execution. Public output excludes journal
contents, witness values and raw worker diagnostics.

Rust reports one broadcast and one private commit after finality. The
C++ test checks the recovered bytes and expected private value. The
report records the common outcomes. The executable digests
identify the build. Subsequent runs generate new transaction identifiers
and contract addresses.

## Check and sign a run

Save the output of the run as `native-scalar-hosts.json` in
`docs/development`, and the output of the [run with a lost reply](#losing-the-call-submission-reply-on-all-four-hosts)
as `native-scalar-lost-reply.json`. Check each file before it is signed:

```sh
python3 -B scripts/proofs/check-native-k7-audit.py native --candidate
python3 -B scripts/proofs/check-native-k7-audit.py native-loss --candidate
```

With `--candidate` the command checks everything and then ends with an error, because a run
without a signature is no evidence. After the reviewer has signed the run part of the
[ScalarWitness review](sdk-operation-coverage.md#the-two-parts-of-the-scalarwitness-review),
run both commands without the option.

The checker requires the build that this checkout describes, all four hosts, the recovery
mode of each host, the public state digests for totals 0 and 14, and distinct deployments,
transactions and extrinsics. To compare both native runs with the SDK run, pass a
[six-operation replay directory](proof-profiles.md) to the
[kept-run checker](../../sdk/typescript/test/check-scalar-runs.py).

```sh
python3 -B sdk/typescript/test/check-scalar-runs.py "$REPORT"
```

These checks work on public records. The live audit relies on each development node for
finality and on each client for private state assertions. The records alone do not
establish inclusion, private state or release approval.

## Losing the call submission reply on all four hosts

A separate run on four fresh ledgers also loses the reply of the two mobile packages.
The Swift package runs on macOS arm64. Android uses the API 35 ARM64 emulator.

```sh
python3 -B scripts/proofs/replay-native-k7-audit.py --swift --android --drop-package-submit
```

Both package tests dispatch one call submission and discard its
opaque service reply. The Swift test uses an isolated compile flag. A
test-only Android library intercepts the synchronous JNI resolution on
the same thread. The ordinary packages omit both hooks. Each test requires
a durable Uncertain record, reconstructs the client without the seed
and rejects another submit during recovery. The matching transaction
in the finalized block establishes inclusion. The reply contents are
unknown. Neither test simulates a process crash.
