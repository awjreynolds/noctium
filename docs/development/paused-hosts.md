# Paused hosts

> Current qualification needs evidence from R5. See the [pending records](../compatibility/pending-evidence.json) before using the historical results.

Swift, Kotlin/Android and standalone C/C++ clients are paused until after 1.0. Keep each receipt with its original target and revision. Earlier runs give no current credit. Rust, Node, browser, TypeScript and the C ABI loaded by Node stay in the normal checks.

## Resume after 1.0

1. Pick the published target and a clean checkout. Follow the [native toolchain guide](native-toolchain.md). Use a disposable local ledger. Record the compiler revision, runtime, profile and parameter digests.
2. Run `python3 -B scripts/replay-native-220.py committed --update`, then `python3 -B scripts/regenerate-snapshot-fixtures.py`. Check the runtime snapshots against Compact. Prepare the scalar fixture and run `python3 -B scripts/proofs/write-scalar-states.py PREPARED_FIXTURE` for the shared states and Node pin. Run `python3 -B scripts/refresh-paused-hosts.py` to copy those snapshots, emit the Swift control plan, regenerate Android states and update the package and scalar pins. Repeat and require an empty diff on the second run.
3. Run `node --test sdk/node/tests/binding.test.mjs` and `python3 -B scripts/run-native-checks.py --group paused-hosts`. Run the Python tests and platform commands listed under `groups.paused-hosts` in [runtime-suites.json](../compatibility/runtime-suites.json). For each name in `sdkReplayTests`, run `python3 -B -m unittest tests.test_sdk_host_conformance.ReplayTests.NAME`. Use Linux with JDK 21 for Kotlin and an Apple silicon Mac with Xcode for Swift. Follow the [Android](android-witness-sdk.md), [Swift](swift-witness-sdk.md) and [C ABI](native-client-abi.md) setup guides. Build fresh packages before the proof comparisons.
4. Use the [host replay](host-conformance.md) for each platform. Run the remaining receipt commands in the group's `refresh` list with fresh keys, proofs and ledger observations. Preserve the old records under their original target. Recheck every binary, bundle and receipt digest before signing. Keep physical devices separate from simulators and emulators.
5. Review the new evidence before restoring a host to the workflows, active release scope and capability rows. Remove only its entries from the paused group. Run `python3 -B scripts/check-runtime-suites.py`, the [native row replay and review](../compatibility/native-220.md#replay-the-rows), then `python3 -B scripts/check-native-220.py` and `python3 -B scripts/check-compact-capability-register.py`.
