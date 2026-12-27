# Android and Rust proof replay for #1663

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

The [runner](../../scripts/proofs/replay-android-rust-k7.sh) proves
`TypedWitness.ScalarWitness.claim` on the Android emulator and in a separate Rust
process. Both use the same bundle and the same
[inputs](../../tests/fixtures/k7-rust-swift-corpus.json), with `expected=14` and
`seed=7`. The circuit size on ZKIR 4 is K9. The names of the page, the runner and the
inputs keep the K7 of ZKIR 3.2.1. No record of a run on Ledger 10 is in the repository yet.

## Run

Prepare the bundle and the K9 parameters with
[prepare-qualification.py](../../sdk/typescript/test/prepare-qualification.py). The runner
reads them from `build/experiments/scalar-witness/fixture` in the main checkout, or
from the directory that you pass. The
[host tools and the AVD](android-1598-qualification.md#host) are the same as for the
other Android checks.

```bash
bash scripts/proofs/replay-android-rust-k7.sh
```

## What the replay checks

- Android calls the providers in the order `cache`, `cache`, `lookup`, `cache`, `lookup`
  and returns `14`. The Rust test must observe the same order and result.
- Android refuses a malformed reply, a reply from another attempt and a stale reply with
  status 4. The pending public and private bytes must stay the same. The Rust test
  refuses a reply from another attempt and a stale reply.
- Android refuses a target descriptor with another profile with status 1.
- The proof is unfunded and unsubmitted.
- Rust verifies the Android proof and its own proof. The statements have 22 fields. The 20
  transcript fields must match. The first two fields depend on proof randomness, and
  replacing either of them must make the verification fail.
- The bundle manifest, parameters, circuit and profile digests must agree between Android,
  Rust and the check before installation. The JNI library in the AAR must equal the one
  in the APK.

The Rust part is `packaged_swift_and_rust_verify_one_scalar_witness_statement` in
[witness_execution_public.rs](../../runtime/tests/witness_execution_public.rs). It shares its
report format with Swift, so `swiftIntentSha256` refers to the Android intent here.

The runner prints a JSON summary with the digests of the proof inputs, the callback
replies, both intents, the AAR, the APK, the JNI library and the emulator. Intent and
APK digests differ between runs, because proofs use fresh randomness and packaging uses a
fresh test key.

## Limits

The replay covers one emulator. It covers no physical device, no other API level, no
funded transaction and no deployment.
