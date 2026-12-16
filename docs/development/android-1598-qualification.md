# Android API 35 ARM64 qualification

The Noctium Android SDK passed a local K7 authenticated witness proof on an
Android 15, API 35, `arm64-v8a` AOSP emulator. The emulator used the Pixel 7a
profile and was named `noctium-api35-arm64`. The APK installed and ran through
instrumentation, which reported `Noctium Android K7 authenticated witness proof
passed`. The APK was uninstalled and the emulator was stopped. The AVD and SDK
remain available for reuse.

## Reproduce

Use Android SDK Platform 35, Build Tools 35.0.0, Emulator 37.3.10, NDK
30.0.16248370, Rust 1.100.0 with `aarch64-linux-android`, and an AOSP API 35
ARM64 AVD named `noctium-api35-arm64`. The qualified host keeps
the AVD under `build/toolchains/android-sdk/avd` in the main checkout.
The [K7 fixture](typed-witness-qualification.md) supplies the public bundle,
parameters and target under `build/experiments/1657-k7/web`.

Use the [Android and Rust replay](android-rust-k7-replay-1663.md) for the
current SDK. The following commands check the freshly generated host plan
against the fixture before running the emulator test.

```bash
(
  set -euo pipefail
  source scripts/noctium-dev-env.sh
  mkdir -p build/experiments
  scratch="$(mktemp -d "$PWD/build/experiments/android-host-plan.XXXXXX")"
  trap 'rm -rf -- "$scratch"' EXIT
  lake exe noctium compile tests/WitnessSource.lean \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
    --emit control --output "$scratch/plans"
  cmp "$scratch/plans/TypedWitness.scalarHost.control.json" \
    runtime/tests/fixtures/witness/321/TypedWitness.scalarHost.control.json
  bash scripts/proofs/replay-android-rust-k7.sh
)
```

The runner shares the Cargo cache, builds fresh packages, checks the
emulator on port 5554 and refuses to overwrite a pre-existing test app.
Cleanup removes the test app and packages and stops an emulator started
by the runner. The archive hashes below record the original qualification.

## K9 PrivateClaim proof on Android

On 15 December 2026 the API 35 ARM64 emulator rejected an altered
credential and generated and verified a proof for the public
[PrivateClaim fixture](../../scripts/zkir/claim-config.mjs). The test
checked the returned public intent digest and required both funding and
submission flags to be false. The claim takes explicit inputs. The
separate K7 check covers typed witness callbacks. Neither run exercises
private-state recovery or physical hardware.

The [fixture generator](../../scripts/zkir/prepare-private-claim-proof.sh)
rebuilds the selected compiler modules and checks the emitted plan and
relation against the reviewed source profile. The shared checkout must
contain the pinned ZKIR build and public ledger parameters under
`build/experiments/1608-zkir`, the K9 SRS in
`build/experiments/mint-whole/funded/params` and the local
`runtime/target/debug/noctium-bundle` assembler. Offline npm uses the
locked ledger-v9 1.0.2 package for synthetic inputs.

Run the generator without arguments to inspect a candidate manifest digest.
Review the source, toolchain and bundle independently before supplying a
trusted digest. The manifest includes the compiler checkout revision.
Changing HEAD changes the digest even when the circuit stays identical.

```bash
bash scripts/zkir/prepare-private-claim-proof.sh
bash scripts/proofs/replay-android-rust-k7.sh --private-claim "$TRUSTED_MANIFEST_SHA256"
```

At compiler checkout `bca3be60`, two local generations reproduced
`ca2462255ef041ad6184314d66de06c570c42fedbb5210bd0baafb52d23526d9`.
The APK test returned the matching manifest marker and instrumentation
code `-1`. The runner removed the test app, packages and generated fixture.
An incorrect manifest digest failed before packaging. This is a local
fixture check. The [earlier funded claim](android-witness-sdk.md) used a
separate deployment.

## Recorded artifacts and terms

| Artifact | SHA-256 |
| --- | --- |
| Android AAR | `bfd58037fff4bf931009301d18481ccb7c90f64d7ad6919b1d44b0aa153945fb` |
| Smoke APK | `71ec05c18dd439703ec223d48ae649eddd56396550a6b2e4971241424f2fd066` |

An initial blanket SDK manager command accepted all eight license prompts.
The eight local acceptance markers were removed. After the user explicitly
authorized the January 16, 2019 SDK manager agreement, an interactive run
accepted only `android-sdk-license` and declined the other seven families.
The final SDK directory has only the `android-sdk-license` marker. The separate
Google APIs image and its license were not used. The default AOSP image was
sufficient for this test.

This result covers the API 35 ARM64 AOSP emulator path. Google APIs images,
other API levels, and physical devices remain untested. The local package list,
license acceptance record, and full qualification logs are under
`build/experiments/android-1598/`.
