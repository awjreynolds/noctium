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

## Current-main run, 2026-12-22

The combined collection and K7 replay passed from a clean checkout of
`28361bcceb9dd8cb9e77f92d4866898a8c89cb5b`. It built one AAR, ran both
APKs in one emulator session and exited 0.

```bash
CARGO_NET_OFFLINE=true bash scripts/proofs/replay-android-rust-k7.sh --with-collections
```

| Identity | Recorded value |
| --- | --- |
| Serial and AVD | `emulator-5554`, `noctium-api35-arm64`, device `pixel_7a` |
| API and ABI | 35, `arm64-v8a` |
| Build fingerprint | `Android/sdk_phone64_arm64/emu64a:15/AE3A.240806.019/12368160:userdebug/test-keys` |
| Emulator version | 37.3.10.0, build 16970787 |
| Emulator executable SHA-256 | `0f68fca3fe79c8eb016ede9c3c0ffdba2b9d5b25c3165ec725c4bd5c28905f74` |
| AVD configuration SHA-256 | `2612ead7eab7dd4dea141750a43ba36a6200a99a997979911d6c475ece21eb88` |
| Noctium artifact profile | `midnight-ledger-9-zkir-3.2.1` |
| Target profile SHA-256 | `02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093` |
| AAR SHA-256 | `b5a4e3aa72a953f6613a3d10abe74a034be3f803b1c4edff0cace06bd5679d71` |
| JNI library SHA-256 | `8234b63415243e67359901f939b84a3a5722ed0cd85e92427345f050b1b73c91` |
| Collections APK SHA-256 | `a98b76e70b9e6d14e7a823489ebed92b86eb061f79b118a1b3b23fdc30b8eab8` |
| K7 APK SHA-256 | `022f48e09735013a92dee7bf69fdc889d188df9028b0aab0fed862e297fed062` |

On the emulator, the K7 smoke test rejected a target descriptor for
`midnight-ledger-9-zkir-3.2.0` with status 1 before preparing a proof.
The emulator has only the selected ABI, so wrong-ABI rejection comes from
the [offline checker tests](../../sdk/android/tests/test_check_smoke_proof.py).
They use synthetic packages and a simulated ADB device. An `x86_64` device
stops before installation, and a wrong library architecture or artifact
profile stops before any ADB query. All 17 checker tests passed at this
revision.

The runner verified List, Map and Set pages and two K7 proofs. The
[List](android-list-pages-1378.md), [Map](android-map-pages-1379.md),
[Set](android-set-pages-1380.md) and [K7](android-rust-k7-replay-1663.md)
records give the results. This run did not repeat the K9 claim below.

## Refusal rerun, 2026-12-22

The same command passed from a clean checkout of branch commit
`0889b1d892ce3b352799c4f1301e5e75d1a08e8a`. This commit changes the
[collection smoke test](../../sdk/android/tests/CollectionPagesSmoke.kt),
SHA-256 `6d0d18d0b29a729d8e72245512f676f999321c705a61f1222145cc0cd3375585`.
The runtime and SDK sources match `28361bcc`, and the JNI library is
byte-identical. The emulator identity and target profile match the table
above.

| Artifact | SHA-256 |
| --- | --- |
| AAR | `0e48d582d1dd3816d15fec1caad1a0796e4b20c897d5e79d9209873df191a1d5` |
| JNI library | `8234b63415243e67359901f939b84a3a5722ed0cd85e92427345f050b1b73c91` |
| Collections APK | `992e2484ebdbdd110b7b94822c5d2f0e19946c8e584454c581e2f4baa8e7aa93` |
| K7 APK | `39cebcd96daca0a092c3f6899b61d18889c763d652010e1eff587a1312cfdcef` |

Each of the 18 collection refusals now follows an accepted call and changes
one input. An edited plan is compared with the unedited plan after the same
JSON encoding and keeps a matching digest. For List, Set and Map pages, the
test changes the snapshot digest, plan bytes, target name, target profile
name, and both names together. It also checks the Map offset and layout and
a truncated Set snapshot.

The test failed on the emulator when each refusal case was given its valid
input. Six temporary native changes also made it fail: removing the profile,
snapshot digest or plan digest check, accepting any self-consistent profile,
and ignoring the target name or the profile contents. The unmodified native
control passed with the same JNI digest as the package.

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

These hashes identify the original K7 qualification with the
`midnight-ledger-9-zkir-3.2.1` profile. The
[15 December Android/Rust replay](android-rust-k7-replay-1663.md#original-run-2026-12-15)
used this AAR and recorded the emulator fingerprint.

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
