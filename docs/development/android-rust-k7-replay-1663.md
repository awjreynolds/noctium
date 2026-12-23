# Android and Rust K7 replay for #1663

## Current-main run, 2026-12-22

The K7 replay passed at `28361bcc` through the
[combined replay](android-1598-qualification.md#current-main-run-2026-12-22),
which records the emulator identity. It used the shared
`noctium-api35-arm64` AVD and the existing ADB server.

Both fresh proofs verified in Rust. All 20 transcript fields matched in the
22-field statements, and each crossed header was rejected. Android returned
`14` after five typed callbacks. It rejected the malformed, crossed and stale
replies and the wrong target profile. The proof stayed unfunded and
unsubmitted, so this run has no finalized receipt.

The shared proof inputs, host plan and five callback reply digests match the
original tables below. These values identify the new run:

| Artifact | SHA-256 |
| --- | --- |
| Android public intent | `8e3b18a7f54cf8e2eb48ab476391f0e7cbc94e3afd0699b0ef19bf37f4abc925` |
| Rust public intent | `0d5cda4d313508473a42c2736b4fec9a1a470e844127ba071c65438c9c44a667` |
| AAR | `b5a4e3aa72a953f6613a3d10abe74a034be3f803b1c4edff0cace06bd5679d71` |
| K7 APK | `022f48e09735013a92dee7bf69fdc889d188df9028b0aab0fed862e297fed062` |
| JNI library | `8234b63415243e67359901f939b84a3a5722ed0cd85e92427345f050b1b73c91` |
| `runtime/Cargo.lock` | `4bc3c5b2ecef7ff69d5d600a310601ef19ca257bc077d1b5aa1bde9b75a2cd90` |
| `runtime/tests/witness_execution_public.rs` | `3ee1cc65ff09280ab20e2310382fbee262febe3d73c1ae7692e2f8621198f0c6` |
| `scripts/proofs/replay-android-rust-k7.sh` | `a6b7ba7a9ca2d6dd14bc21ddbf4a294c93b6aa4e8ec4ca0512c5a91821467263` |

The [refusal rerun](android-1598-qualification.md#refusal-rerun-2026-12-22) at `0889b1d8` passed the same K7 checks. Its JNI library, runner,
lockfile and Rust test digests match this table. The new outputs are:

| Artifact | SHA-256 |
| --- | --- |
| Android public intent | `c6fee683e4567c79dbd240923ded4f31fff4f24ca92679763e65fa926d86f517` |
| Rust public intent | `2081b11531f3d2b7d717d886bcd65bc7f8987f1ac76c2ee1e46ea7b4f7dc2e2a` |
| AAR | `0e48d582d1dd3816d15fec1caad1a0796e4b20c897d5e79d9209873df191a1d5` |
| K7 APK | `39cebcd96daca0a092c3f6899b61d18889c763d652010e1eff587a1312cfdcef` |

## Disposable emulator run, 2026-12-18

This development check covers `TypedWitness.ScalarWitness.claim` on the
AOSP Android 15 API 35 ARM64 emulator and a separate Rust process on Apple
silicon. Both use the K7 bundle from `build/experiments/1657-k7/web` and
the shared scalar corpus described below. The run had no physical device,
wallet, ledger, transaction signature, funding, submission or deployment.
Android requires an APK signature. The packaging step generated a one-day
test key in scratch and discarded the key after packaging.

### Verified result

Two fresh proofs verified. Each statement had 22 fields. All 20 transcript
fields matched. The Rust verifier rejected each of the two header fields
from the other proof separately, then rejected both together. Both hosts
processed five callbacks and returned `14` for `expected=14`, `seed=7`.

Both hosts refused the first accepted cache reply on the second cache
request. The two replies differ only by request ID. Android returned status 4
and preserved the exact public and private pending bytes after the stale,
malformed and crossed-attempt replies. The correct reply still advanced the
session. The wrong target profile also failed.

The runner requires one exact `INSTRUMENTATION_CODE: -1`, the Android
authenticated proof marker and one Rust comparison. The Rust test shares
its report format with Swift, so `swiftIntentSha256` refers to the Android
intent here. The runner compares this digest with the Android proof bytes,
checks both hosts' refusal flags and joins the manifest and parameter
digests to the preflight. Offline checks exercised two valid reports and
54 refusals, including duplicate fields, a status of `-10`, missing markers,
non-Boolean flags and crossed digests.

The shared input hashes match the original table below. Package and intent
hashes identify this run. Packaging timestamps, test keys and proof
randomness vary between runs.

| December 18 artifact | SHA-256 |
| --- | --- |
| Android public intent | `c7dd3b0066adb3d0985654f2242a3e3a2ddf0f767017f50b07a2750ad45b430c` |
| Rust public intent | `6bd79bbd1d76044ceb0ff621cf086147fd25235a2493b079ef27936c1301d2e0` |
| AAR | `13f0a8a6a56756555e5ff5af288183ebf25c4ada44756652f529d058ad4b8cc2` |
| Temporary APK | `59dd2c901ac9dc28725cea547dcd8059aff4737cc14768082b26a02842d6f864` |
| JNI library | `001a49715859bc9ea2732baefdc2a3600e55b9b8edd4909f4b920c73ed664d77` |
| `runtime/tests/witness_execution_public.rs` | `aec916f644c335b9b36919c47ef51e6d8de618c2bf33824985a96ba8504e5170` |
| `scripts/proofs/replay-android-rust-k7.sh` | `a6b7ba7a9ca2d6dd14bc21ddbf4a294c93b6aa4e8ec4ca0512c5a91821467263` |

### Prerequisites and isolation

The qualified host used hardware acceleration, Rust 1.100.0 with the
`aarch64-linux-android` target, a populated offline Cargo cache, Python 3,
Kotlin 1.9.24 and JDK 21.0.13.1+2. Under `build/toolchains/android-sdk`,
the [runner](../../scripts/proofs/replay-android-rust-k7.sh) expects
platform tools, emulator 37.3.10.0, SDK platform 35, build tools 35.0.0,
NDK 30.0.16248370, the default API 35 `arm64-v8a` image and the
`noctium-api35-arm64` configuration. The JDK path in the runner follows the
macOS distribution.

Start in the repository root with ports 5554, 5555 and 5749 free. The
runner alone accepts an existing matching emulator. For a disposable run,
use a private ADB server and copy only the AVD configuration. The following
Bash session keeps the shared Cargo target, redirects the runner's checkout
paths to scratch and starts with empty Android user data. The Rust bundle
verifier rejects symlinks in the fixture path.

```bash
(
  set -eu
  source scripts/noctium-dev-env.sh
  shared=$NOCTIUM_CHECKOUT
  sdk="$shared/build/toolchains/android-sdk"
  mkdir -p build/experiments
  scratch=$(mktemp -d "$PWD/build/experiments/android-k7.XXXXXX")
  trap 'rm -rf "$scratch"' EXIT
  export NOCTIUM_CHECKOUT="$scratch" CARGO_NET_OFFLINE=true
  export HOME="$scratch/home" TMPDIR="$scratch/tmp"
  export ANDROID_USER_HOME="$HOME/.android" ANDROID_EMULATOR_HOME="$HOME/.android"
  export ANDROID_ADB_SERVER_PORT=5749 ADB_LOCAL_TRANSPORT_MAX_PORT=5555
  unset ANDROID_SERIAL ADB_VENDOR_KEYS ADB_SERVER_SOCKET
  tools="$scratch/build/toolchains"
  avd="$tools/android-sdk/avd"
  name=noctium-api35-arm64
  fixture="$scratch/build/experiments/1657-k7/web"
  mkdir -p "$ANDROID_USER_HOME" "$TMPDIR" "$avd/$name.avd" "$fixture" "$scratch/tests/fixtures"
  cp "$sdk/avd/$name.avd/config.ini" "$avd/$name.avd/"
  printf 'avd.ini.encoding=UTF-8\npath=%s/%s.avd\ntarget=android-35\n' "$avd" "$name" > "$avd/$name.ini"
  for part in ndk emulator platform-tools platforms build-tools system-images licenses; do
    ln -s "$sdk/$part" "$tools/android-sdk/$part"
  done
  for part in android-jdk21 android-kotlin-1.9.24; do
    ln -s "$shared/build/toolchains/$part" "$tools/$part"
  done
  cp -R "$shared/build/experiments/1657-k7/web/"{bundle,srs,target.json} "$fixture/"
  cp tests/fixtures/k7-rust-swift-corpus.json "$scratch/tests/fixtures/"
  (cd "$fixture" && printf '%s  %s\n' \
    700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc bundle/manifest.json \
    e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d srs | shasum -a 256 -c -)
  if lsof -nP -iTCP:5554 -iTCP:5555 -iTCP:5749 -sTCP:LISTEN; then exit 1; fi
  adb="$tools/android-sdk/platform-tools/adb"
  "$adb" -P 5749 --one-device NOCTIUM_DISPOSABLE_ONLY start-server
  trap '"$adb" -P 5749 kill-server || true; rm -rf "$scratch"' EXIT
  devices=$("$adb" devices)
  test -z "$(awk 'NR > 1 && NF {print $1}' <<< "$devices")"
  bash scripts/proofs/replay-android-rust-k7.sh
)
```

The preflight checks the 12 bundle payloads against the manifest and
compares the JNI library in the AAR and APK. The runner checks the emulator
identity before installation, uninstalls the smoke package on exit and
stops the emulator it started. The outer session removes the private ADB
keys and disposable AVD.

## Original run, 2026-12-15

The original replay used the same AOSP Android 15 API 35 ARM64 emulator
configuration, `noctium-api35-arm64`.

### Selected operation

The replay uses `tests/WitnessSource.lean`, entrypoint `TypedWitness.ScalarWitness.claim`, the typed witness binding and control roles, and the `midnight-ledger-9-zkir-3.2.1` profile at K7. Both hosts use `tests/fixtures/k7-rust-swift-corpus.json`, including the same inputs (`expected=14`, `seed=7`) and host context. The Android source-control plan is `TypedWitness.scalarHost.control.json`. The Rust reference consumes the authenticated `claim` bundle control plan.

The authenticated local proof bundle, target, and SRS came from the existing `build/experiments/1657-k7/web` qualification output. The Android host plan was compiled from `tests/WitnessSource.lean` in this worktree and compared byte-for-byte with the committed `TypedWitness.scalarHost.control.json` fixture. The original run reused these qualification artifacts and the #1598 AAR.

Android loaded the locally qualified AAR from #1598, built a fresh APK with `WitnessSmoke.kt`, then ran it on serial `emulator-5554`. No localnet call, deployment, or transaction submission occurred. The Rust host ran `packaged_swift_and_rust_verify_one_scalar_witness_statement` against the Android report and the same authenticated bundle, K7 parameters, and corpus.

### Result

Both hosts completed the typed witness with callback order `cache`, `cache`, `lookup`, `cache`, `lookup` and result `14` (`3134` as UTF-8 hex). Android recorded callback value bytes `31`, `31`, `3134`, `31`, `3134` and SHA-256 pins for each full typed reply. The Rust test matched the callback order and result.

Android returned a locally proved, unfunded and unsubmitted public intent. Rust verified the Android intent and generated and verified its own proof with the same public transcript. The public statements contain 22 fields. The 20 transcript fields matched. Their two leading binding and communication commitments differ because each proof uses fresh randomness. A crossed proof statement failed verification.

The Android runtime rejected a malformed callback and a crossed attempt with status 4 (`NOCTIUM_CONTROL_INVALID_RESPONSE`). Both failures left the pending request intact. It rejected a target descriptor pinned to the wrong profile with status 1 (`NOCTIUM_CONTROL_INVALID_ARGUMENT`).

Android and Rust consumed the same source, corpus, bundle manifest, profile, impact plan, circuit, witness binding, witness control, SRS, and verifier key. Their SHA-256 values appear below. Android also consumed the host control plan and the pinned AAR. The Rust run used the recorded runtime lockfile and cross-host test source.

The callback reply byte strings and their SHA-256 values, in execution order, were:

| Callback | Reply bytes SHA-256 |
| --- | --- |
| `cache` 1 | `ba94bc6215a7971d8455ab056a39710974439f7701bbcd340fa30fda422bd79f` |
| `cache` 2 | `2fc98956ed756a1abdfc3c3c21d337134bd2266803bf683243d719cd829bbfc8` |
| `lookup` 1 | `e4edf7c37f4d91506b18240535d47ed161c8d2b63c5fa0183495e72dee349ce0` |
| `cache` 3 | `c0e0e04c75de2137810884ae2091c614111658c86a8a04c486c83e3e00bb64dd` |
| `lookup` 2 | `5eabadc35e36607aca96a32f998511be49b72846ec131e090bb50bfc81b629bf` |

### Recorded artifact hashes

Shared Noctium source and proof inputs:

| Artifact | SHA-256 |
| --- | --- |
| `tests/WitnessSource.lean` | `2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8` |
| Host context corpus | `8785e2106e7a952af9accd5094ac3617f7b433edb15850676504f4f20d220da0` |
| Bundle manifest | `700921cb3508d792be61db36f46021272a938f381c5e7d4654b8ab37b471ddfc` |
| Target profile | `02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093` |
| Impact plan | `7ff9ef2745646e2ca3cee0ffefc2beb7bdc0a1a4a24a2de2f7ee41df150e7bf2` |
| Circuit | `2633a900cefbc639c58b1fea4b8b003c145f637854543239ac832c243a45a0f7` |
| Witness binding | `130d5471a12610fe0b8ad73300fb4d00c6ca480835c1b28daadf9a49d0f102a5` |
| Witness control | `d3af07dc7d3c8afcba3b1685079a48760b815ecd8f34f7a1a50219d12249dfd6` |
| K7 proof parameters | `e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d` |
| Verifier key | `68158626b25f84549786a1b5f75d993b1a9ae02853e8a1dd4bc3fd08befc8482` |

Android package and emulator:

| Artifact | SHA-256 |
| --- | --- |
| #1598 Android AAR | `bfd58037fff4bf931009301d18481ccb7c90f64d7ad6919b1d44b0aa153945fb` |
| #1663 instrumentation APK | `8133ffb93143ed92b33444b5f451c4895bd8766540f473eda9f23507635a1abe` |
| AAR JNI library | `dcf2329b9a97d12499398c83797545eb9302a850b542f230e1ae955bdba8aa36` |
| Android host plan | `bb0c9e63f621cad815872f2de67c70ebbd6d293f609c0318cda3b262ce1c4675` |
| Emulator executable, version 37.3.10.0 | `0f68fca3fe79c8eb016ede9c3c0ffdba2b9d5b25c3165ec725c4bd5c28905f74` |
| AVD configuration | `2612ead7eab7dd4dea141750a43ba36a6200a99a997979911d6c475ece21eb88` |

The emulator reported API 35, ABI `arm64-v8a`, and fingerprint `Android/sdk_phone64_arm64/emu64a:15/AE3A.240806.019/12368160:userdebug/test-keys`. Android's public intent SHA-256 was `270bf341a6723bbf564f8894d645cab5e07943f9970f2eb5e2f08c6ed66b394f`.

Rust used the same proof input bundle and corpus. The runner records `runtime/Cargo.lock` and the cross-host test source from the exact worktree used by Cargo. Their SHA-256 values are `4bc3c5b2ecef7ff69d5d600a310601ef19ca257bc077d1b5aa1bde9b75a2cd90` and `d5d7ff71999d07cb24645b3063c887110065e1af880c9fa8a34d6287c8c7cf06`.

### Later package replays

Run `bash scripts/proofs/replay-android-rust-k7.sh` on the qualified host.
The runner builds the current AAR and APK in temporary storage using the
shared Cargo target. The original #1598 AAR predates the List API and fails
the current class check. The runner checks the new AAR digest at packaging,
preflight and after the Rust comparison. Preflight also compares the JNI
library in both archives. The hashes above identify the historical run.

After adding List pages, the API 35 ARM64 replay passed on `emulator-5554`.
Rust verified Android's proof and its own fresh proof. Both hosts matched
all 20 compared transcript fields of the 22-field public statement.

| List SDK replay artifact | SHA-256 |
| --- | --- |
| AAR | `c6a9a6823754a765cd0739f4887852d57171f3e747c4d197b7ba14264ea180bc` |
| APK | `f77e5ab410033cbe45ef36c491aebaa5ab8cfcadaaf5ed8c41fb7177f20ccd9a` |
| JNI library | `c3ff58060df2885e62b10ce00d02c111b8b855a5c438f7712a12ba72504259c2` |

The SDK from `71eaa737` passed the combined replay on the same emulator.
Run `bash scripts/proofs/replay-android-rust-k7.sh --with-collections` to
build one AAR for both APKs. The first APK checked List, Map and Set pages.
The runner removed the first package before installing the proof APK.
Both K7 proofs verified and all 20 compared transcript fields matched.

| Combined replay artifact | SHA-256 |
| --- | --- |
| Shared AAR | `ba2099c47a0f68e5930db6952dca14339ed79b8adba25b297c2cf702d6707a14` |
| Collections APK | `ca1dc1e07d7bc21a85145a31c6263cd2047dcd9c2006bd2ed3cc4b537c5a3df6` |
| K7 APK | `36980941d842d6f7919768796944efea1620cb6450dad85cd7b411726fe3f8a5` |
| JNI library | `c3ff58060df2885e62b10ce00d02c111b8b855a5c438f7712a12ba72504259c2` |

The runner checks the authenticated bundle manifest and passes its digest
to both hosts. ADB readiness and boot checks have deadlines. The runner
refuses to replace an installed smoke app. Cleanup uninstalls the test APK,
stops only an emulator started by the runner, and removes the scratch
directory containing both packages.

The emulator and host configuration are local qualification only. This result does not cover a physical Android device, another API level, a funded transaction, or deployment. The #1663 source operation, proof roles, profile and emulator are now fixed for this replay. GitHub issue state and CI were not changed.
