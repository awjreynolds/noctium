# Android and Rust K7 replay for #1663

Recorded 2026-12-15 on the AOSP Android 15 API 35 ARM64 emulator `noctium-api35-arm64`.

## Selected operation

The replay uses `tests/WitnessSource.lean`, entrypoint `TypedWitness.ScalarWitness.claim`, the typed witness binding and control roles, and the `midnight-ledger-9-zkir-3.2.1` profile at K7. Both hosts use `tests/fixtures/k7-rust-swift-corpus.json`, including the same inputs (`expected=14`, `seed=7`) and host context. The Android source-control plan is `TypedWitness.scalarHost.control.json`. The Rust reference consumes the authenticated `claim` bundle control plan.

The authenticated local proof bundle, target, and SRS came from the existing `build/experiments/1657-k7/web` qualification output. The Android host plan was compiled from `tests/WitnessSource.lean` in this worktree and compared byte-for-byte with the committed `TypedWitness.scalarHost.control.json` fixture. The original run reused these qualification artifacts and the #1598 AAR.

Android loaded the locally qualified AAR from #1598, built a fresh APK with `WitnessSmoke.kt`, then ran it on serial `emulator-5554`. No localnet call, deployment, or transaction submission occurred. The Rust host ran `packaged_swift_and_rust_verify_one_scalar_witness_statement` against the Android report and the same authenticated bundle, K7 parameters, and corpus.

## Result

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

## Recorded artifact hashes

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

## Reproduction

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
