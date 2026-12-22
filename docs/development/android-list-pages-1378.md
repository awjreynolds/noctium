# Android authenticated List pages, #1378

The packaged Android SDK now exposes the native `noctium_ledger_collection_page`
ABI through `LedgerSnapshot.collectionPage` and a decoded `listPage` helper. JNI
borrows bounded request, plan, and state buffers, releases them after the native
call, then copies and frees the native result token.

The replay used a plan generated from
[`CollectionPages.lean`](../../sdk/android/tests/CollectionPages.lean). Its
three state declarations match the retained public empty and populated tagged
snapshot fixtures. The snapshots are synthetic test data, not finalized ledger
state. The hashes pin the exact bytes consumed by the emulator. They do not
establish chain provenance.

## Result

The signed APK passed on AVD `noctium-api35-arm64`, serial `emulator-5554`,
Android API 35, ABI `arm64-v8a`, emulator 37.3.10.0. Instrumentation returned
code `-1` and `NOCTIUM_ANDROID_COLLECTION_PAGES_PASS`.

The test read an empty List, then read `["11", "22"]` followed by `["33"]`
using the returned offset `2`. It rejected a changed state digest, different
plan bytes under the source plan digest, and a plan pinned to an invalid profile.
Each native rejection returned `INVALID_ARGUMENT` status `1`.

| Input or output | SHA-256 |
| --- | --- |
| Lean source | `0c6949f2ef5824683542d7be9b48c4995862ccfc229b24a17d871cf9af9800cf` |
| Generated `AndroidCollectionPages.inspect` plan | `cfb83447d09668cbce212083a83fdbe921a7694766de1f96ea3f0a340fbfd342` |
| Empty tagged snapshot | `dcaddae632fe51a9cf078590bc57684fd9d2031d5692ee8c4d5a9a9fb09c7998` |
| Populated tagged snapshot | `93cac1198dfeb5849e9f9e648a8cbff029080ec8625143db93c01651dadfd965` |
| Default ARM64 AAR | `c402d4b3da30de3a334ebc2d0408a6ebdecf36b1a2e1af15ca9d2da0bf75cbde` |
| Signed smoke APK | `76772ac12262d47e52d09537219e63d97231b4b657db1768462abd2454fb6937` |

## Current-main run, 2026-12-22

The List checks passed again at `28361bcc` through the
[combined replay](android-1598-qualification.md#current-main-run-2026-12-22),
which records the emulator identity. Instrumentation returned code `-1` and
`NOCTIUM_ANDROID_COLLECTION_PAGES_PASS`. The source, plan and snapshot
digests match the table above.

The test read the empty List, then `["11", "22"]` and `["33"]`. At
`28361bcc` it had no List-specific refusals. Its digest, plan and profile
cases used the Map and Set declarations.

The [refusal rerun](android-1598-qualification.md#refusal-rerun-2026-12-22) at `0889b1d8` closes this gap. Each case first read the `values`
List successfully, then changed one input. The changed snapshot digest,
changed plan bytes and wrong target profile each returned status 1.

| Output | `28361bcc` | `0889b1d8` |
| --- | --- | --- |
| AAR | `b5a4e3aa72a953f6613a3d10abe74a034be3f803b1c4edff0cace06bd5679d71` | `0e48d582d1dd3816d15fec1caad1a0796e4b20c897d5e79d9209873df191a1d5` |
| Collections APK | `a98b76e70b9e6d14e7a823489ebed92b86eb061f79b118a1b3b23fdc30b8eab8` | `992e2484ebdbdd110b7b94822c5d2f0e19946c8e584454c581e2f4baa8e7aa93` |
| JNI library | `8234b63415243e67359901f939b84a3a5722ed0cd85e92427345f050b1b73c91` | `8234b63415243e67359901f939b84a3a5722ed0cd85e92427345f050b1b73c91` |

## Replay collection pages

Run the [local Android replay](../../scripts/proofs/replay-android-rust-k7.sh)
on the [qualified API 35 host](android-1598-qualification.md).

```sh
bash scripts/proofs/replay-android-rust-k7.sh --collections-only
```

For the collection checks and the [Android/Rust K7 proof](android-rust-k7-replay-1663.md)
together, use `--with-collections`. Both APKs share one freshly built AAR
and one emulator session. The script uninstalls the collection APK before
installing the K7 APK.

The runner regenerates the source plan and checks the native snapshot bytes
before packaging. The [Map record](android-map-pages-1379.md) lists the
overwrite cases and artifact hashes. Package signing uses a fresh test key,
so compare each signed APK with its own run log.

The runner checks AVD `noctium-api35-arm64`, serial `emulator-5554`, API 35
and ABI `arm64-v8a`. An existing smoke package stops the replay. On exit the
runner removes its package and temporary files. Only an emulator started by
the runner is stopped.
