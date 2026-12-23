# Android authenticated Map pages, #1379

The packaged Android SDK exposes `LedgerSnapshot.fieldBoolMapPage` for
authenticated `Map<Field, Bool>` pages. It decodes decimal Field keys and
Boolean values, rejects noncanonical keys and values, and returns the native
continuation offset. The existing `listPage` API remains covered by the same
instrumentation APK.

## Result

The source-generated `AndroidCollectionPages.inspect` plan pins the `flags`
Map schema. Rust regenerated the two overwrite snapshots and compared their
tagged bytes with the packaged fixtures. The Android run then checked an empty
Map, key 2 changing from `true` to `false`, and numeric key ordering across
pages (`1`, `2`, then `10`). It also re-ran the List paging checks.

The replay rejected a tampered state digest, an authenticated plan with a
rehashed but incorrect List layout for `flags`, a truncated state with its
matching digest, an offset above the native limit, a changed plan artifact,
and a plan pinned to the wrong target profile. The native limit rejection
returned status 5. The other native rejections returned status 1.

The AAR structural check passed, all 9 AAR checker tests passed, the APK
signature verified, and instrumentation returned
`NOCTIUM_ANDROID_COLLECTION_PAGES_PASS` with code `-1`.

The Android run used AVD `noctium-api35-arm64`, serial `emulator-5554`,
emulator 37.3.10.0, Android 15 / API 35, ABI `arm64-v8a`, fingerprint
`Android/sdk_phone64_arm64/emu64a:15/AE3A.240806.019/12368160:userdebug/test-keys`.

## Artifact identities

| Artifact | SHA-256 |
| --- | --- |
| Lean source | `0c6949f2ef5824683542d7be9b48c4995862ccfc229b24a17d871cf9af9800cf` |
| Generated plan | `cfb83447d09668cbce212083a83fdbe921a7694766de1f96ea3f0a340fbfd342` |
| Empty tagged snapshot | `dcaddae632fe51a9cf078590bc57684fd9d2031d5692ee8c4d5a9a9fb09c7998` |
| Populated List and Map tagged snapshot | `93cac1198dfeb5849e9f9e648a8cbff029080ec8625143db93c01651dadfd965` |
| Map before overwrite, keys 1 and 2 are `true` | `da84d808d74e4e33ebdfcae21729ea7530d56d12729fbbe2db97be585bcc6274` |
| Map after overwrite, key 2 is `false` | `a3ca8221c6b097d86bccbcb7ff64a44c60f0b27887bf95bd7f4521b9473684cb` |
| Android AAR | `4f39b3d285a97a5f2c8541b1962ed72fe32f0286d2d895b8c3cdea756b5c95fc` |
| Signed instrumentation APK | `ec5c17bc1dcb1c4e93a6a2a90751abd1cd0f4763fa54bb36aedc0380095963e6` |
| JNI library inside AAR | `c3ff58060df2885e62b10ce00d02c111b8b855a5c438f7712a12ba72504259c2` |
| Emulator executable | `0f68fca3fe79c8eb016ede9c3c0ffdba2b9d5b25c3165ec725c4bd5c28905f74` |
| AVD configuration | `2612ead7eab7dd4dea141750a43ba36a6200a99a997979911d6c475ece21eb88` |

These are synthetic public snapshots for SDK qualification. They do not
establish chain provenance or a finalized transaction.

## Current-main run, 2026-12-22

The Map checks passed again at `28361bcc` through the
[combined replay](android-1598-qualification.md#current-main-run-2026-12-22).
The Rust transition test reproduced both overwrite snapshots byte for byte.
The emulator read keys `1`, `2` and `10` in order across two pages and
returned status 5 for the invalid offset. It returned status 1 for the wrong
Map layout and changed state digest. The source, plan, snapshot, emulator
executable and AVD digests match the table above.

The [refusal rerun](android-1598-qualification.md#refusal-rerun-2026-12-22) at `0889b1d8` repeated the offset, layout and digest cases, each
paired with an accepted Map call. It also refused changed plan bytes and a
wrong target profile with status 1.

| Output | `28361bcc` | `0889b1d8` |
| --- | --- | --- |
| AAR | `b5a4e3aa72a953f6613a3d10abe74a034be3f803b1c4edff0cace06bd5679d71` | `0e48d582d1dd3816d15fec1caad1a0796e4b20c897d5e79d9209873df191a1d5` |
| Collections APK | `a98b76e70b9e6d14e7a823489ebed92b86eb061f79b118a1b3b23fdc30b8eab8` | `992e2484ebdbdd110b7b94822c5d2f0e19946c8e584454c581e2f4baa8e7aa93` |
| JNI library | `8234b63415243e67359901f939b84a3a5722ed0cd85e92427345f050b1b73c91` | `8234b63415243e67359901f939b84a3a5722ed0cd85e92427345f050b1b73c91` |

## Replay

Use the [shared collection-page replay](android-list-pages-1378.md#replay-collection-pages).
It regenerates the source plan and overwrite snapshots, then runs the Rust
byte comparison and one Android APK covering both List and Map pages.
The runner verifies the named AVD on `emulator-5554`, bounds startup and
boot, and removes its package and temporary outputs on exit. An emulator
already running before the replay stays open.
