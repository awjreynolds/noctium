# Android authenticated Set pages, #1380

The packaged Android SDK exposes `LedgerSnapshot.bytes32SetPage` for
authenticated `Set<Bytes32>` snapshots. Each member is returned as 64
lowercase hexadecimal characters, without a prefix. The API validates the
native page kind, each 32-byte member and the continuation offset.

The source-generated `AndroidCollectionPages.inspect` plan binds the `members`
Set schema. The native transition test creates the empty state, inserts three
members, repeats one insertion, and removes it. The insertion and duplicate
insertion must serialize to the same `populated.state` bytes. The Android
manifest points both cases to that one retained fixture, so it adds no
duplicate state file. The removal uses the shared `removed.state` fixture.

Android instrumentation checked an empty Set, the insertion page with `01`
repeated 32 times and `04` repeated 32 times at `nextOffset: 2`, the
continuation with `09` repeated 32 times, the duplicate state, and the removal
page with `01` and `09` repeated 32 times. The same APK reran the Map and List
page checks. It rejected a tampered state digest, a malformed truncated state
with a recalculated digest, changed plan bytes under the original digest, and
a plan pinned to the wrong target profile. Each native rejection returned
status 1.

The native transition test passed 1/1. The AAR check passed, all 9 archive
checker tests passed, APK signature verification passed, and instrumentation
returned `NOCTIUM_ANDROID_COLLECTION_PAGES_PASS` with code `-1`.

## Artifact identities

| Artifact | SHA-256 |
| --- | --- |
| Lean source | `0c6949f2ef5824683542d7be9b48c4995862ccfc229b24a17d871cf9af9800cf` |
| Generated plan | `cfb83447d09668cbce212083a83fdbe921a7694766de1f96ea3f0a340fbfd342` |
| Empty tagged state | `dcaddae632fe51a9cf078590bc57684fd9d2031d5692ee8c4d5a9a9fb09c7998` |
| Inserted and duplicate tagged state | `93cac1198dfeb5849e9f9e648a8cbff029080ec8625143db93c01651dadfd965` |
| Removed tagged state | `96f40179e5eb22e12c282796b13ba9263f8e6d845afcc76f42d5c6abb28d437c` |
| Android AAR | `517d492bd1739ef82366c2d9a04c0f662b4e7232f8407f6516d0a672347f2564` |
| Signed instrumentation APK | `6f5f716cfbcf9afcc35fd3495ba4f61ee885bec1bd7b995cf9a22d629de47851` |
| JNI library inside AAR | `c3ff58060df2885e62b10ce00d02c111b8b855a5c438f7712a12ba72504259c2` |
| Emulator executable | `0f68fca3fe79c8eb016ede9c3c0ffdba2b9d5b25c3165ec725c4bd5c28905f74` |
| AVD configuration | `2612ead7eab7dd4dea141750a43ba36a6200a99a997979911d6c475ece21eb88` |

The replay used AVD `noctium-api35-arm64`, serial `emulator-5554`, emulator
37.3.10.0, Android API 35 and ABI `arm64-v8a`.

These are synthetic public snapshots for SDK qualification. They do not
establish chain provenance or a finalized transaction.

## Current-main run, 2026-12-22

The Set checks passed again at `28361bcc` through the
[combined replay](android-1598-qualification.md#current-main-run-2026-12-22).
This run includes the later shared-binding and scalar-read changes to
`runtime/src/collection_ffi.rs`. The Rust transition test passed 1/1 and
reproduced the empty, inserted, duplicate and removed states. The emulator
read the same members and returned status 1 for the truncated snapshot,
changed digest and changed plan. The source, plan, snapshot, emulator
executable and AVD digests match the table above.

The wrong-profile case in that run also returned status 1, but did not
isolate the profile check. It passed the `populated` variable with the
`inserted` digest. Both names refer to `populated.state`, so the digest did
match. The test never showed that the re-encoded plan was otherwise valid.
The [refusal rerun](android-1598-qualification.md#refusal-rerun-2026-12-22) at `0889b1d8` passes the matching snapshot and first accepts the
re-encoded plan with its original profile. Changing the target name, the
profile name or both then returned status 1. Removing the native profile
check in a temporary build made the smoke test fail.

| Output | `28361bcc` | `0889b1d8` |
| --- | --- | --- |
| AAR | `b5a4e3aa72a953f6613a3d10abe74a034be3f803b1c4edff0cace06bd5679d71` | `0e48d582d1dd3816d15fec1caad1a0796e4b20c897d5e79d9209873df191a1d5` |
| Collections APK | `a98b76e70b9e6d14e7a823489ebed92b86eb061f79b118a1b3b23fdc30b8eab8` | `992e2484ebdbdd110b7b94822c5d2f0e19946c8e584454c581e2f4baa8e7aa93` |
| JNI library | `8234b63415243e67359901f939b84a3a5722ed0cd85e92427345f050b1b73c91` | `8234b63415243e67359901f939b84a3a5722ed0cd85e92427345f050b1b73c91` |

## Replay

Run the shared local collections replay. It checks the source-generated plan
and retained native fixtures, builds one AAR and APK, runs List, Map and Set
instrumentation, then removes its emulator and generated outputs.

```bash
CARGO_NET_OFFLINE=true bash scripts/proofs/replay-android-rust-k7.sh --collections-only
```
