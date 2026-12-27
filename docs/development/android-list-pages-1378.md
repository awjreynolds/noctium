# Android authenticated List pages, #1378

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

The packaged Android SDK exposes the native `noctium_ledger_collection_page`
ABI through `LedgerSnapshot.collectionPage` and a decoded `listPage` helper.

The replay uses a plan generated from
[`CollectionPages.lean`](../../sdk/android/tests/CollectionPages.lean). The
snapshots are synthetic test data, not finalized ledger state, and do not
establish chain provenance. The
[fixture manifest](../../sdk/android/tests/collection-pages-fixture.json) pins the
SHA-256 digests of the source, the plan and every snapshot.

## What the test checks

The [smoke test](../../sdk/android/tests/CollectionPagesSmoke.kt) reads an empty List,
then `["11", "22"]` followed by `["33"]` from the returned offset `2`. It then
makes one accepted call for each refusal and changes one input. A changed snapshot
digest, changed plan bytes, a changed target name, a changed target profile name and
both names together must each return status 1.

## Replay collection pages

Run the [local Android replay](../../scripts/proofs/replay-android-rust-k7.sh)
on the [API 35 host](android-1598-qualification.md#host).

```sh
bash scripts/proofs/replay-android-rust-k7.sh --collections-only
```

The [Android and Rust proof](android-rust-k7-replay-1663.md) is a separate run of the same script
without this option.

The runner regenerates the source plan and compares the native snapshot bytes
with the fixtures before packaging. It prints the digests of the source, plan,
snapshots, AAR, APK, JNI library, emulator and AVD configuration. Package signing uses
a fresh test key, so the APK digest differs between runs. The run passes only
with instrumentation code `-1` and `NOCTIUM_ANDROID_COLLECTION_PAGES_PASS`.
