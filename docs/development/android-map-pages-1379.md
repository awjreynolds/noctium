# Android authenticated Map pages, #1379

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

The packaged Android SDK exposes `LedgerSnapshot.fieldBoolMapPage` for
authenticated `Map<Field, Bool>` pages. It decodes decimal Field keys and
Boolean values and returns the native continuation offset.

The source-generated `AndroidCollectionPages.inspect` plan pins the `flags`
Map schema. The [fixture manifest](../../sdk/android/tests/collection-pages-fixture.json)
pins the SHA-256 digests of the source, the plan and every snapshot. These are
synthetic public snapshots. They do not establish chain provenance or a finalized
transaction.

## What the test checks

The Rust test `android_collection_snapshot_transitions` in
[collection_reads.rs](../../runtime/tests/collection_reads.rs) makes the two
overwrite snapshots again and compares their bytes with the packaged fixtures.

The [smoke test](../../sdk/android/tests/CollectionPagesSmoke.kt) reads an empty
Map, key 2 before and after its value changes from `true` to `false`, and the keys
`1`, `2` and `10` in numeric order across two pages.

An offset above the native limit must return status 5. A plan with a List layout for
`flags`, a changed snapshot digest, changed plan bytes and a changed target name or
profile name must each return status 1. Each refusal follows an accepted Map call.

## Replay

Use the [shared collection-page replay](android-list-pages-1378.md#replay-collection-pages).
One APK covers the List, Map and Set pages.
