# Android authenticated Set pages, #1380

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

The packaged Android SDK exposes `LedgerSnapshot.bytes32SetPage` for
authenticated `Set<Bytes32>` snapshots. Each member is returned as 64
lowercase hexadecimal characters, without a prefix.

The source-generated `AndroidCollectionPages.inspect` plan binds the `members`
Set schema. The [fixture manifest](../../sdk/android/tests/collection-pages-fixture.json)
pins the SHA-256 digests of the source, the plan and every snapshot. These are
synthetic public snapshots. They do not establish chain provenance or a finalized
transaction.

## What the test checks

The Rust test `android_collection_snapshot_transitions` in
[collection_reads.rs](../../runtime/tests/collection_reads.rs) creates the
empty state, inserts members, repeats one insertion and removes it with native
ledger operations. It compares the results with the retained snapshots. The
manifest points the insertion and the repeated insertion to the same file.

The [smoke test](../../sdk/android/tests/CollectionPagesSmoke.kt) reads an empty Set,
the insertion page with `01` repeated 32 times and `04` repeated 32 times at
`nextOffset: 2`, the continuation with `09` repeated 32 times, the repeated insertion,
and the removal page with `01` and `09` repeated 32 times.

A changed snapshot digest, a truncated state with a recalculated digest, changed plan
bytes and a changed target name or profile name must each return status 1. Each refusal
follows an accepted Set call.

## Replay

Use the [shared collection-page replay](android-list-pages-1378.md#replay-collection-pages).
One APK covers the List, Map and Set pages.
