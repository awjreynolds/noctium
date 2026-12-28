# Native Counter storage and operations

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

Noctium Counter state uses the pinned ledger's `Cell(u64)` encoding. Its FAB
alignment is one eight-byte atom, as in an ordinary `UInt 64` cell. Source values read from counters retain the UInt64 range.

The source forms are `counter total`, `tree epochs : Bytes32 => Counter`, and
`tree epochs : Bytes32 => Bytes32 => Counter`. Existing `read ... as` binds the
value. `increment ... by amount` and `decrement ... by amount` accept a UInt16
expression or a numeric literal through the native u32 limit. A private amount
needs explicit disclosure, as in `increment total by disclose(amount)`.
`reset ...` writes zero. Missing parent maps require explicit
initialization. A reset initializes an absent counter leaf or replaces an
existing value. Contracts decide whether to expose reset to callers.

[`raise total to limit`](../../tests/CounterRaise.lean) stores the larger value.
[`lower total to limit`](../../tests/CounterLower.lean) stores the smaller value.
Both require an existing Counter and a public `UInt 64` limit. The circuit binds
the limit. The ledger compares the live counter with the limit at execution.
To submit across another update, fund and sign before the other update lands.
The client rejects a stale snapshot at funding.

`counterLessThan path against limit as below` binds a Bool from the native VM. The threshold has type `UInt 64`, and equality returns `false`. The same syntax works on a standalone Counter or a nested path. Under `when`, an inactive comparison returns `false` without reading the path or evaluating the threshold. Active comparisons require an existing Counter with the ledger's Bytes8 alignment. Disclose private values before using them in the path, threshold or public activity guard.

Increments and decrements use native `Idx(push_path)`, one `Addi` or `Subi`, then `Ins`. The
relation binds the evaluated amount in the immediate operand. Updates do not
bind the previous value as a circuit read unless the source requests a read.
The native VM rejects u64 overflow and underflow. A false guard skips path
lookup and amount evaluation.

`tests/NativeCounter.lean` and `runtime/tests/native_counter.rs` provide the
focused source/native example. It exercises standalone and nested counters,
reads after updates, reset, inactive guards, checked arithmetic and rejection
of field-aligned state supplied as a Counter. The fixture exposes test-only
update/reset entrypoints and establishes no token authorization policy.

[CounterAmounts.lean](../../tests/CounterAmounts.lean) and its
[native checker case](../../runtime/tests/counter_amounts.rs) exercise
expression amounts in both directions. The
[Compact 0.38.0 oracle](../../tests/compact/counter-amounts.mjs) checks
the same accepted amounts and state transitions with the pinned runtime.

Ledger 10 finalized a funded deployment with total 10, then accepted
increments of zero and three and a decrement of two. The final standalone
Counter held 11 and the nested Counter held 1. Preparation rejected a
reduction on an absent nested Counter and preserved the state token.
[Finalized receipt](native-counter-amounts-localnet-receipt.json)

Compile the fixture. Assemble authenticated `apply`,
`reduce` and `guarded` bundles and pass their manifest hashes keyed by entrypoint
name. Point `NOCTIUM_COUNTER_AMOUNTS_NODE` at the funded development node and
set `NOCTIUM_COUNTER_AMOUNTS_BUNDLES`, `NOCTIUM_COUNTER_AMOUNTS_MANIFESTS`, and
`NOCTIUM_COUNTER_AMOUNTS_PARAMETER_CACHE`. Run the focused test with
`--features localnet --lib counter_amounts_finalize_dynamic_updates_on_ledger -- --ignored --nocapture`.

The pinned recipes are
[Counter operations](https://github.com/midnightntwrk/midnight-ledger/blob/a2b30128ca4b660b73a068e29b56b48ede8c9a74/onchain-runtime/vendored/program_fragments.rs#L158-L217).
Counter uses eight-byte alignment in
[FAB alignments](https://github.com/midnightntwrk/midnight-ledger/blob/a2b30128ca4b660b73a068e29b56b48ede8c9a74/base-crypto/src/fab/alignments.rs#L73-L81).
## Read and reset conformance

The standalone and nested read and reset circuit methods match Compact
0.38.0. The native checker reads nonzero counters 3 and 1 without changing
state. It also checks reset to zero, creation of a missing child under an
existing parent, preservation of its sibling, and rejection of a missing
parent. [Lean source](../../tests/NativeCounter.lean) · [Compact oracle](../../tests/compact/native-counter.mjs) · [Native checker](../../runtime/tests/native_counter.rs)

Ledger 10 finalized the standalone read, the two reset operations and
the nested read. Both reads
preserved the exact finalized state. The nested read bound both zero values.
An active reset with a missing parent and a read of a missing leaf each
rejected during preparation and retained the admitted state token.
Generated host ledger getters have separate qualification.
[Funded receipt](native-counter-read-reset-localnet-receipt.json)

The focused `counter_snapshot_ffi` replay reads tagged state emitted by the
native `bump`, `reduce` and `resetCounters` source calls. It checks each call
with ZKIR 3.2.1, then compares the `total` and selected `epochs` Counter
getters with fresh Compact `NativeCounter.readCounters` and generated ledger
getters. The pinned decimal pairs are 3/1, 1/0 and 0/0. A changed trusted
state digest, missing owner, missing leaf or wrong key type returns no result
token. [Native replay](../../runtime/tests/counter_snapshot_ffi.rs) ·
[Compact snapshot oracle](../../runtime/tests/fixtures/native-counter-snapshot/compact-0.38.0.json)

Compile the source and pass the fresh output
to the focused native test:

```sh
lake env lean --run NoctiumMain.lean compile tests/NativeCounter.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/experiments/1839-native-counter
NOCTIUM_COUNTER_SNAPSHOT_SOURCE_DIR=build/experiments/1839-native-counter \
  cargo test --locked --manifest-path runtime/Cargo.toml \
  --test counter_snapshot_ffi
```

Compile the fixture with `--emit ledger`. Assemble
one authenticated bundle per exported operation under a single directory.
Pass the manifest digests as a JSON object keyed by operation name.
[Bundle assembly](portable-artifacts.md)

```sh
NOCTIUM_COUNTER_TRANSITIONS_BUNDLES=PATH_TO_BUNDLES \
NOCTIUM_COUNTER_TRANSITIONS_MANIFESTS=JSON_OF_MANIFEST_DIGESTS \
NOCTIUM_COUNTER_TRANSITIONS_PARAMETER_CACHE=PATH_TO_TRUSTED_PARAMETER_CACHE \
NOCTIUM_COUNTER_TRANSITIONS_NODE=http://127.0.0.1:29944 \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --features localnet \
  counter_reads_and_resets_finalize_on_ledger -- --ignored --nocapture
```

## Strict comparison conformance

The comparison uses the pinned `Counter_less_than` opcode sequence and sees updates earlier in the entrypoint. Compact 0.38.0 and the native checker agree for thresholds 299, 300, 301 and UInt64 maximum on standalone and nested counters. The native checker also tests equality against an actual UInt64-maximum counter and rejects malformed storage alignment. [Lean source](../../tests/CounterCompare.lean) · [Compact oracle](../../tests/compact/counter-compare.mjs) · [Native checker](../../runtime/tests/counter_compare.rs)

Ledger 10 finalized the standalone comparison, and the nested comparison after seeding its path. Both final counters held 300. The nested read left the finalized state bytes unchanged. An active call on the unseeded path rejected during preparation and preserved its admitted state token. [Funded receipt](native-counter-compare-localnet-receipt.json)

Compile the fixture with `--emit ledger`. Prepare the authenticated `inspect`, `seedNested` and `inspectNested` bundles under a single directory and pass their manifest digests as a JSON object keyed by entrypoint name. Run the test on the funded isolated development chain. [Bundle assembly](portable-artifacts.md)

```sh
NOCTIUM_COUNTER_COMPARE_BUNDLES=PATH_TO_BUNDLES \
NOCTIUM_COUNTER_COMPARE_MANIFESTS=JSON_OF_THREE_MANIFEST_DIGESTS \
NOCTIUM_COUNTER_COMPARE_PARAMETER_CACHE=PATH_TO_TRUSTED_PARAMETER_CACHE \
NOCTIUM_COUNTER_COMPARE_NODE=http://127.0.0.1:29944 \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --features localnet \
  counter_comparison_finalizes_on_ledger -- --ignored --nocapture
```

[Native-field memo Lists](native-lists.md) have a separate source/native example.

## NumberedSet

Declare a root collection with `numberedSet members : UInt 8`. The ledger stores
one array with the counter at index 0 and a map of keys to UInt64 numbers at
index 1. Both start empty or zero. See [NumberedMembers](../../tests/NumberedMembers.lean).

`insert members[x]` assigns the current number and advances by one only for a
new key. The ledger checks membership and reads the counter during execution.
Preparing an insert alone discloses the key without binding the current counter.
`insert members[x] keepingNumber` assigns the current number without advancing.
A duplicate keeps its first number in both forms.

Use `read members as next` for the counter and `read members[x] as assigned` for
a stored number. A missing lookup fails. Use `member members[x] as present`
before a conditional lookup. `size` and `isEmpty` describe the map.
`remove members[x]` leaves the counter unchanged. `reset members` clears both.
Every key must have the declared type. A key with a nominal type needs a cast.

The Counter forms above also work on members. After decrement, lower or
keepingNumber, multiple keys might share one number. Iterate by key. The
collection page API returns the usual map entries with decimal UInt64 values
and a next offset. Pass the field name and an empty key path.
