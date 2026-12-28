# Native Lists

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

Noctium lowers Lists of scalars and checked ledger records directly to the pinned
ledger VM. A node is `Array[Cell(record), tail, Cell(length)]`. The empty value
is `Array[Null, Null, Cell(0u64)]`. Length uses the ledger's eight-byte u64 FAB
alignment. Record fields retain their declared order and storage types.
Bool and UInt fields take the bytes that Compact gives them.
[State layout](state-layout.md)
A `Native` field occupies one Field atom, a `Bytes32` field one 32-byte atom,
and a `JubjubPoint` field two Field atoms holding the checked x/y coordinates.

`tests/NativeList.lean` declares a standalone `list inbox : struct Memo {...}`
and a two-key `tree memos : Bytes32 => Bytes32 => List struct Memo {...}`.
For scalar Lists, declare `list values : Native` or
`tree memos : Bytes32 => List Bytes 128`. A scalar head binds one value
under the requested name. The native codec preserves the value's alignment.
A 128-byte element uses one Bytes128 atom and five transcript fields.

The source operations are:

- `reset path` initializes or clears a List. Parent maps need explicit creation.
- `length path as count` binds a UInt64 value.
- `isEmpty path as empty` binds a Bool from the ordered length read.
- `head path as memo` binds the checked record fields, such as `memo_x`.
- `headOrDefault path as (present, memo)` binds a Bool and the same record fields. An empty List returns `false` with typed defaults. Every present record returns `true`.
- `pushFront path := value` prepends a scalar. Use
  `pushFront path := fields(...)` for a named record. A List of `Coin` takes a coin
  the same way. See [Shielded coins](shielded-coins.md).
- `popFront path` replaces the selected List with its tail and leaves an empty List as it is.

Strict `head` rejects an empty List. `headOrDefault` reads the native length
and guards the head read with the nonempty result. Noctium binds both reads to
the ordered ledger state. An inactive statement returns `false` and typed
defaults without looking up its path. A missing active path still rejects.

`popFront` on an empty List changes nothing, as in Compact from 0.37.106 on. The
emitted instructions read the head and skip the step to the tail when the head
is `Null`. The pop still needs an existing List: an absent parent or Map key
rejects.

Two results come from [offline runs](../../runtime/tests/native_list.rs) only, not
from a node: an empty List keeps its state after `popFront`, and a strict `head`
of an empty List is refused with "head of empty List".

Each List effect emits one guarded native sequence. Each VM opcode retains its
own activity entry, with the same source guard across the sequence. An inactive operation skips
its path lookup and payload evaluation. Inactive head reads bind zero for
`Native` and `Bytes32` and the identity `(0, 1)` for `JubjubPoint`. An inactive
length read binds zero. Reads after writes use the ordered native
state prefix. Nested paths preserve other owners and spenders. A List permits
at most 13 map keys because prepend needs an additional native insertion level.
The three-slot node shape does not impose a three-element List limit.

Ledger Lists are public state. Ciphertext-shaped records still require explicit
field disclosure at writes. Storing encrypted fields does not by itself prove
correct encryption, key ownership, or a privacy policy. This storage layer
reuses the record schemas needed by the confidential-token memo workload.

The focused source/native example is `tests/NativeList.lean` plus
`runtime/tests/native_list.rs`. It covers prepend order, reads, removal, reset,
separate nested paths, inactive guards, exact storage alignment, empty pop
and rejection of malformed record payloads. The emitted program also checks
that an active pop through an absent nested path rejects.

Except for `popFront`, the recipes follow the pinned ledger's
[List fragments](https://github.com/midnightntwrk/midnight-ledger/blob/a2b30128ca4b660b73a068e29b56b48ede8c9a74/onchain-runtime/vendored/program_fragments.rs#L434-L527)
and [StateValue field encoding](https://github.com/midnightntwrk/midnight-ledger/blob/a2b30128ca4b660b73a068e29b56b48ede8c9a74/onchain-state/src/state.rs#L401-L435).
The compiler emits uncached native operations for pop.

[OptionalListHead.lean](../../tests/OptionalListHead.lean) checks the optional form on standalone and nested paths. [MixedLedgerRecord.lean](../../tests/MixedLedgerRecord.lean) uses the same memo shape in map cells and List nodes. `fields(...)` takes one typed expression per declared field. Reads bind names such as `memo_payload` and `memo_ephemeral` with their declared types.

[NativeScalarList.lean](../../tests/NativeScalarList.lean) and its
[native checker case](../../runtime/tests/native_scalar_list.rs) exercise
standalone Native and nested Bytes128 Lists. The
[Compact 0.38.0 oracle](../../tests/compact/native-scalar-list.mjs)
checks the corresponding empty, prepend, pop and reset transitions.

Compact 0.38.0 with its runtime 0.23.0 agrees with the Noctium source
interpreter and emitted ZKIR 3.2.1 case. An active pop of an empty root List or
Map entry changes nothing, and the next push and read work. An inactive pop
through an absent parent leaves the state unchanged. An active pop from a
populated List removes one item. [Compact case and state assertions](../../tests/compact/list-pop-front.mjs)

The pinned Ledger 9 `List_pop_front!` fragment still has the old form. It stores
`Null` for an empty root List or Map entry. Noctium does not emit it; a native
test records the difference. [Pinned fragment](https://github.com/midnightntwrk/midnight-ledger/blob/a2b30128ca4b660b73a068e29b56b48ede8c9a74/onchain-runtime/vendored/program_fragments.rs#L497) ·
[Native VM check](../../runtime/tests/native_scalar_list.rs)

The [selected Bytes128 List fixture](../../tests/SelectedListRecovery.lean)
starts with an empty List and a nonempty sibling under separate Bytes32
keys. One active call pops the empty List, resets it, then reads zero length and
an absent head. The sibling stays populated. A later push and read succeeds. A
separate call that only pops the empty List leaves the state as it was. A call
for a missing owner rejects. The [Compact oracle](../../tests/compact/selected-list-recovery.mjs)
uses pinned Compact 0.38.0 and Runtime 0.23.0. The
[native comparator](../../runtime/tests/selected_list_recovery.rs) checks the
fresh Ledger 9 / ZKIR 3.2.1 relation and rejects altered bound count and
optional-head presence reads.

```sh
mkdir -p build/experiments/selected-list-recovery/native
node tests/compact/selected-list-recovery.mjs "$COMPACTC" "$COMPACT_RUNTIME" \
  > build/experiments/selected-list-recovery/compact.json
lake env lean tests/SelectedListRecovery.lean
lake env lean --run NoctiumMain.lean compile tests/SelectedListRecovery.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/experiments/selected-list-recovery/native
NOCTIUM_SELECTED_LIST_RECOVERY_DIR="$PWD/build/experiments/selected-list-recovery/native" \
NOCTIUM_SELECTED_LIST_RECOVERY_COMPACT="$PWD/build/experiments/selected-list-recovery/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
    --test selected_list_recovery -- --ignored
```

The [pinned Compact `Maybe` oracle](../../tests/compact/ListHeadMaybe.compact)
and [runner](../../tests/compact/list-head-maybe.mjs) check `head()` on
`List<Uint<8>>`: an empty List returns `is_some = false, value = 0`, and a
List after pushing `37` returns `is_some = true, value = 37`. The runner
requires Compact 0.38.0 and `@midnightntwrk/compact-runtime-v2` 0.23.0, and
accepts their local paths as arguments:

```sh
node tests/compact/list-head-maybe.mjs <compactc-0.38.0> <compact-runtime-0.23.0>
```

[`NativeScalarListMaybe.lean`](../../tests/NativeScalarListMaybe.lean)
uses `headOrDefault values as (present, payload)` followed by
`returnMaybe head as (present, payload)`. The native checker accepted the
fresh 3.2.1 circuits for both cases and returned one structured value with
the Boolean tag first and the UInt8 payload second. An absent result carries
the canonical zero payload. [Native checker](../../runtime/tests/scalar_list_maybe.rs)

```sh
lake exe noctium compile tests/NativeScalarListMaybe.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/scalar-list-maybe
NOCTIUM_SCALAR_LIST_MAYBE_DIR="$PWD/build/scalar-list-maybe" \
  cargo test --locked --manifest-path runtime/Cargo.toml \
  --test scalar_list_maybe -- --ignored
```

[RecordListHeadMaybe.lean](../../tests/RecordListHeadMaybe.lean) uses the
same source form for a record with Native fields. The return keeps the
List element's nominal type and orders the tag before the record fields.
The paired fixture checks an empty List and a List seeded with `{17, 23}`.
[Compact runner](../../tests/compact/record-list-head-maybe.mjs) · [Native checker](../../runtime/tests/record_list_head_maybe.rs)

For fixed-width byte Lists, `returnMaybe` emits the Boolean tag followed
by the packed byte fields. The return view reconstructs the typed bytes
and supplies a zero-filled value for an absent head. The pinned Compact
and native checks match empty and populated heads at widths 1, 32 and 128.
Their return layouts use 2, 3 and 6 fields respectively. The native relation
rejects a changed byte field.
[Lean fixture](../../tests/FixedByteListMaybe.lean) ·
[Compact oracle](../../tests/compact/fixed-byte-list-maybe.mjs) ·
[Native checker](../../runtime/tests/fixed_byte_list_maybe.rs)

Root `JubjubScalar` and `JubjubPoint` List heads also support `returnMaybe`.
An absent head carries zero or the identity point `(0, 1)`. A present
head preserves its typed scalar or point. The native test pushes both
values, reads them in the same and a later call, and rejects substituting
the valid identity point for the stored point.
[Lean fixture](../../tests/JubjubListMaybe.lean) ·
[Native checker](../../runtime/tests/jubjub_list_maybe.rs)

Root `Secp256k1Scalar` List heads also return typed `Maybe` values. The absent
head keeps the canonical two-limb encoding of zero. A present head keeps both
foreign scalar limbs, and the native relation rejects a changed low limb.
[Lean fixture](../../tests/ForeignScalarListMaybe.lean) ·
[Native checker](../../runtime/tests/foreign_scalar_list_maybe.rs)

Foreign `Base`, `Scalar`, and `Point` List heads also return typed `Maybe`
values for secp256k1, secp256r1, and curve25519. Empty heads use typed zero or
the point identity. The grouped native check covers all nine kinds, exact
present values, absence after popping the sole value, and rejection of changed
encoded fields. Field roles use two lanes, secp points use five, and curve25519
points use four.
[Lean fixture](../../tests/ForeignListMaybe.lean) ·
[Native checker](../../runtime/tests/foreign_list_maybe.rs)

```sh
lake exe noctium compile tests/ForeignListMaybe.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/experiments/foreign-list-maybe
source .lake/noctium-dev.env && \
  NOCTIUM_FOREIGN_LIST_MAYBE_DIR="$PWD/build/experiments/foreign-list-maybe" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
    --test foreign_list_maybe -- --ignored
```

The Compact 0.38.0 probe compiles a `List<Secp256k1Scalar>` push control. The
matching `head(): Maybe<Secp256k1Scalar>` source triggers the pinned compiler's
`cannot-happen` assertion in `reduce-to-zkir.ss` at line 572. The probe runner
checks the compiler version and records this exact result.
[Compact source](../../tests/compact/ForeignScalarListMaybe.compact) ·
[Probe runner](../../tests/compact/foreign-scalar-list-maybe.mjs)

```sh
node tests/compact/foreign-scalar-list-maybe.mjs <compactc-0.38.0>
lake exe noctium compile tests/ForeignScalarListMaybe.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/experiments/foreign-scalar-list-maybe
source .lake/noctium-dev.env && \
  NOCTIUM_FOREIGN_SCALAR_LIST_MAYBE_DIR="$PWD/build/experiments/foreign-scalar-list-maybe" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
    --test foreign_scalar_list_maybe -- --ignored
```

## Opaque List heads

Root Lists accept `OpaqueString` and `OpaqueBytes`. The ledger stores each
payload as one FAB Compress atom. Use `headOrDefault` followed by
`returnMaybe` to return a Boolean tag and the exact typed value. An absent
head carries an empty string or byte array. An active pop of an
empty List changes nothing.

Private payloads require `disclose` before a public write.

The paired check exercises LIFO order, embedded NUL and zero bytes,
trailing-zero rejection, and altered public inputs and returns. The test
uses fresh ZKIR 3.2.1 and the native Ledger 9 checker.
[Lean fixture](../../tests/OpaqueLists.lean) ·
[Compact oracle](../../tests/compact/opaque-lists.mjs) ·
[Native checker](../../runtime/tests/opaque_lists.rs)

A `Bytes32` Map also accepts a `List OpaqueString` value. The paired
Compact and native fixture updates two owners and checks typed heads,
pop order, and exact sibling state. An active read of an absent Map key
rejects. The native relation also rejects a changed Compress field.
[Lean fixture](../../tests/NestedOpaqueLists.lean) ·
[Compact oracle](../../tests/compact/nested-opaque-lists.mjs) ·
[Native checker](../../runtime/tests/nested_opaque_lists.rs)

### Opaque strings below two Bytes32 parents

Declare `tree deepTexts : Bytes32 => Bytes32 => List OpaqueString` to
select a List by owner and group. The fixture initializes each group as
an empty List before writing. `headOrDefault` returns the typed Maybe
`{is_some: false, value: ""}` for a present empty List. A strict read of
a missing owner or group rejects.

The paired fixture uses owner `0x51` and groups `0x52` and `0x53`, each
byte repeated 32 times. The first group receives `A\0夜\0B` followed by
`deep-second`. The sibling receives `group-b`. After two pops the first
group returns to the canonical empty head and the sibling retains its
exact head. Noctium checks the raw UTF-8 FAB Compress atom and the ZKIR
relation for each stage. `\0` denotes an embedded NUL. Missing owner
`0x54` and missing group `0x55` both reject.

The C `listHead` snapshot getter checks the same two-parent path in each
tagged state. It returns null after clear and final pop, then the exact
`deep-second` and `A\0夜\0B` UTF-8 heads between them. Group `0x53` keeps
`group-b`. An absent owner, absent group, or 31-byte parent key returns
`INVALID_ARGUMENT` with a zero result token. The getter leaves every tagged
snapshot unchanged.

Replay against Compact 0.38.0 (`d542da7d7`) and Runtime 0.23.0. The
Compact reference uses the generated contract with `--skip-zk`. Both
replays include the one-parent case. The native run uses the in-process
ledger checker with the Ledger 9.1.0.1 / ZKIR 3.2.1 profile.

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/nested-opaque-lists.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
node tests/compact/nested-opaque-lists.mjs \
  "$COMPACTC" "$COMPACT_RUNTIME" > "$scratch/compact.json"
lake env lean --run NoctiumMain.lean compile tests/NestedOpaqueLists.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$scratch/native"
NOCTIUM_NESTED_OPAQUE_LISTS_DIR="$scratch/native" \
NOCTIUM_NESTED_OPAQUE_LISTS_COMPACT="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test nested_opaque_lists \
  nested_opaque_string_lists_match_compact_and_preserve_map_siblings -- --ignored --exact
```

### Opaque byte arrays below one Bytes32 parent

`tree byteArrays : Bytes32 => List OpaqueBytes` uses the scalar List
lowering. The paired fixture distinguishes `None` with an empty default
from `Some([])`. After initializing the owner List, it pushes `[]` and
then `[0x00, 0xff]`. After the first pop, the next head is the present
empty array. The second pop restores the absent head. The sibling retains
`[0x80, 0x00, 0xfe]` throughout, and reading through a missing owner rejects. Keys
repeat `0x11` for the owner, `0x22` for the sibling and `0x33` for the
missing owner, each 32 times.

The Compact 0.38.0 (`d542da7d7`) reference uses Runtime 0.23.0 and
`--skip-zk`. The native Ledger 9.1.0.1 / ZKIR 3.2.1 replay checks the
emitted relation, the exact FAB Compress payload and the sibling's
full List state. [Lean fixture](../../tests/NestedOpaqueBytesList.lean) ·
[Compact reference](../../tests/compact/nested-opaque-bytes-list.mjs) ·
[Native check](../../runtime/tests/opaque_lists.rs)

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/nested-opaque-bytes-list.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
node tests/compact/nested-opaque-bytes-list.mjs \
  "$COMPACTC" "$COMPACT_RUNTIME" > "$scratch/compact.json"
lake env lean --run NoctiumMain.lean compile tests/NestedOpaqueBytesList.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$scratch/native"
NOCTIUM_NESTED_OPAQUE_BYTES_LIST_DIR="$scratch/native" \
NOCTIUM_NESTED_OPAQUE_BYTES_LIST_COMPACT="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test opaque_lists \
  nested_opaque_bytes_list_distinguishes_absence_from_present_empty -- --ignored --exact
```

## Check emptiness for zero-width and nested record Lists

Root Lists accept one nested named record level with Native, Bool and
bounded UInt leaves. The UInt16 comparison retains the ordered layout
`memo_first`, `memo_active`, `tag`. The UInt16 is a two-byte atom and the Bool is a
one-byte atom.
An empty head has a typed zero default. After pushes of `(513, true, 17)` and `(65535, false, 23)`, the latter is the head.
Popping restores the former. Inputs above 65,535 reject.
[Lean fixture](../../tests/NestedRecordList.lean) ·
[Compact replay](../../tests/compact/nested-record-list.mjs) ·
[Native checker](../../runtime/tests/nested_record_list.rs)

The paired fixture compares an empty `List<Bytes<0>>` with a List containing
one zero-width item. It also compares empty and populated record Lists beneath
two Map keys. The active read through an absent parent rejects in Compact and
native preflight. A disabled guard skips the path and returns false.

All five Boolean results matched. Inspection preserved the 4,383 seeded bytes. The active missing path failed before submission. [Finalized receipt](list-isempty-localnet-receipt.json) [Lean fixture](../../tests/ListIsEmptyParity.lean) ·
[Compact oracle](../../tests/compact/list-isempty-parity.mjs)
