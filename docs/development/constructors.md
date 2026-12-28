# Constructors and sealed deployment cells

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

A contract may declare public constructor arguments and typed cell initializers:

```lean
sealed cell name : OpaqueString
sealed cell decimals : UInt 8
constructor(name_ : OpaqueString, decimals_ : UInt 8) where
  initialize name := name_
  initialize decimals := decimals_
end
```

The constructor builds fresh genesis state. Other state uses typed defaults,
including empty maps and Lists and zero Counters. A cell accepts at most one
initializer. Constructor parameters and cell types must match. Missing, extra,
out-of-range or incorrectly typed arguments reject.

`construct_state(plan, arguments)` evaluates the compiler-emitted constructor.
Deployment always starts from typed defaults. The CLI, assembly and SDKs pass
only constructor arguments in the deployment `state` map. Use `{"state":{}}`
when the contract omits the constructor. For the example above, pass
`{"state":{"name_":"Token","decimals_":"6"}}`. The two initializers say which
cells store those arguments. A storage snapshot belongs to `create_state`,
which requires one value per slot and does not deploy a contract.

## Run ordered constructor steps

[ConstructorLoops](../../tests/ConstructorLoops.lean) seeds a Map with squares,
calls a local ledger function and checks intermediate values before deployment.
A bounded range expands in order. Each iteration gets fresh local names.
Both branches count toward the 64 collection actions. Only the selected branch
runs. The compiler checks the body of an empty range too.

Initialize scalar Cells before reading them. Scalar initializers run before
the ordered actions, so the compiler refuses `initialize` of a scalar Cell that
a step above it reads. A later scalar List push, Counter increment or Map
insert sees the value from the read. An inactive read binds the default for
its result type without looking up a key. A missing key on an active read,
a Counter underflow or a false assertion
stops deployment. A constructor has no deployed address, events, checkpoint,
external contract calls, token minting or block time.

[ConstructorState](../../tests/ConstructorState.lean) compares the full Lean
deployment state with Rust state construction for both guard values. From
the repository root, run `lake build Noctium.Compiler Noctium.Testing`, then
`cd runtime && cargo test --locked --test constructor_state -- --ignored`.

[ConstructorMerkle](../../tests/ConstructorMerkle.lean) appends typed leaves,
fields and hashes to ordinary and historic root trees. Indexed writes advance
the cursor to the greater of the old cursor and one past the index. Each
historic insert records its root. Conditional tree inserts are unsupported.

## Sealed cells without an initializer

Initialize every sealed cell deliberately. A sealed cell without an initializer
keeps its typed default for the life of the contract, because no entrypoint can
change it. The compiler accepts this and gives no warning.

| Cell type | Default |
| --- | --- |
| Native, UInt | 0 |
| Bool | false |
| Bytes | Zero bytes at the declared width |
| OpaqueBytes | Empty bytes |
| OpaqueString | Empty string |
| JubjubScalar, Secp256k1 scalar | 0 |
| JubjubPoint | Identity point (0, 1) |
| Secp256k1 point | Identity point, encoded as zero bytes |
| Curve25519 point | Identity point |
| ContractRef | 32 zero bytes |
| Record | The default of each field |

If a contract omits the constructor, the compiler adds an empty one.
Every cell then takes its default. Deploy with no
arguments. Explicit state values are read as constructor arguments and reject
with `constructor argument schema mismatch`.

These defaults are part of `C-STATE-SEALED` in the
[support register](../compatibility/native-220.json). The register attributes
them to the Compact reference, lines 1561-1563 and 1752-1778. Those lines were
not checked for this page. The retained tests cover zero UInt, false Bool and
the empty OpaqueString. The other rows follow `scalar_zero` and
`default_record_value` in the runtime. A one-off ZKIR 3.2.1 run matched them,
with a flat Bool and UInt record. No retained test covers those rows.
[Lean fixture](../../tests/Initialization.lean) ·
[Native replay](../../runtime/tests/initialization.rs)

## Bind fixed-byte positions

A constructor alias pattern selects bytes from one checked argument.

```lean
constructor(source : Bytes 3 as [firstByte, _, lastByte]) where
  initialize first := firstByte
  initialize last := lastByte
end
```

The ABI retains a single `source : Bytes 3` argument. Each named position has
type `UInt 8`. A pattern requires one position per byte and a distinct name
for each binding. The pinned Compact case uses indexing and initializes the
same cells. [Lean fixture](../../tests/ConstructorBytePattern.lean) ·
[Compact fixture](../../tests/compact/ConstructorBytePattern.compact) ·
[Authenticated inspect bundle](portable-artifacts.md#fixed-byte-constructor-bundle)

## Bind a named record argument

Use the checked payload declaration to bind fields from one constructor
argument. A record pattern selects by name. A tuple pattern lists positions
in order, with `_` for an unused value.

```lean
constructor(seed : Payload seedWire as {
  position := {amount := seededAmount, enabled := seededEnabled},
  extras := [seededCount, _]
}) where
  initialize amount := seededAmount
  initialize enabled := seededEnabled
  initialize count := seededCount
end
```

Pass one `seed` argument in the same typed JSON encoding the runtime uses
for aggregate values. The record carries its declared identity and ordered
`position` and `extras` fields. The runtime checks the whole value, including
unused fields and tuple positions, before initializing any state. Each
selected field keeps its declared Native, Bool or bounded UInt type.
[Lean fixture](../../tests/NamedCompositeConstructor.lean) ·
[Compact replay](../../tests/compact/named-composite-constructor.mjs) ·
[Native replay](../../runtime/tests/named_composite_constructor.rs)

## Seed a flat Map

```lean
sealed map entries : Native => UInt 64
constructor(key : Native, value : UInt 64) where
  insert entries[disclose(key)] := disclose(value)
end
```

Flat Maps begin empty. A constructor applies typed inserts in source order.
Entry points and helpers read a sealed Map. Source validation rejects writes
to it, and the native checker rejects a prepared call that changes it.

The fixture compares a seeded Native/Field-to-UInt64 Map and an empty sealed
Map against Compact 0.38.0. Both preserve the Maps during a write to a
neighboring Cell. The native checker rejects a constructor insert aimed at
a scalar Cell and an entrypoint write aimed at the sealed Map. Point
`NOCTIUM_SEALED_MAP_CONSTRUCTOR_DIR` at fresh compiler output to
run the Rust case. Other Map layouts remain open.
[Lean fixture](../../tests/SealedMapConstructor.lean) ·
[Compact oracle](../../tests/compact/sealed-map-constructor.mjs) ·
[Native checker](../../runtime/tests/sealed_map_constructor.rs)

The funded read returned 42 for key 5 and preserved the adjacent empty Map. [Finalized receipt](sealed-map-localnet-receipt.json)

## Seed a Counter and a scalar List

```lean
sealed counter total
sealed list items : Native
constructor(amount : UInt 16, first : Native) where
  increment total by 70000
  increment total by amount
  pushFront items := first
  pushFront items := 42
end
```

Root Counters and scalar Lists start at zero and empty. Counter increments
take the existing native UInt32 immediate or a UInt16 source expression.
List pushes apply in source order. The constructor supports these actions on
ordinary and sealed state. Sealed slots allow reads, and entrypoints reject
writes to them.

With `amount = 5` and `first = 17`, the pinned Compact oracle and the native
checker agree on Counter 70005, List length 2 and head 42. The Compact
fixture splits the constant 70000 into two UInt16 increments. Noctium's
native `inspect` relation uses the K9 parameters.
[Lean fixture](../../tests/SealedRootCounterListConstructor.lean) ·
[Compact oracle](../../tests/compact/sealed-counter-list-constructor.mjs) ·
[Native checker](../../runtime/tests/sealed_counter_list_constructor.rs)

The deployed state matched the constructor output. Inspection preserved every byte. [Finalized receipt](sealed-counter-list-localnet-receipt.json)

## Seed a Set

```lean
sealed set registered : Native
sealed set emptySet : Native
constructor(key : Native) where
  insert registered[disclose(key)]
end
```

Root scalar Sets start empty and accept typed keys in constructors. Duplicate
inserts leave a single member. Sealed Sets allow membership and size reads and
reject entrypoint mutations. Ordinary Sets share the same constructor syntax.

The Lean artifact and Compact reference cover two inserts of key 17, a read
confirming size 1, and an adjacent empty sealed Set. The Compact reference also
checks an absent key. The native relation uses the K9 parameters.
[Lean fixture](../../tests/SealedRootSetConstructor.lean) ·
[Compact oracle](../../tests/compact/sealed-set-constructor.mjs) ·
[Native checker](../../runtime/tests/sealed_set_constructor.rs)

Inspection left the deployed Set unchanged. [Finalized receipt](sealed-set-localnet-receipt.json)

## Guard a Set insert

```lean
constructor(owner : Bytes32, enabled : Bool) where
  when enabled insert privileged[owner]
end
```

The constructor checks the guard as Bool and the key against the root Set's
declared type. The native runtime evaluates the guard first. False skips
the key expression and leaves the Set unchanged. True inserts the owner.
An ordinary insert emits the same plan as before.
[Lean fixture](../../tests/GuardedConstructorSet.lean) · [Compact comparison](../../tests/compact/guarded-constructor-set.mjs)

## Initialize named records

```lean
constructor(owner : Bytes32, amount : RecordAmount, count : RecordCount, active : Bool) where
  initialize position := fields(disclose(amount), disclose(count), disclose(active))
  insert positions[disclose(owner)] := fields(cast(RecordAmount, 0), disclose(count), false)
  insert positions[disclose(owner)] := fields(disclose(amount), disclose(count), disclose(active))
end
```

This initializes a root record Cell and inserts into a root Bytes32-keyed
record Map. Field order and nominal types follow the declared schema.
Actions run in source order, so the second insert overwrites the first.
The compiler rejects substituting another alias or a raw UInt for a nominal
field. [Lean fixture](../../tests/RecordConstructor.lean) · [Compact 0.38.0 comparison](../../tests/compact/nominal-uint.mjs)

The native constructor and the pinned Compact fixture agree on the selected
fields. The Cell and Map both returned amount 19, count 7 and an active flag. The read preserved the state. [Finalized receipt](record-constructor-localnet-receipt.json)

Use `when enabled insert positions[key] := fields(...)` for a guarded record
Map insertion. The constructor evaluates the Bool guard before the key and
payload expressions. With a false guard the prior record survives. The pinned
Compact case and native readback agree for both guard values.
[Guarded record fixture](../../tests/RecordConstructor.lean) · [Compact comparison](../../tests/compact/record-constructor.mjs)

## Seal a record Cell

Declare `sealed cell position : struct Position { ... }` and initialize the
declared fields once with `initialize position := fields(...)`. Entrypoints
read the typed fields using the ordinary record Cell syntax. The compiler
rejects an entrypoint write to the sealed record. The native checker also
rejects an Impact plan that writes the sealed slot.
[Lean fixture](../../tests/SealedRecordCell.lean) · [Compact comparison](../../tests/compact/sealed-record-cell.mjs) · [Native replay](../../runtime/tests/record_constructor.rs)

The nested Bytes40 case initializes a sealed record Cell with 35 nonzero
bytes followed by five zero bytes, a Native marker, and a UInt64 maximum.
Compact 0.38.0 and the native checker read back the exact fields. The
neighboring `touch` entrypoint writes 37 to an ordinary Cell while the sealed
record's serialized bytes stay identical. Lean and Compact reject a direct
write to the record, and the native runtime rejects a forged write plan.
The finalized call changed the neighboring Cell to 37 and preserved the sealed bytes. [Finalized receipt](sealed-nested-bytes40-localnet-receipt.json)
[Lean fixture](../../tests/SealedNestedBytes40Cell.lean) · [Compact comparison](../../tests/compact/sealed-nested-bytes40-cell.mjs) · [Native replay](../../runtime/tests/sealed_nested_bytes40.rs) · [Funded test](../../runtime/tests/sealed_nested_bytes40_localnet.rs)

## Initialize a nested record Cell

A root record Cell accepts a named struct one level deep with Native, Bool,
bounded UInt and fixed Bytes fields. Use `initialize position := fields(...)` and
`write position := fields(...)` in declaration order. Reading a nested field
binds its path with underscores. For example, `read position as observed`
binds `observed_details_count` for `position.details.count`. The emitted schema
retains the inner record identity.

The matched Compact and native case reads both the original and replaced
record. The native checker rejects an out-of-range UInt16 and a changed
operation schema. The source also enforces sealing for the nested layout.
[Lean fixture](../../tests/NestedRecordCell.lean) · [Compact replay](../../tests/compact/nested-record-cell.mjs) · [Native replay](../../runtime/tests/record_constructor.rs)

The Bytes40 fixture uses one typed `payload : Bytes 40` field inside the nested
record. The circuit packs it into two Native chunks. Constructor defaults,
readback after a write and reset preserve the declared width. The paired case
checks five trailing zero bytes and rejects a 39-byte input. The native check
also rejects a changed packed write input.
[Lean fixture](../../tests/NestedFixedBytesRecordCell.lean) · [Compact replay](../../tests/compact/nested-fixed-bytes-record-cell.mjs) · [Native replay](../../runtime/tests/record_constructor.rs)

The same writable nested Cell finalized a deployment, write, read-only inspect,
and reset on the isolated Ledger 10 development node on 2026-12-26. The typed 40-byte payload
kept its five trailing zeros and the sibling marker and counter matched the
checked native state after each call. Inspect preserved the exact written state
bytes. Reset restored the deployment state bytes. The test rejected a 39-byte
payload and a changed packed public input before submission. This fixture uses
synthetic host inputs, the public contract preparation and call client path, and
one dedicated contract. It does not exercise a witness-control sidecar or private
state providers. [Funded test](../../runtime/tests/nested_fixed_bytes_cell_localnet.rs) · [Receipt](nested-fixed-bytes40-cell-localnet-receipt.json)

## Initialize an opaque string

OpaqueString is deployment/host data, outside circuit `Ty`. Its cell contains one
raw UTF-8 FAB atom with Compress alignment. The codec preserves embedded U+0000
and rejects trailing U+0000 before constructing state. Ledger serialization
otherwise normalizes the atom and trims that trailing byte. Native compression
uses the exact UTF-8 byte count. `decode_opaque_string` checks Compress alignment,
the byte limit, FAB normal form and UTF-8. The pinned reference exercises the
same text in a Compact constructor and Map. [Reference runner](../../tests/compact/opaque-string-cases.mjs)

Run the reference with absolute paths for Compact 0.38.0 (`COMPACTC`)
and `@midnightntwrk/compact-runtime-v2` 0.23.0 (`COMPACT_RUNTIME`).

```sh
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
"$COMPACTC" --version | grep -E '^0\.38\.0 \(d542da7d7'
test "$(node -p 'require(process.argv[1]).version' "$COMPACT_RUNTIME/package.json")" = '0.23.0'
"$COMPACTC" --feature-ledger-10 --skip-zk tests/compact/OpaqueStringCases.compact "$scratch/compact"
mkdir -p "$scratch/node_modules/@midnightntwrk"
ln -s "$COMPACT_RUNTIME" "$scratch/node_modules/@midnightntwrk/compact-runtime-v2"
cp tests/compact/opaque-string-cases.mjs "$scratch/opaque-string-cases.mjs"
node "$scratch/opaque-string-cases.mjs"
```

The compiler rejects entrypoint writes to sealed cells, including inactive
writes. The runtime rejects a prepared call which changes a sealed cell. Bundle
validation binds the constructor descriptor and sealed state schema to compiler
metadata. The ledger VM has no separate sealed-cell permission type.

Constructors execute off chain. This feature does not prove constructor
execution on the ledger. Deployment assurance must bind the source artifact,
constructor arguments and actual genesis state. Private witness callbacks and
arbitrary initialization effects remain open.

`tests/ConstructorMetadata.lean` and `runtime/tests/constructor_metadata.rs`
cover initialized metadata, UTF-8 with a trailing zero byte, immutable metadata,
argument rejection and a forged-plan mutation. Broader initialization and
state-preservation proofs remain separate work. The focused native case passed
in under 0.01 seconds.
