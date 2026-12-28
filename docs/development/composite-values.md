# Checked composite values and native qualification

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin and C/C++ hosts are paused until after 1.0.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.
Steps that run a ZKIR 3.2 tool or checker do not accept current output.

`Noctium.Types.Values` consumes the `CheckedLayout` result from composite type compilation. `CompiledType` stores the exact compiler-result equality and canonical type fingerprint. Construction checks nominal identity, field order, scalar bounds and fixed lengths. `TypedValue` stores its successful flattening equality. `unflattenChecked` reconstructs a value and records equality with the supplied canonical leaves. Projection and decomposition compile the selected logical type again, preserving nominal identities.

`ValueExpressions` validates aggregate literal and scalar-expression construction. Its native witness view uses the same checked layout to emit scalar constraints, enum tag constraints and zero-padding constraints. Enum payload constraints apply under the selected variant. A Bool payload uses a UInt1 cast of `select(active, payload, 0)`. A Bool cast would test truthiness and would accept an invalid value such as 2. A Native payload in another variant retains its full field range.

`NativeExpression` is raw backend IR. Its proof certifies the leaf count, not canonicality of caller-supplied constraints. Callers must regenerate constraints with `checkNativeExpression` before lowering. Dynamic selection rechecks its parent leaves and preserves supplied constraints as additional obligations in their original order. Earlier index bounds therefore persist through chained selections, including values with zero leaves. Future source integration must preserve this boundary.

Dynamic fixed-vector selection emits a UInt constraint on the Native index with maximum `length - 1`. Empty vectors reject selection. The bound persists when the selected element has zero leaves. Component origins, index origins and control origins occupy separate fields. Enum projections also retain tag origins. These fields supply bookkeeping for DF-01. They do not authorize disclosure or enable aggregate source syntax.

## Bind fields and positions in a readable circuit

```lean
let {measures := [measured, _], reading := {count := amount}} := witness load(seed)
```

The statement evaluates the witness once. It binds `measured` to the first
tuple item and `amount` to the nested record's `count`. Named record patterns
allow aliases and omitted fields. Positional patterns match the full tuple,
fixed vector or byte length. `_` skips one position. Private values still
require explicit disclosure at public sinks. [Source fixture](../../tests/ReadableBindPatterns.lean)

Readable inputs also accept a pattern after `as`.

```lean
public packet : Payload packetWire as {
  measures := [measured, _], reading := {count := amount, active := enabled}
}
```

The ABI receives one `packet` input using `packetWire`. The pattern creates
local aliases from the decoded value. Aliases of a `private` input retain
its private origin.

## WireV1 and host checks

The Noctium wire is `noctium:aggregate:value:v1:`, a u32 little-endian descriptor length, the full canonical type descriptor, a u32 little-endian leaf count, then one fixed 32-byte little-endian canonical Native field per leaf. This format is distinct from ZKIR's minimal-length immediate strings and ledger proof-preimage SCALE encoding. The native fixture converts the same leaves into the upstream relation preimage.

The Rust codec accepts compiler schema JSON, recomputes the canonical descriptor and all layout counts, checks repeated nominal definitions for consistency, and validates each logical value against the layout. Iterative parsing and traversal preserve the checked limits, including retained children under zero-length vectors. Schema, logical JSON and wire inputs each have a 1 MiB transport limit. C ABI output buffers have owned tokens with copy and free operations.

Explicit aggregate casts support equal-shape tuple/vector widening. UInt leaves widen to larger inclusive bounds or Native. Bool, byte lengths and nominal struct/enum layouts remain exact. The host validates the source value before rebuilding the target value from its canonical leaves, under the existing allocation budget. Private leaf and control origins survive the conversion. Implicit runtime argument and return checks still require exact aggregate tokens. Lean emits the required casts at typed source boundaries. See [iteration](iteration.md) for the source/native example.

A readable conditional between a fixed vector and a tuple of equal length selects the wider arm type when every corresponding field fits. A vector of two `UInt 8` values and a tuple of `UInt 8` and `UInt 16` produce a tuple with those distinct field bounds. The compiler evaluates the selected arm once, projects and widens its checked fields, then constructs the result. [Lean fixture](../../tests/MixedSequenceJoin.lean) · [Compact comparison](../../tests/compact/mixed-sequence-join.mjs)

`runtime/tests/fixtures/aggregates` contains synthetic public fixtures emitted by `tests/CompositeValues.lean`. The canonical encoding is 543 bytes with SHA-256 `5c78e24dca26d0d5611b64b1589da13728aaf1a5450b42ec750a551d6bd8d440`. The current Lean fixture and one focused Rust exact-wire roundtrip check agree. Verify the fixture bytes with `xxd -r -p runtime/tests/fixtures/aggregates/wire.hex | shasum -a 256`. Cases include malformed descriptors, inconsistent nominal definitions, changed fingerprints, noncanonical scalars, invalid tags, nonzero padding, stale tokens, the 16,384-node retained-layout boundary and the 1 MiB transport boundary.

## Native relation evidence

`Noctium.Backend.AggregateFixture` calls the existing `Zkir.lowerCircuit` producer. The fixture includes a tuple, nominal struct, fixed vector, enum, bytes, unit and a zero-length vector. Private witness leaves and a private index feed the relation. Public expected leaves are asserted equal to the computed leaves. Outputs use explicit disclosure. The existing producer binds the public expected sequence and disclosed result sequence through Impact.

The ZKIR 4.0.0-rc.2 checker passed 14 raw-witness cases. Three valid cases cover the nested value, a full-width Native enum payload and an empty enum variant. Eleven rejecting cases cover changed public leaves, changed bound outputs, invalid enum tags, active Bool/UInt violations, nonzero padding, index bounds, incorrect selection and scalar/byte bounds. The checker bypasses the Lean evaluator.

The relation uses k=9 with ZKIR 4.0.0-rc.2. The checker result qualifies the typed backend's standalone relation. Ledger acceptance, component disclosure analysis and aggregate source routes belong to later work.

## Reproduce

With the pinned toolchains and existing proof service. `OTHER.verifier` is the verifier key of any
other circuit. The program fails unless the service refuses it:

```sh
lake build Noctium.Backend.AggregateFixture Noctium.Types.ValueSchema Noctium.Types.ValueViews
lake env lean tests/CompositeValues.lean
lake env lean --run tests/CompositeValues.lean /private/tmp/noctium-aggregate-codec
lake env lean --run Noctium/Backend/AggregateFixture.lean /private/tmp/noctium-aggregate-native
node tests/composite-values/qualify.mjs /private/tmp/noctium-aggregate-native check
zkir-v4 compile /private/tmp/noctium-aggregate-native/aggregate.zkir /private/tmp/noctium-aggregate-native/aggregate.prover /private/tmp/noctium-aggregate-native/aggregate.verifier
node tests/composite-values/qualify.mjs /private/tmp/noctium-aggregate-native prove OTHER.verifier
```

Run the Rust gate from `runtime`:

```sh
RUSTUP_HOME=/private/tmp/noctium-rustup CARGO_HOME=/private/tmp/noctium-cargo CARGO_TARGET_DIR="$PWD/target" /private/tmp/noctium-cargo/bin/cargo +1.100.0 test --test aggregates
```

Build the host library with the same environment and `cargo +1.100.0 build`, then run the C++ gate from the repository root:

```sh
/usr/bin/clang++ -std=c++17 runtime/tests/aggregate_cpp_smoke.cpp -Iruntime/include -Lruntime/target/debug -lnoctium_runtime -Wl,-rpath,"$PWD/runtime/target/debug" -o /private/tmp/noctium-aggregate-cpp-smoke
/private/tmp/noctium-aggregate-cpp-smoke runtime/tests/fixtures/aggregates/schema.json runtime/tests/fixtures/aggregates/value.json runtime/tests/fixtures/aggregates/wire.hex
```

## Construct a record in a readable circuit

Use a checked codec from the circuit's `using` clause to construct a nominal record.

```lean
let constructed := record(Payload readingWire, {
  active := enabled, count := amount, reading := measure
})
```

Supply each declared field once. Initializers execute once in the order you
write them, as in Compact 0.38.0. The record keeps the codec's field order.
The result carries the codec's nominal type. Private components still require
explicit disclosure at public sinks. [Source fixture](../../tests/ReadableRecordConstruction.lean)

Use a leading spread to inherit fields from a record of the same nominal type.

```lean
let updated := record(Payload readingWire, {..previous, active := enabled})
```

The base evaluates once, even when every field has an override. Overrides
evaluate afterward in the order you write them. Inherited fields keep their disclosure
requirements. Replaced fields take the origins of their new values. The pinned
Compact 0.38.0 comparison checks the returned value and provider call order.
[Compact comparison](../../tests/compact/readable-record-construction.mjs)

## Construct a tuple in a readable circuit

```lean
let header := tuple(seed, ..pair)
let octets := tuple(..vector, ..bytes)
let result := tuple(header, octets, ..witness acknowledge(seed))
```

A direct expression adds one element. A spread adds the top-level elements of
a tuple or fixed vector, or adds one UInt8 per fixed byte. `tuple()` is an
empty sequence. Spreading a Unit result adds no element and still evaluates
the expression. Arguments evaluate once, from left to right. Nested values
keep their checked layout and their disclosure requirements.

The pinned Compact fixture and native check cover the nested result, byte
values, and callback order, including the Unit callback.
[Source fixture](../../tests/ReadableRecordConstruction.lean) · [Compact comparison](../../tests/compact/readable-record-construction.mjs)

## Construct a fixed vector

```lean
let inferred := vector(uint(5), ..values)
let widened := vector(Payload wideVectorWire, [uint(5), ..values])
```

The first form infers the length and common element type. The second uses a
fixed vector codec from the circuit's `using` clause. It checks the declared
length and permits compatible widening. Use a codec to construct an empty
vector, since an empty input supplies no element type. A spread's source still
runs once when it contributes zero elements.

The paired case compares inferred UInt8 elements, a declared UInt16 vector,
and an empty vector against pinned Compact and the native checker.
[Source fixture](../../tests/ReadableRecordConstruction.lean) · [Compact comparison](../../tests/compact/readable-record-construction.mjs)

## Slice a checked sequence

`slice(value, start, stop)` takes literal bounds with an exclusive stop. The
compiler requires `0 ≤ start ≤ stop ≤ length`. A tuple slice retains the selected
element types. A vector slice retains its element type and uses the new length.
Fixed Bytes slices use the existing byte operations.

The source expression runs once, even when both bounds are equal. The result
keeps the privacy origins of the selected elements. The paired Compact and
native fixture covers an end-aligned tuple, vector and byte slice, plus an
empty tuple slice whose witness still runs.
[Source fixture](../../tests/ReadableRecordConstruction.lean) · [Compact comparison](../../tests/compact/readable-record-construction.mjs)

## Compare checked aggregates

In a readable circuit, `eq(left, right)` compares values with compatible
checked layouts. Records and enums keep their nominal identities. Tuple arity,
vector length and fixed byte lengths must match. Compatible unsigned leaves
in tuples and vectors widen to a common type for comparison. Each input keeps
its declared range constraints. The result retains the privacy origins of both
operands.

The nested fixture checks equal inputs and nine independent changes against
Compact 0.36.1 and the native relation. It covers an inner record, a tuple
containing a vector, fixed bytes and a fieldless enum.
[Lean fixture](../../tests/NestedAggregateEquality.lean) · [Native check](../../runtime/tests/nested_aggregate_equality.rs) · [Compact fixture](../../tests/compact/nested-aggregate-equality.mjs)

The flat-record fixture retains its scalar leaf and Lean replay checks.
[Flat-record fixture](../../tests/NominalRecordEquality.lean)

The mixed-width fixture compares UInt8 and UInt16 fields in tuples and vectors
against Compact 0.36.1. The native cases check equal and unequal values and reject
a value outside the narrow input's declared bound.
[Lean fixture](../../tests/StructuralEqualityWidening.lean) · [Native check](../../runtime/tests/structural_equality_widening.rs) · [Compact fixture](../../tests/compact/structural-equality-widening.mjs)

## Use named fieldless enum members

Use a checked enum codec from the circuit's `using` clause.

```lean
let contractKind := enumMember(recipientWire, Contract)
output isContract : Bool := eq(choice, contractKind)
```

The member carries the codec's nominal type. Equality requires two values of
the same fieldless enum. The declaration order determines the member ordinal.
Use `enumTag` to return that ordinal as Native. A comparison retains the
privacy origins of both operands.
[Lean fixture](../../tests/NamedEnumMembers.lean) · [Native check](../../runtime/tests/named_enum_members.rs) · [Compact fixture](../../tests/compact/named-enum-members.mjs)
