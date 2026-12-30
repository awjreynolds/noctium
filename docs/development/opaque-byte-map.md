# Opaque Map values

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.
Steps that run a ZKIR 3.2 tool or checker do not accept current output.

Use `OpaqueBytes` for variable-length byte payloads stored as public Map values.
The selected route uses `Bytes32` keys and an opaque byte leaf. The native host
accepts `{"kind":"opaqueBytes","values":[0,1,255]}` as a payload and returns the
original bytes on read. Public ledger state stores an encoded Compress atom.
The circuit binds its field projection, and the Cell read decodes the logical bytes.
[Lean fixture](../../tests/OpaqueByteMap.lean)

FAB stores one `Compress` atom. An empty payload projects to zero. A nonempty
payload appends a `1` terminator before the length-bound transient commitment.
Noctium limits a cell to 32768 serialized bytes, the bound of the pinned Ledger. Three
length bytes, one alignment byte and the terminator leave 32763 logical bytes.
A longer payload is refused before any state or call is built. The compiler
marks these value plans `suffix-01-v1`.
[Binary keys](shielded-coins.md) use `compact-key-v1` and reject a trailing zero.
The runtime
rejects older plans and states without the codec marker before decoding.
[Pinned Compact reference](../../tests/compact/opaque-bytes.mjs)

The [opaque-cell receipt](opaque-cells-localnet-receipt.json) names a runtime revision with `suffix-01-v1`. Check the codec and target of each comparison separately.

### Other opaque values

Use `OpaqueString` as a public value in a root `Bytes32` Map. The native host
accepts and returns `{"kind":"opaqueString","value":"é\u0000λ"}`. Storage
preserves the exact UTF-8 bytes, including an embedded NUL, and binds the same
single `Compress` field in the circuit. Empty strings are valid. The codec
rejects a trailing NUL, malformed UTF-8 in stored state, and opaque byte
payloads presented to a string entrypoint. The string limit is 32764 bytes of
UTF-8, also for a private text that is never stored. The fields of a record key
share one limit of 32768 serialized bytes.
[Lean fixture](../../tests/OpaqueStringMap.lean) · [Native check](../../runtime/tests/opaque_string_map.rs) · [Compact reference](../../tests/compact/opaque-string-cases.mjs)

Mutable root Cells accept both types through `cell text : OpaqueString` or
`cell bytes : OpaqueBytes`. The empty value initializes each Cell. A write
stores the encoded public byte payload and binds its Compress projection. A read
binds one field and returns the original value. The native query-context check
matched Compact for the empty, embedded-NUL string and binary payload cases
under the earlier raw-byte codec. The binary comparison is historical.
Altering a bound input or output makes the relation check fail.
[Lean fixture](../../tests/OpaqueCells.lean) · [Native check](../../runtime/tests/opaque_cells.rs) · [Compact fixture](../../tests/compact/OpaqueCells.compact)

A typed witness may supply an `OpaqueString`. The example explicitly
discloses the provider result before writing a public root Cell. Pinned
Compact and native Ledger 9 execution preserve the same UTF-8 bytes,
including interior NULs. The host rejects a byte-array reply and a
trailing NUL. The native checker rejects a changed public Compress field.
[Lean fixture](../../tests/OpaqueWitnessDisclosure.lean) ·
[Native check](../../runtime/tests/opaque_witness_disclosure.rs) ·
[Compact comparison](../../tests/compact/opaque-witness-disclosure.mjs)

### OpaqueBytes witness release

[The witness example](../../contracts/OpaqueByteWitnessCell.lean) calls one typed provider
with a public UInt8 case identifier. On every successful publish, the explicit
disclosure releases the entire payload and length to the public Cell.
The [source policy](../../proofs/OpaqueByteWitnessDisclosure.lean) observes the case,
outputs and Cell. Failed calls produce no observation in this model. Provider
traffic, error details, timing, fees and proof metadata lie outside its scope.
The two-run theorem compares calls with equal case identifiers and releases.

The [native proof](../../proofs/OpaqueByteWitnessNative.lean) checks both
entrypoints and both standalone circuits. The host must supply the typed
reply, store its encoded atom and provide the pinned Compress projection.
Readback strips the terminator, returning the exact logical bytes. The proof
states the encoded atom bound and assumes the selected Compress oracle result.
The [offline test](../../runtime/tests/opaque_byte_witness_cell.rs) compares
the encoded state, logical readback and projection. It generates and verifies a publish
proof and a read proof for each of `[]` and `[0, 255, 0]`. Each proof fails
with a changed public projection.

The [Cell preservation proof](../../proofs/OpaqueByteCellPreservation.lean)
relates a typed source Cell to its native field slot. Given the same
`RawBinding` as the witness proof, a write updates the selected slot and
preserves the relation. A read recovers the source bytes and checks the
native field projection. The proof requires a slot index below the field
modulus. The model takes the compressor as an input. The fixture's numerical
projections are synthetic. Native replay checks the real compressor separately.

The [round trip](../../proofs/OpaqueByteCellRoundtrip.lean) links that
slot to the full encoded atom in the checked witness program. Given
compressor bindings for the old and new bytes, writing then reading
recovers the new bytes and the same field projection in both models.
The theorem is conditional on those bindings. The two native fixtures
exercise the actual encoding and compressor for the named payloads.

For the #1602 acceptance run, set `NOCTIUM_OPAQUE_BYTE_WITNESS_SRS_DIR`
to a directory containing the official `bls_midnight_2p9`. Run from the
repository root with Python 3.11 or later and the pinned Lean and Rust tools.

```sh
bash scripts/proofs/replay-opaque-byte-witness.sh --require-native
```

The [four policy statements](../../proofs/OpaqueByteWitnessPolicy.lean)
cover authorized publication, equal release in two runs, the decoded
transcripts and the ordinary Cell write/read relation. An independent
export with Lean 4.35.0 and lean4export 3.1.0 produced model SHA-256
`5368f27bfd057b1cf2d08acd82c476decd6ee80c8989afabcc1cdc275c56b244`.
The model contains none of the four candidate theorem roots.

- The two native theorems hold for contexts with compactBinaryKeys = false. No statement is made for true.
- They assume accepted schema 2 plans, checked files and a given canonical old state. The schema check covers the shape of the constructor. No theorem runs it or proves the initial state.
- The observation leaves out the call-effect lists, which each run now clears.

The [kernel audit](../../scripts/proofs/AuditOpaqueByteWitness.lean)
replays declaration data in an empty environment. Each theorem must match
its own statement and differ from the other three. The report includes
the propositions, axiom dependencies, both export hashes and compiler
artifact pins. The separate Rust check requires the exact K9 test to run.
Without the flag and parameter directory the command skips native proving.

To inspect a new model, use `--export-model NEW_FILE`. This mode produces
only a candidate model. Review the definitions and dependency closure
before changing the trusted digest.

The requested `[0, 255, 0]` success in [#1602](https://github.com/awjreynolds/noctium/issues/1602)
now uses the canonical atom `[0, 255, 0, 1]`. The source publish and read proofs,
native checker, and offline publish and read proofs accept the raw logical
payload. Wrong kinds, unauthorized writes, malformed atoms and changed public
bindings reject. Old opaque plan and state bytes are not migrated.

### Finalized witness Cell

The [Rust test](../../runtime/src/localnet/opaque_byte_witness_cell_test.rs)
starts with `[42]`, publishes empty bytes and then `[0, 255, 0]`, and reads the
Cell after each publication. It checks four proofs, both public projections and
the exact encoded Cells. After each call the finalized Node state must match the
receipt, and each read must preserve the state bytes before it.

On 26 December 2026, the local Ledger 10 run finalized deployment at
block 5, two publications at blocks 8 and 14, and two reads at blocks 11
and 17. All four proofs verified. Each read preserved the preceding
publication’s state digest.

`python3 scripts/run-native-checks.py --group localnet` runs the offline test
with a fresh compilation. `bash scripts/proofs/replay-opaque-byte-cell-local.sh`
runs it with the local ZKIR toolchain manifest and verified parameter cache.
Its explicit `--funded` option submits five synthetic transactions to a
development node at `127.0.0.1:29944`. Run one funded test at a time.

### Deployed root Cells

Ledger 10 deployed both empty Cells on localnet. The store
finalized with the exact UTF-8 string and bytes. The
proof-bound reads finalized and preserved the full
state bytes. The store circuit used K9 and 28 rows. Each read used K9
and 23 rows. [Finalized receipts](opaque-cells-localnet-receipt.json)

Use `when enabled reset text` or `when enabled reset bytes` to clear a
mutable root Cell. The active write stores a canonical empty Compress atom.
The inactive call preserves the existing value. The fixture reads both
Cells in the same call and binds both opaque returns to the proof. Compact
0.38.0 and the native checker agree on both guard outcomes.

On Ledger 10, the inactive call preserved the seeded
state bytes. The active call restored the exact deployed empty
state. The clear relation used K9 and 71 rows.
[Lean fixture](../../tests/OpaqueCellReset.lean) ·
[Compact oracle](../../tests/compact/opaque-cell-reset.mjs) ·
[Finalized receipts](opaque-cell-reset-localnet-receipt.json)

```sh
lake exe noctium compile tests/OpaqueByteMap.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/opaque-byte-map
NOCTIUM_OPAQUE_MAP_DIR="$PWD/build/opaque-byte-map" \
  cargo test --locked --manifest-path runtime/Cargo.toml --test opaque_byte_map \
  opaque_bytes_map_round_trips_and_binds_one_compress_field -- --ignored --exact
```

The byte Map check uses fresh Lean plans and relations for an empty and a
nonempty payload. For the string Map check, use a fresh output directory.
[Native check](../../runtime/tests/opaque_byte_map.rs)

```sh
artifacts=$(mktemp -d)
trap 'rm -rf "$artifacts"' EXIT
lake exe noctium compile tests/OpaqueStringMap.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$artifacts"
NOCTIUM_OPAQUE_STRING_MAP_DIR="$artifacts" \
  cargo test --locked --manifest-path runtime/Cargo.toml --test opaque_string_map \
  opaque_string_map_round_trips_canonical_utf8 -- --ignored --exact
```

## Recorded localnet runs

The linked OpaqueBytes receipt records a finalized run on
`midnight-ledger-10-zkir-4.0.0-rc.2`, recorded at revision `fd35e965`.
That revision already defines the `suffix-01-v1` codec in the Rust runtime.
The receipt supports the listed localnet case. It does not qualify every
opaque-byte operation or establish public-network deployment.

### OpaqueBytes

The read proof binds the disclosed return to its public transcript.

Reproduce on the isolated development chain. Use its exact genesis and runtime
from the [localnet guide](../../scripts/localnet10/README.md). Compile the Lean
fixture, then generate the store and read
keys with the pinned official CLI. Set `MIDNIGHT_PP` to a verified public
parameter directory containing `bls_midnight_2p9`.
Assemble one bundle for each entrypoint using the [portable bundle recipe](portable-artifacts.md),
the native provenance file, and matching
prover and verifier keys. Verify and pin both manifest digests.

```sh
artifacts=$(mktemp -d)
lake exe noctium compile tests/OpaqueByteMap.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$artifacts"
node scripts/zkir/bootstrap-native.mjs /private/tmp/noctium-native-zkir
MIDNIGHT_PP=/path/to/verified-public-parameters \
  /private/tmp/noctium-native-zkir/bin/zkir compile \
  "$artifacts/OpaqueByteMap.store.zkir" \
  "$artifacts/OpaqueByteMap.store.prover" \
  "$artifacts/OpaqueByteMap.store.verifier"
MIDNIGHT_PP=/path/to/verified-public-parameters \
  /private/tmp/noctium-native-zkir/bin/zkir compile \
  "$artifacts/OpaqueByteMap.read.zkir" \
  "$artifacts/OpaqueByteMap.read.prover" \
  "$artifacts/OpaqueByteMap.read.verifier"
```

Build the host and bundler with Rust 1.100.0, then run the host with a JSON
configuration containing `endpoint`, `policy`, `storeBundle`,
`storeManifestSha256`, `readBundle`, `readManifestSha256`, `parameterCache`,
`parameterSource`, `journalDirectory`, `receiptOutput`,
`approveLocalDevelopment`, and `waitSeconds`. Set `journalDirectory` to an
absolute private directory with mode `0700`, and set
`approveLocalDevelopment` to `true` for this isolated fixture.

```sh
cargo +1.100.0 build --manifest-path runtime/Cargo.toml --locked \
  --features localnet \
  --bin noctium-bundle --example opaque_byte_map_localnet
# Assemble and verify one portable bundle per entrypoint as described above.
cargo +1.100.0 run --manifest-path runtime/Cargo.toml --locked \
  --features localnet \
  --example opaque_byte_map_localnet -- HOST_CONFIG.json
```

This qualifies the selected payload and entrypoints on one local ledger run. It
does not establish general opaque-byte equivalence, privacy guarantees or
public-network deployment.

### OpaqueString

The public read result and its one-field transcript match the same string.
Finalized calls need evidence on Ledger 10. [Lean fixture](../../tests/OpaqueStringMap.lean).

The localnet driver retains the `OpaqueBytes` branch and selects the value
type from the verified entrypoint plans. This string run covers one value and
one Map entry only. It does not establish
general string equivalence, privacy guarantees or public-network deployment.

### Two-key opaque Maps

Declare `tree buckets : Bytes32 => Bytes32 => OpaqueString` or use
`OpaqueBytes` for the leaf. The fixture initializes the owner Map on
first store and guards inner membership with an owner membership read.
Missing keys and owners give false for this guarded membership check.
Strict lookup rejects either absence.

The pinned Compact and native fixture preserve exact bytes and UTF-8
across two owners and an inner sibling. The native checker binds each
read through its single Compress field. The runtime rejects a crossed
input type and checks both Bytes32 keys and the matching insertion
depth. This evidence covers the in-process native relation and state
transition. [Lean fixture](../../tests/NestedOpaqueMap.lean) · [Compact oracle](../../tests/compact/nested-opaque-map.mjs) · [Native checker](../../runtime/tests/nested_opaque_map.rs)

### Opaque strings below two Bytes32 parents

`tree deepStringBuckets : Bytes32 => Bytes32 => Bytes32 => OpaqueString`
uses the first two keys to find the parent Maps and the last key to find
the string. The store initializes each missing parent and overwrites only
the selected leaf. Both replays use key `0x44` repeated 32 times across
three paths. Owner and group keys repeat the indicated byte 32 times.

| Owner | Group | Observed value |
| --- | --- | --- |
| `0x11` | `0x77` | `A\0λ雪`, then `overwritten\0é` |
| `0x11` | `0x88` | `group🌙` |
| `0x22` | `0x77` | `owner🦊` |

`\0` denotes an embedded NUL. Both replays preserve the sibling group and
owner after the overwrite. Strict reads reject a missing leaf, group or
owner. Noctium stores the exact UTF-8 bytes in a single FAB Compress atom
and checks the public Compress field against its emitted ZKIR relation.
This is an in-process ledger state and circuit check for the listed paths.

Use Compact 0.38.0 (`d542da7d7`) and Compact Runtime 0.23.0 for the reference,
and Ledger 9.1.0.1 / ZKIR 3.2.1 for Noctium. The same run includes the
existing one-parent string and byte cases.
[Compact release](https://github.com/LFDT-Minokawa/compact/releases/tag/compactc-v0.38.0) ·
[Lean fixture](../../tests/NestedOpaqueMap.lean) ·
[Compact reference](../../tests/compact/nested-opaque-map.mjs) ·
[Native check](../../runtime/tests/nested_opaque_map.rs)

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/nested-opaque-map.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
node tests/compact/nested-opaque-map.mjs \
  "$COMPACTC" "$COMPACT_RUNTIME" "$scratch/compact.json"
lake env lean --run NoctiumMain.lean compile tests/NestedOpaqueMap.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$scratch/native"
NOCTIUM_NESTED_OPAQUE_MAP_DIR="$scratch/native" \
NOCTIUM_NESTED_OPAQUE_MAP_COMPACT_JSON="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test nested_opaque_map \
  nested_opaque_maps_match_compact_and_bind_exact_compress_payloads -- --ignored --exact
```

### Opaque Maybe values

Readable witness circuits accept `some(value)` and `none(OpaqueString)` or
`none(OpaqueBytes)`. The native session preserves each typed payload,
including embedded NULs. The call result binds each Bool tag and one
Compress field per payload. The pinned Compact fixture returns the same
four tag and payload pairs. The native checker rejects a modified payload
under the original relation. Source checking rejects publishing a private
payload through `some` without an explicit disclosure.
The POC workflow lowers fresh artifacts and replays the retained Compact
vectors. The live oracle reproduces those vectors separately.

The emitted relation sizes at K8 with 155 rows under ZKIR 3.2.1. A focused
run with the official K8 parameters of ZKIR 3.2.1 generated fresh keys, proved and
verified the native statement, and rejected the original proof against the
commitment derived from a changed string return.
[Lean fixture](../../tests/OpaqueMaybe.lean) · [Compact oracle](../../tests/compact/opaque-maybe.mjs) · [Retained vectors](../../tests/compact/OpaqueMaybe.expected.json) · [Native test](../../runtime/tests/opaque_maybe.rs)

```sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/opaque-maybe.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
node tests/compact/opaque-maybe.mjs "$COMPACTC" "$COMPACT_RUNTIME" > "$scratch/compact.json"
lake exe noctium compile tests/OpaqueMaybe.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --output "$scratch/native"
NOCTIUM_OPAQUE_MAYBE_DIR="$scratch/native" \
NOCTIUM_OPAQUE_MAYBE_COMPACT="$scratch/compact.json" \
NOCTIUM_OPAQUE_MAYBE_PROOF_SRS="$PARAMS/bls_midnight_2p9" \
  cargo test --locked --manifest-path runtime/Cargo.toml --test opaque_maybe -- --ignored
```

### Opaque Either values

Readable witness circuits support `either(tag, left, right)` with an
opaque string or byte array arm. The chosen opaque payload keeps its
type and exact contents. An inactive opaque arm uses its typed empty
value. ZKIR selects the Compress field using the same tag as the witness.

The Compact 0.38.0 fixture checks both tags with an opaque string on the
left and an opaque byte array on the right. The pinned native execution
matches both results and rejects an altered active return for either
type. The Lean authoring check rejects publishing a private tag or
payload without explicit disclosure.
[Lean fixture](../../tests/OpaqueEither.lean) · [Compact oracle](../../tests/compact/opaque-either.mjs) · [Native checker](../../runtime/tests/opaque_either.rs)

### Opaque equality

Use `eq(a, b)` for two opaque values of the same kind. The host compares
the exact string or byte array. ZKIR `test_eq` compares the two native
Compress fields, so the proof binds the result at the ledger encoding
boundary. This example uses the `suffix-01-v1` envelope and permits a logical
payload ending in zero. Older Compact comparisons below are historical.

The paired fixture checks empty values, equality, distinct and prefix-related
values, and interior zero bytes. Native execution matches the Compact
return and Bool Cell update. The native checker rejects an altered return,
and Lean rejects mixed kinds or implicit disclosure of a private operand.
[Lean source](../../tests/OpaqueEquality.lean) · [Compact oracle](../../tests/compact/opaque-equality.mjs) · [Native checker](../../runtime/tests/opaque_equality.rs)
