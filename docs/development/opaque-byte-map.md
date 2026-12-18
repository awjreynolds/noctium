# Opaque Map values

Use `OpaqueBytes` for variable-length byte payloads stored as public Map values.
The selected route uses `Bytes32` keys and an opaque byte leaf. The native host
accepts `{"kind":"opaqueBytes","values":[0,1,255]}` as a payload and returns the
original bytes on read. Public ledger state stores an encoded Compress atom.
The circuit binds its field projection, and the Cell read decodes the logical bytes.
[Lean fixture](../../tests/OpaqueByteMap.lean)

FAB stores one `Compress` atom. An empty payload projects to zero. A nonempty
payload appends a `1` terminator before the length-bound transient commitment.
The source accepts logical payloads up to 1 MiB. Ledger serialization limits
one atom to 524287 bytes, so this native representation admits at most 524286
logical bytes. The compiler marks opaque plans `suffix-01-v1`. The runtime
rejects older plans and states without the codec marker before decoding.
[Pinned Compact reference](../../tests/compact/opaque-bytes.mjs)

The Compact comparisons and finalized receipts below that use OpaqueBytes
were recorded under the earlier raw-byte codec. They are historical until
their artifacts and native checks are regenerated for `suffix-01-v1`.

### Target 3.3 fixed-page proof pilot

The local [continuation target](../../profiles/midnight-ledger-9-zkir-continuation-3.3.0-target.json)
proves publication of one 31-byte OpaqueBytes value from a declared
`Map Native => Bytes 31`. [The source fixture](../../tests/PagedOpaqueBridge.lean)
stores the canonical suffix page and the exact raw page, then publishes a
Field root. A ledger-visible Bool marker prevents repeat publication and
page changes after publication. The Finalize relation reads both stored pages,
constrains two raw Poseidon permutations over the suffix-01 transcript, and
checks the root before writing it. A typed read returns all 31 bytes,
including two trailing zeros. Source and native controls reject wrong order,
owner, page, root, marker and replay. Target 3.2 and 3.2.1 reject this plan.

The exact compiled Finalize plan has SHA-256
`a3abc4ea252031a20b35c9eb5d2731f8349fd52d4e29817ca94955be5584f8b3`;
its ZKIR relation has SHA-256
`0c2da4a4089cc0ed844638ebd615ce8393be40ac007e2a2d5b05cb6043a7e6ad`.
The [focused native test](../../runtime/tests/paged_opaque_declared.rs)
generated and verified a K10 proof with official SRS SHA-256
`46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42`,
then rejected a changed public statement. The separate
[bundle check](../../runtime/tests/paged_opaque_bundle.rs) admitted all four
compiler operations against externally pinned manifest digests. Its key
payloads are synthetic. Exact relation equality binds a trusted plan to its
ZKIR; compiler provenance depends on the independently trusted manifest pin.
These are offline checks. They do not establish 1 MiB uploads, ledger
settlement, or authenticity for arbitrary untrusted plan and relation pairs.

To reproduce the 31-byte pilot, set `NOCTIUM_PAGED_BRIDGE_SRS_DIR` to the
directory containing the official K10 parameters. Run this block from the
repository root. The child shell removes its temporary Lean module and all
four generated entrypoints on exit.

```bash
(
  set -euo pipefail
  source scripts/noctium-dev-env.sh
  : "${NOCTIUM_PAGED_BRIDGE_SRS_DIR:?Set the directory containing bls_midnight_2p10}"
  mkdir -p build/experiments
  scratch="$(mktemp -d "$PWD/build/experiments/paged-opaque-bridge.XXXXXX")"
  trap 'rm -rf -- "$scratch"' EXIT
  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Semantics Noctium.Disclosure
  mkdir -p "$scratch/tests"
  export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
  lean -o "$scratch/tests/PagedOpaqueBridge.olean" tests/PagedOpaqueBridge.lean
  lean tests/PagedOpaqueBridgeSemantics.lean
  export NOCTIUM_PAGED_BRIDGE_DIR="$scratch/native"
  lean --run NoctiumMain.lean compile tests/PagedOpaqueBridge.lean \
    --target profiles/midnight-ledger-9-zkir-continuation-3.3.0-target.json \
    --emit ledger --output "$NOCTIUM_PAGED_BRIDGE_DIR"
  cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
    --no-default-features --features zkir-330 \
    --test paged_opaque_declared --test paged_opaque_bundle -- --ignored
)
```

### Staged 1 MiB target 3.3 path

The [V2 source](../../tests/opaque/PagedOpaqueV2Frontend.lean) emits begin,
stage and finalize operations. The authenticated bundles bind all three Plans
and ZKIR relations. Offline replay starts from the initialized deployment,
processes 256 groups of 4,092 bytes from the end of the payload toward the
start, then consumes the first 1,024 bytes and publishes the root.
The replay recovered all 1,048,576 original
bytes. Separate K11, K15 and K14 proofs verified for begin, stage and
finalize respectively. Altered statements, relations, cursor, root and page
order reject.

The original separate begin transaction exceeded the ledger's dismissal
limit. The current [local test](../../runtime/src/localnet/paged_opaque_v2_funded_test.rs)
binds the owner, session and expected root during deployment. A stage starts
from the previous finalized state and uses its own 30-minute intent window.
On 15 December 2026, the synthetic local test at `d358b115` finalized
258 transactions in 6,249.53 seconds of test time. Deployment finalized at
height 11,253. All 256 stages followed in cursor order, from height 11,259
through 12,283. Publication and the live Node readback both reached 12,288.
The fetched state matched the final receipt byte for byte. The getter
recovered all 1,048,576 input bytes and the root cell matched the source
transcript. The test rejected a wrong session, wrong cursor, changed final
root and nonzero tail padding without advancing the corresponding state.

The [local test summary](opaque-byte-v2-local-summary.json) records the
stage heights, input digest, root and build identifiers. The local run
checkpoint supplied the source revision and proof-server binary digest.
The test log supplied the heights and results. A separate SHA-256 check
of the server executable reproduced the recorded digest. This summary
does not authenticate the chain history independently. The run used the
pinned continuation target and a local proof server. It covers neither the
ordinary unpaged Cell codec nor a public network. See the
[qualification record](roadmap-local-qualification-2026-12-15.md) for the
timing limits and proof-server checks.

### Other opaque values

Use `OpaqueString` as a public value in a root `Bytes32` Map. The native host
accepts and returns `{"kind":"opaqueString","value":"é\u0000λ"}`. Storage
preserves the exact UTF-8 bytes, including an embedded NUL, and binds the same
single `Compress` field in the circuit. Empty strings are valid. The codec
rejects a trailing NUL, malformed UTF-8 in stored state, and opaque byte
payloads presented to a string entrypoint. The string limit is 1 MiB of UTF-8.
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
[Paired check](../../scripts/check-opaque-witness-disclosure.sh)

### OpaqueBytes witness release

[The witness example](../../tests/OpaqueByteWitnessCell.lean) calls one typed provider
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
native field projection. The proof requires an ordinary Cell outside the
paged layouts and a slot index below the field modulus. The model takes
the compressor as an input. The fixture's numerical projections are
synthetic. Native replay checks the real compressor separately.

The [round trip](../../proofs/OpaqueByteCellRoundtrip.lean) links that
slot to the full encoded atom in the checked witness program. Given
compressor bindings for the old and new bytes, writing then reading
recovers the new bytes and the same field projection in both models.
The theorem is conditional on those bindings. The two native fixtures
exercise the actual encoding and compressor for the named payloads.

For the #1602 acceptance run, set `NOCTIUM_OPAQUE_BYTE_WITNESS_SRS_DIR`
to a directory containing the official `bls_midnight_2p6`. Run from the
repository root with Python 3.11 or later and the pinned Lean and Rust tools.

```sh
bash scripts/proofs/replay-opaque-byte-witness.sh --require-native
```

The [four policy statements](../../proofs/OpaqueByteWitnessPolicy.lean)
cover authorized publication, equal release in two runs, the decoded
transcripts and the ordinary Cell write/read relation. An independent
export with Lean 4.35.0 and lean4export 3.1.0 produced model SHA-256
`4f083d4e9c2a4519d4569435a02001ddfdb9c125df3c01eee69f889807efc7b0`.
The model contains none of the four candidate theorem roots.

The [kernel audit](../../scripts/proofs/AuditOpaqueByteWitness.lean)
replays declaration data in an empty environment. Each theorem must match
its own statement and differ from the other three. The report includes
the propositions, axiom dependencies, both export hashes and compiler
artifact pins. The separate Rust check requires the exact K6 test to run.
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

At `b7aedb57`, a synthetic deployment of `OpaqueByteWitnessCell` on the
local development ledger started with `[42]` at block 12,416. The ordinary
3.2.1 target used the `suffix-01-v1` codec. Empty bytes published at 12,419
and read back at 12,422. The second publication at 12,425 stored the atom
`[0, 255, 0, 1]`. The read at 12,428 returned `[0, 255, 0]`.

The [Rust test](../../runtime/src/localnet/opaque_byte_witness_cell_test.rs)
checked four proofs, both public projections and the exact encoded Cells.
After each call the finalized Node state matched the receipt. Both reads
preserved their preceding state bytes. The [local summary](opaque-byte-cell-local-summary.json)
records the five transaction identifiers, finalized block hashes and state
digests. The offline run used the same two bundle manifests. These checks
cover the two named inputs on one development network.

Run `bash scripts/proofs/replay-opaque-byte-cell-local.sh` with the local
3.2.1 toolchain manifest and verified parameter cache for the offline test.
The explicit `--funded` option submits five synthetic transactions to a
development node at `127.0.0.1:19944`. Run one funded test at a time.

### Deployed root Cells

The finalized receipts in this section used the earlier raw OpaqueBytes codec.
They remain historical observations and do not certify a deployment of
`suffix-01-v1`.

Ledger 9.1.0.1 deployed both empty Cells at localnet height 51204. The
store finalized at 51207 with the exact UTF-8 string and bytes. The
proof-bound reads finalized at 51210 and 51213 and preserved the full
state bytes. The store circuit used K7 and 66 rows. Each read used K6
and 34 rows. [Finalized receipts](opaque-cells-localnet-receipt.json)

Use `when enabled reset text` or `when enabled reset bytes` to clear a
mutable root Cell. The active write stores a canonical empty Compress atom.
The inactive call preserves the existing value. The fixture reads both
Cells in the same call and binds both opaque returns to the proof. Compact
0.36.1 and the native checker agree on both guard outcomes.

On Ledger 9.1.0.1, the inactive call at height 51583 preserved the seeded
state bytes. The active call at 51586 restored the exact deployed empty
state. The clear relation used K7 and 98 rows.
[Lean fixture](../../tests/OpaqueCellReset.lean) ·
[Compact oracle](../../tests/compact/opaque-cell-reset.mjs) ·
[Finalized receipts](opaque-cell-reset-localnet-receipt.json)

```sh
lake exe noctium compile tests/OpaqueByteMap.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --output build/opaque-byte-map
NOCTIUM_OPAQUE_MAP_DIR="$PWD/build/opaque-byte-map" \
  cargo test --locked --manifest-path runtime/Cargo.toml --no-default-features \
  --features zkir-321 --test opaque_byte_map \
  opaque_bytes_map_round_trips_and_binds_one_compress_field -- --ignored --exact
```

The byte Map check uses fresh Lean plans and relations for an empty and a
nonempty payload. For the string Map check, use a fresh output directory.
[Native check](../../runtime/tests/opaque_byte_map.rs)

```sh
artifacts=$(mktemp -d)
trap 'rm -rf "$artifacts"' EXIT
lake exe noctium compile tests/OpaqueStringMap.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --output "$artifacts"
NOCTIUM_OPAQUE_STRING_MAP_DIR="$artifacts" \
  cargo test --locked --manifest-path runtime/Cargo.toml --no-default-features \
  --features zkir-321 --test opaque_string_map \
  opaque_string_map_round_trips_canonical_utf8 -- --ignored --exact
```

## Ledger 9 localnet runs

The OpaqueBytes receipts below also predate `suffix-01-v1`. Fresh artifacts,
keys and a finalized state are required to qualify the new codec on ledger.

### OpaqueBytes

One source-derived run deployed `OpaqueByteMap`, stored `[0,1,255]` at a
`Bytes32` key, and read the same key. The finalized public state contains the
raw bytes in the Map's `Compress` cell. The read proof binds the disclosed
return to its public transcript, and the finalized state bytes stayed
unchanged after the read. [Receipt and artifact provenance](../../tests/opaque-byte-map-localnet-evidence.json)

Reproduce on the isolated development chain. Use its exact genesis and runtime
from the [localnet guide](../../scripts/localnet/README.md). Compile the Lean
fixture for the selected 3.2.1 profile, then generate K8 store keys and K7 read
keys with the pinned official CLI. Set `MIDNIGHT_PP` to a verified public
parameter directory containing `bls_midnight_2p8` and `bls_midnight_2p7`.
Assemble one bundle for each entrypoint using the [portable bundle recipe](portable-artifacts.md),
the profile-matched ledger parameters, native provenance file, and matching
prover and verifier keys. Verify and pin both manifest digests.

```sh
artifacts=$(mktemp -d)
lake exe noctium compile tests/OpaqueByteMap.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --output "$artifacts"
node scripts/zkir/bootstrap-native.mjs --version 3.2.1 /private/tmp/noctium-native-zkir-321
MIDNIGHT_PP=/path/to/verified-public-parameters \
  /private/tmp/noctium-native-zkir-321/bin/zkir compile \
  "$artifacts/OpaqueByteMap.store.zkir" \
  "$artifacts/OpaqueByteMap.store.prover" \
  "$artifacts/OpaqueByteMap.store.verifier"
MIDNIGHT_PP=/path/to/verified-public-parameters \
  /private/tmp/noctium-native-zkir-321/bin/zkir compile \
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
  --no-default-features --features localnet,zkir-321 \
  --bin noctium-bundle --example opaque_byte_map_localnet
# Assemble and verify one portable bundle per entrypoint as described above.
cargo +1.100.0 run --manifest-path runtime/Cargo.toml --locked \
  --no-default-features --features localnet,zkir-321 \
  --example opaque_byte_map_localnet -- HOST_CONFIG.json
```

This qualifies the selected payload and entrypoints on one local ledger run. It
does not establish general opaque-byte equivalence, privacy guarantees or
public-network deployment.

### OpaqueString

A separate source-derived run deployed `OpaqueStringMap`, stored `é\u0000λ`
under one `Bytes32` key, then read the same key. The finalized Map cell matched
the exact UTF-8 `Compress` bytes. The public read result and its one-field
transcript matched the same string, and the finalized state stayed unchanged
after the read. Deployment, store and read finalized at heights 17, 20 and 23.
The store circuit measured K8 with 127 rows. The read circuit measured K7
with 115 rows. [Receipt and artifact hashes](../../tests/opaque-string-map-localnet-evidence.json)
· [Lean fixture](../../tests/OpaqueStringMap.lean).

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

Use Compact 0.36.1 (`7fa3a117c`) and Compact Runtime 0.21.0 for the reference,
and Ledger 9.1.0.1 / ZKIR 3.2.1 for Noctium. The same run includes the
existing one-parent string and byte cases.
[Compact release](https://github.com/LFDT-Minokawa/compact/releases/tag/compactc-v0.36.1) ·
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
  "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" "$scratch/compact.json"
lake env lean --run NoctiumMain.lean compile tests/NestedOpaqueMap.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --output "$scratch/native"
NOCTIUM_NESTED_OPAQUE_MAP_DIR="$scratch/native" \
NOCTIUM_NESTED_OPAQUE_MAP_COMPACT_JSON="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test nested_opaque_map \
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
run with the official K8 parameters generated fresh keys, proved and
verified the native statement, and rejected the original proof against the
commitment derived from a changed string return.
[Lean fixture](../../tests/OpaqueMaybe.lean) · [Compact oracle](../../tests/compact/opaque-maybe.mjs) · [Retained vectors](../../tests/compact/OpaqueMaybe.expected.json) · [Native test](../../runtime/tests/opaque_maybe.rs)

```sh
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/opaque-maybe.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
node tests/compact/opaque-maybe.mjs "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" > "$scratch/compact.json"
lake exe noctium compile tests/OpaqueMaybe.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/native"
NOCTIUM_OPAQUE_MAYBE_DIR="$scratch/native" \
NOCTIUM_OPAQUE_MAYBE_COMPACT="$scratch/compact.json" \
NOCTIUM_OPAQUE_MAYBE_PROOF_SRS="$PARAMS/bls_midnight_2p8" \
  cargo test --locked --manifest-path runtime/Cargo.toml --no-default-features \
  --features zkir-321 --test opaque_maybe -- --ignored
```

### Opaque Either values

Readable witness circuits support `either(tag, left, right)` with an
opaque string or byte array arm. The chosen opaque payload keeps its
type and exact contents. An inactive opaque arm uses its typed empty
value. ZKIR selects the Compress field using the same tag as the witness.

The Compact 0.36.1 fixture checks both tags with an opaque string on the
left and an opaque byte array on the right. The pinned native execution
matches both results and rejects an altered active return for either
type. The Lean authoring check rejects publishing a private tag or
payload without explicit disclosure. The emitted relation sizes at K8
with 174 rows. [Lean fixture](../../tests/OpaqueEither.lean) · [Compact oracle](../../tests/compact/opaque-either.mjs) · [Native checker](../../runtime/tests/opaque_either.rs)

### Opaque equality

Use `eq(a, b)` for two opaque values of the same kind. The host compares
the exact string or byte array. ZKIR `test_eq` compares the two native
Compress fields, so the proof binds the result at the ledger encoding
boundary. OpaqueBytes uses the `suffix-01-v1` envelope and permits a logical
payload ending in zero. Older Compact comparisons below are historical.

The paired fixture checks empty values, equality, distinct and prefix-related
values, and interior zero bytes. Native execution matches the Compact
return and Bool Cell update. The native checker rejects an altered return,
and Lean rejects mixed kinds or implicit disclosure of a private operand.
[Lean source](../../tests/OpaqueEquality.lean) · [Compact oracle](../../tests/compact/opaque-equality.mjs) · [Native checker](../../runtime/tests/opaque_equality.rs)
