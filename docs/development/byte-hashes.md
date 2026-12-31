# SHA-512 and Keccak-256

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

`sha512(value)` accepts `Bytes n` and returns `Bytes 64`.
`keccak256(value)` returns `Bytes32` and uses Keccak padding, distinct from
SHA3-256. Both accept source lengths from 0 through the existing 1024-byte limit.
Use explicit serialization or concatenation to construct a preimage.

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit hashPayload where
  private payload : Bytes 64
  output digest : Bytes 64 := disclose(sha512(payload))
end
```

Hashing preserves private origins. Releasing a hash or a selected digest byte
requires the same explicit disclosure as other derived private values. The Lean
semantic context supplies separate hash oracles with fail-closed defaults and
checks every returned digest's length and octet bounds.

The compiler emits the native `sha512` and `keccak256` instructions directly.
Preimages use one exact FAB byte alignment and canonical Native chunks, with
the partial final chunk first in FAB order. Empty source preimages use an empty
alignment and no operands. Native hashing accepts this route without constructing
an unsupported native `Bytes 0` value or substituting a constant digest.
Operand evaluation, assertions and range requirements remain active for empty
preimages.

[The source fixture](../../tests/ByteHashes.lean) and
[native cases](../../runtime/tests/byte_hashes.rs) cover empty and `abc` preimages,
31/32/33-byte boundaries, typed 32/64-byte returns and reuse of SHA-512 output in
slicing and concatenation. Changed input/output bindings, a false private guard,
SHA3 substitution, and malformed producer alignment/count/ranges reject.
Empty hashes pass the official checker and native circuit sizing. A focused
Rust host Session case exercises the same operations through the interpreter.

These are source, checker, sizing and host execution results on the earlier
3.2.1 profile. No new keys, proofs or deployment were created for this feature.
`keccak256(point)` also accepts a typed `Secp256k1Point`.
Its 96-byte FAB preimage includes both coordinates and the field-encoded identity
flag. The compiler binds the five aligned operands to one validated point.
Compact and the native checker agree on the generator digest. The native case
rejects a compressed point with an out-of-field coordinate and a changed digest
return. [Lean fixture](../../tests/TypedPointKeccak.lean)
[Compact reference](../../tests/compact/typed-point-keccak.mjs)
[Native check](../../runtime/tests/typed_point_keccak.rs)

Ordinary circuits also accept `keccak256Fab(environment, type, [values])` for
checked named records and tuples. The backend derives the atom order and byte
widths from the layout. The native producer checks those widths and binds the
same typed operands. `Sha512Fab.hash` computes both digests over a record with
Bytes32, Bool, UInt16 and Native fields. Both Keccak digests match Compact
0.38.0. The native check rejects UInt16 overflow and a changed return
commitment. The existing point case emits the same ZKIR and Impact bytes.
[Mixed FAB source](../../tests/Sha512Fab.lean) · [Compact oracle](../../tests/compact/sha512-fab.mjs) · [Native check](../../runtime/tests/sha512_fab.rs)

Readable witness circuits accept `sha512(record)` and `keccak256(record)` over
checked FAB layouts. A witness provider returns the named record once, and
the compiler derives the field order and byte widths from its declaration.
`Sha512Fab.hashHosted` checks both digests against the pinned Compact vector in
the Rust witness session and the native ZKIR checker. The session rejects a
reply with a different record identity. Returning a digest derived from a
private witness requires `disclose`.
[Hosted case](../../runtime/tests/witness_control.rs)

`persistentHash(value)` and `persistentCommit(value, opening)` hash a declared
record, a declared enum or one simple value with the layout of its declaration.
Their digests equal `persistentHashFab` and `persistentCommitFab` over the same
layout. A readable witness circuit takes a record, vector or tuple as
`private value : Payload codecName`. The codec declares a Maybe as a record of
`is_some` and `value`. An ordinary circuit takes simple values and declared enums.
[Fixed digests and refusals](../../tests/test_replay_hash.py)

Named Lean helpers accept persistent hashing of checked FAB layouts through
`Helpers.BytesOp.fabDigest .persistentHash`. The helper and direct typed
expression use the same layout and return `Bytes32`. In the focused fixture,
a provider supplies a nested record containing Bytes2, Bool, UInt16 and Native
fields. The Rust witness session and ZKIR 3.2.1 checker match the digest of its
canonical preimage. The source guard rejects a public return without `disclose`.
[Lean fixture](../../tests/HelperPersistentFab.lean) · [Native check](../../runtime/tests/witness_control.rs)

## Compare complete fixed-byte digests

`ByteHashesFixedWidths` compares the full SHA-512 and Keccak-256
digests for empty bytes and for sequential inputs of 31, 32 and 33
bytes. Compact describes its four pure entrypoints as `Bytes<0>`,
`Bytes<31>`, `Bytes<32>` or `Bytes<33>` to
`[Bytes<64>, Bytes<32>]`. The native empty case hashes a zero-byte
literal. Both digests change when the last byte of the 33-byte input
changes from 32 to 160. Both tools reject a 32-byte argument to the
33-byte entrypoint. The native checker rejects a Keccak result from the
original input substituted into the changed-input call.

Use Lean 4.35.0, Compact 0.38.0 (`d542da7d7`), Runtime 0.23.0 and Rust
1.100.0 with Ledger 9.1.0.1 and ZKIR 3.2.1. The Compact runner records
the layouts and full digest hex. The native test checks the same
digests against the Rust hash implementations and freshly emitted
relations.

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/fixed-byte-hashes.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake build noctium Noctium:shared
"$COMPACTC" --feature-ledger-10 --skip-zk tests/compact/ByteHashesFixedWidths.compact "$scratch/compact"
mkdir -p "$scratch/node_modules/@midnightntwrk"
ln -s "$COMPACT_RUNTIME" "$scratch/node_modules/@midnightntwrk/compact-runtime-v2"
cp tests/compact/byte-hashes-fixed-widths.mjs "$scratch/"
node "$scratch/byte-hashes-fixed-widths.mjs" "$("$COMPACTC" --version)" > "$scratch/compact.json"
.lake/build/bin/noctium compile tests/ByteHashes.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$scratch/native"
NOCTIUM_FIXED_BYTE_HASHES_DIR="$scratch/native" \
NOCTIUM_FIXED_BYTE_HASHES_COMPACT="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test byte_hashes -- --include-ignored
```
