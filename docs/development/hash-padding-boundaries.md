# Hash padding boundary evidence

This page records a run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands need the
revision of that run. Compact 0.38.0 gives the same results.

Public input bytes for each original vector are the exact ordered octets `00 01 ...` through the final octet shown below. Each changed vector has the same bytes except its final octet is XORed with `80`. Thus the byte sequence is fully specified for every row.

| Entry | Input bytes (hex) |
| --- | --- |
| sha111 | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e` |
| sha111 changed | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6dee` |
| sha112 | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f` |
| sha112 changed | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6eef` |
| keccak135 | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f80818283848586` |
| keccak135 changed | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f80818283848506` |
| keccak136 | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f8081828384858687` |
| keccak136 changed | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f8081828384858607` |

The Node runner checked the four Compact ABI layouts and rejected a one-byte-short argument for every entry. The Rust test checked all eight Compact digests against `sha2::Sha512` or `sha3::Keccak256`, checked fresh native ZKIR relations and exact returned digest bytes, rejected one-byte-short public inputs, and rejected binding each changed call to its original digest. These observations cover the measured fixed-byte widths only.

## Replay

Run from the repository root. Set `COMPACTC_0361` to the absolute path to
Compact 0.36.1 and `COMPACT_RUNTIME_0210` to the absolute path to the Compact
Runtime 0.21.0 package directory. The commands use your existing Lake and
Cargo cache settings.

```sh
set -eu
: "${COMPACTC_0361:?Set COMPACTC_0361 to the pinned Compact executable}"
: "${COMPACT_RUNTIME_0210:?Set COMPACT_RUNTIME_0210 to the pinned Compact Runtime package directory}"
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/hash-padding-boundaries.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake build noctium Noctium:shared
"$COMPACTC_0361" --skip-zk tests/compact/HashPaddingBoundaries.compact "$scratch/compact"
mkdir -p "$scratch/node_modules/@midnight-ntwrk"
ln -s "$COMPACT_RUNTIME_0210" "$scratch/node_modules/@midnight-ntwrk/compact-runtime"
cp tests/compact/hash-padding-boundaries.mjs "$scratch/"
node "$scratch/hash-padding-boundaries.mjs" "$("$COMPACTC_0361" --version)" > "$scratch/compact.json"
.lake/build/bin/noctium compile tests/HashPaddingBoundaries.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --output "$scratch/native"
NOCTIUM_HASH_PADDING_DIR="$scratch/native" \
NOCTIUM_HASH_PADDING_COMPACT="$scratch/compact.json" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test hash_padding_boundaries -- --include-ignored
```
