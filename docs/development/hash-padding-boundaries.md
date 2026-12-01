# Hash padding boundary evidence

Public input bytes for each original vector are the exact ordered octets `00 01 ...` through the final octet shown below. Each changed vector has the same bytes except its final octet is XORed with `80`. The table records the full digest hex. Thus the byte sequence is fully specified for every row.

| Entry | Input bytes (hex) | SHA-512 or Keccak-256 digest (hex) |
| --- | --- | --- |
| sha111 | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e` | `a1a111449b198d9b1f538bad7f3fc1022b3a5b1a5e90a0bc860de8512746cbc31599e6c834de3a3235327af0b51ff57bf7acf1974a73014d9c3953812edc7c8d` |
| sha111 changed | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6dee` | `da326b2897366f0b3ea886b79a699ff6f7ea2ec6d6b35af57c1905522409e0f561b85e3f99df90de6ac904a8cb5ea854815e981ec1c93893fb9e0a3ccddab269` |
| sha112 | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f` | `c5fbd731d19d2ae1180f001be72c2c1aaba1d7b094b3748880e24593b8e117a750e11c1bd867cc2f96dace8c8b74abd2d5c4f236be444e77d30d1916174070b9` |
| sha112 changed | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6eef` | `2246ee5effb9156f87e2bb1f386ee863ed18c4ebfaddf70359e0dd8769dfae51128c65b2fd800972cc31c473707d1cddf201658d186fef18d4ad031d38620642` |
| keccak135 | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f80818283848586` | `cbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62` |
| keccak135 changed | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f80818283848506` | `729d64e3d2fa309e2fa7a337d203035d87eed610155851bd8f3196092a7224ae` |
| keccak136 | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f8081828384858687` | `7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e` |
| keccak136 changed | `000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f8081828384858607` | `ec7fdfd3cbc98e58bd6ad270d3af0986df0cf463c0b208f21e2c371e6b280342` |

The Node runner checked the four Compact ABI layouts and rejected a one-byte-short argument for every entry. The Rust test checked all eight Compact digests against `sha2::Sha512` or `sha3::Keccak256`, checked fresh native ZKIR relations and exact returned digest bytes, rejected one-byte-short public inputs, and rejected binding each changed call to its original digest. These observations cover the measured fixed-byte widths only.

## Artifact identities

- Compact compiler: `0.36.1 (7fa3a117c 2026-11-11)`.
- Compact runtime: `0.21.0`.
- Lean: `4.35.0`. Rust: `1.100.0`.
- Target profile: `midnight-ledger-9-zkir-3.2.1`, Ledger `9.1.0.1`, ZKIR `3.2.1`.
- Compact `compiler/contract-info.json` SHA-256: `eab92df27dbf591e23cafddb85ed8a0815c27108ab30ed18cea416b21e820398`.

Fresh native artifact SHA-256 values:

| Entry | Impact JSON | ZKIR |
| --- | --- | --- |
| sha111 | `425b8d5c4b551fa547b12768c743c915b9c3c5ff7a13c364d464351b247ccd29` | `7bac8e5d94e88bc56229dcb06c48b2ef3ffcc018808463e3d478f1276b48fca9` |
| sha112 | `dae848d39e326467c8385a81ae90f9f93730130f3137fa0d4a8c3186782109e2` | `9524927a4804293ddb7e7a323c817755a33d730290da88cff5deac46f39bbf2a` |
| keccak135 | `4552f39186394ba72cac682af021c4fb7672911c9d1d61a621d9024398c7f893` | `2c32c57123986e454be421c67915da2ee5bbc679cf0353f7c58f8345137a2b94` |
| keccak136 | `e59a2b59cc94de829d799a244ab5df5a27c662f10f020fa4bf149b0eb7266967` | `7f11a0ece260a94c6033084e5bde72426c6acf29b07b07b545ddeff39f9db25c` |

## Replay

Run from the repository root with the toolchain paths below:

```sh
set -eu
MAIN_CHECKOUT=$(dirname "$(git rev-parse --path-format=absolute --git-common-dir)")
COMPACTC_0361="$MAIN_CHECKOUT/build/experiments/1647-immediate-merge/compact-bin/compactc"
COMPACT_RUNTIME_0210="$MAIN_CHECKOUT/build/token-mule/build/experiments/ready-compact-runtime/node_modules/@midnight-ntwrk/compact-runtime"
RUST_BIN="$MAIN_CHECKOUT/build/toolchains/rustup/toolchains/1.100.0-aarch64-apple-darwin/bin"
export LAKE_CACHE_DIR="$MAIN_CHECKOUT/.lake/artifact-cache"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
export CARGO_HOME="$MAIN_CHECKOUT/build/toolchains/cargo"
export CARGO_TARGET_DIR="$MAIN_CHECKOUT/runtime/target"
export PATH="$RUST_BIN:$PATH"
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
  cargo test --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test hash_padding_boundaries -- --include-ignored
```
