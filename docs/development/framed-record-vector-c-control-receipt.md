# Framed record vector through the C control host

This page records a run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands need the
revision of that run. Compact 0.38.0 gives other bytes, because a serialized value starts with two version bytes.

Issue [#1928](https://github.com/awjreynolds/noctium/issues/1928) extends the
pinned Compact and Rust relation checks in
[#1611](https://github.com/awjreynolds/noctium/issues/1611) to the public C
control API. Both seven-byte frames `[1,2,1,0,1,2,0]` and `[1,2,1,0,1,2,9]`
return the two ordered records `(true, 258)` and `(false, 513)`. The six- and
eight-byte frames fail admission. The seven-byte frame with Bool byte `2`
produces `execution_rejected` without a decoded result.

Set `COMPACTC_0361` and `COMPACT_RUNTIME_0210` to absolute paths for Compact
0.36.1 (`7fa3a117c`) and the Compact Runtime 0.21.0 package. Use the pinned
Lean 4.35.0 and Rust 1.100.0 toolchains. Run the following in Bash from the
repository root with Clang and a native linker. The recorded replay ran on
macOS ARM64 with Ledger 9.1.0.1 and ZKIR 3.2.1.

```bash
set -euo pipefail
mkdir -p build/experiments "${CARGO_TARGET_DIR:-runtime/target}"
scratch=$(mktemp -d "$PWD/build/experiments/1928-framed-record.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export CARGO_TARGET_DIR
CARGO_TARGET_DIR=$(cd "${CARGO_TARGET_DIR:-runtime/target}" && pwd)

node tests/compact/framed-record-vector-codec.mjs \
  "$COMPACTC_0361" "$COMPACT_RUNTIME_0210"
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean -o "$scratch/FramedRecordVectorCodec.olean" tests/FramedRecordVectorCodec.lean
lake env sh -c 'LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}" lean --run runtime/tests/FramedRecordVectorControl.lean' \
  sh "$scratch" > "$scratch/decodeReadings.control.json"
lake env lean --run NoctiumMain.lean compile tests/FramedRecordVectorCodec.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/native"

cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --lib
libdir="$CARGO_TARGET_DIR/debug"
clang -std=c11 -Wall -Wextra -Werror runtime/tests/framed_record_vector_control_smoke.c \
  -L "$libdir" -lnoctium_runtime "-Wl,-rpath,$libdir" -o "$scratch/framed-record-smoke"
"$scratch/framed-record-smoke" "$scratch/decodeReadings.control.json"
NOCTIUM_FRAMED_RECORD_VECTOR_CODEC_DIR="$scratch/native" \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test framed_record_vector_codec -- --ignored
python3 scripts/check-compact-capability-register.py
```

| Output | SHA-256 |
| --- | --- |
| `decodeReadings.control.json` | `d65f65c25db94ab5c00416631268bc694d6ee1508742568819d3e7e40d843dd5` |
| `FramedRecordVectorCodec.Codec.decodeReadings.impact.json` | `b5f9c0b11f311dd502ccea773656b35bd3b884a10f53b5425fba51132e9eb073` |
| `FramedRecordVectorCodec.Codec.decodeReadings.zkir` | `35c58510f7858cadbdd42de986ac95a48804d022ca9bb6fc9dbcb1e127877d3e` |
