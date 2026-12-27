# Maximum Uint multiplied by a bit

This page describes a historical run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands require the
original tool and target versions. The page does not report a current-target result.

`MaximumUintMultiplyBit.multiply` takes a private `UInt 248` and a private
`UInt 1` and binds its public `UInt 248` result in the communication
commitment. The pinned Compact `multiplyMaxByBit` takes the same widths and
returns the same values. Both accepted cases used the maximum input
`452312848583266388373324160190187140051835877600158453279131187530910662655`.

| Bit | Compact and native result | Native proof |
| --- | --- | --- |
| `1` | `452312848583266388373324160190187140051835877600158453279131187530910662655` | Verified |
| `0` | `0` | Verified |

Compact and native preparation rejected `2` at the `UInt 1` input boundary.
The native relation also rejected a preimage with that input changed to `2`.
For each verified proof, verification failed after replacing the public
communication commitment with the commitment of the other accepted result
under the same opening.

The compiler is Lean 4.35.0 on Noctium base `3f408367`. The native checker uses
Rust 1.100.0, Ledger 9.1.0.1 (`a2b30128ca4b660b73a068e29b56b48ede8c9a74`),
and ZKIR 3.2.1 (`7a51b3385bbf4bce3604df87a7c70867c9ab43c0`). Its
cost model reports `k=8` and 151 rows on ZKIR 3.2.1. The comparison runs Compact 0.36.1
(`7fa3a117c5e7efe9d2c51da04263e5f0b3509144`) with Runtime 0.21.0.


Set `COMPACTC_0361` and `COMPACT_RUNTIME_0210` to the pinned compiler and
runtime paths. Use the [shared caches](../../CONTRIBUTING.md#reuse-lean-builds-across-worktrees)
in a worktree and point `NOCTIUM_MAXIMUM_UINT_MULTIPLY_BIT_SRS` at the official
`bls_midnight_2p9` file. Run from the checkout root.

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/maximum-uint-multiply-bit.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean tests/BoundedScalars.lean
lake env lean tests/MaximumUintMultiplyBit.lean
node tests/compact/bounded-uint-arithmetic.mjs \
  "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" > "$scratch/compact.txt"
head -n 1 "$scratch/compact.txt" | shasum -a 256
lake env lean --run NoctiumMain.lean compile tests/MaximumUintMultiplyBit.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --output "$scratch/native"
NOCTIUM_MAXIMUM_UINT_MULTIPLY_BIT_DIR="$scratch/native" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
  --no-default-features --features zkir-321 --test maximum_uint_multiply_bit \
  -- --include-ignored --nocapture
```
