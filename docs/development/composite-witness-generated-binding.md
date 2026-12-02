# Composite witness generated Rust binding replay

Issue #1922 extends the existing `CompositeWitnessArguments` comparison. The
selected Ledger 9.1.0.1 / ZKIR 3.2.1 emission includes one opt-in Rust module.
The focused consumer compiles a retained copy of that emitted module and checks
its bytes and embedded control bytes against each fresh emission. It uses its `Inputs` adapter at
source admission and its Boolean reply helper at the pending callback. The
native checker accepts the completed relation and disclosed `true` result.

Run this from the issue worktree. The shared checkout holds the pinned tools and
Cargo and Lake caches. The scratch directory is removed when the script exits.

```sh
set -eu
main=$(dirname "$(git rev-parse --path-format=absolute --git-common-dir)")
compactc="$main/build/experiments/1647-immediate-merge/compact-bin/compactc"
runtime="$main/build/experiments/1638/compact/node_modules/@midnight-ntwrk/compact-runtime"
export CARGO_HOME="$main/build/toolchains/cargo"
export RUSTUP_HOME="$main/build/toolchains/rustup"
export CARGO_TARGET_DIR="$main/runtime/target"
export LAKE_CACHE_DIR="$main/.lake/artifact-cache"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
export PATH="$CARGO_HOME/bin:$PATH"
"$compactc" --version
lake env lean --version
rustc +1.100.0 --version
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/1922-composite-binding.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
lake env lean --run NoctiumMain.lean compile tests/CompositeWitnessArguments.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --bindings rust --output "$scratch/native"
"$compactc" --skip-zk tests/compact/CompositeWitnessArguments.compact "$scratch/compact"
ln -s "$main/build/experiments/1638/compact/node_modules" "$scratch/compact/node_modules"
node tests/compact/composite-witness-arguments.mjs "$scratch/compact" "$runtime"
cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test composite_witness_arguments --no-run
export NOCTIUM_COMPOSITE_WITNESS_ARGUMENTS_DIR="$scratch/native"
cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test composite_witness_arguments \
  composite_callback_arguments_preserve_order_and_bind_native_completion \
  -- --ignored --exact
shasum -a 256 \
  "$scratch/native/CompositeWitnessArguments.inspectLimits.witness.control.json" \
  "$scratch/native/CompositeWitnessArguments.inspectLimits.witness.json" \
  "$scratch/native/CompositeWitnessArguments.inspectLimits.impact.json" \
  "$scratch/native/CompositeWitnessArguments.inspectLimits.zkir" \
  "$scratch/native/bindings/rust/CompositeWitnessArguments.inspectLimits.rs"
```

The `1638` dependency cache contains the exact Compact Runtime 0.21.0 bytes
used by the generated contract and runner. Its `dist/index.js` SHA-256 is
`f59514c653cc7f267b44e898a11aa0f81f7fbc7418011cb3513ae4b7119ca10f`,
identical to the pinned `1647-immediate-merge/compact-runtime/package` copy.
Using one module instance keeps the Compact runtime's state types consistent.

Source SHA-256 at this change:

| File | SHA-256 |
| --- | --- |
| `tests/CompositeWitnessArguments.lean` | `69278e7d36cd2886ad9b9aa8a89ec7c20cb6cd9be47bd07cde1c4b59107a234d` |
| `tests/compact/CompositeWitnessArguments.compact` | `d4d30daef85f0bc422e07087c3c7034ebd21c1aeb056161dda7ea994fbf84888` |
| `tests/compact/composite-witness-arguments.mjs` | `8f4b16a4a413070340431107c1aece0f2518357ee8d1905be6304ded9032e834` |
| `runtime/tests/composite_witness_arguments.rs` | `a82e71b26c16d321af450d62b5954d91402f48ba548be7cf4bbab04f06636a31` |
| `runtime/tests/fixtures/composite-witness-arguments/CompositeWitnessArguments.inspectLimits.witness.control.json` | `345ace5d80fb8d8d1c95178313b6cf713bb4ec9e477d392a53c2f65bce1014aa` |
| `runtime/tests/fixtures/composite-witness-arguments/bindings/rust/CompositeWitnessArguments.inspectLimits.rs` | `87845d56b969ee32c52b64fef5cdda855a0d620799a875f3be9fc65070bb9ce3` |

Emitted artifact SHA-256, in the same order as the final `shasum` command:

| Artifact | SHA-256 |
| --- | --- |
| `CompositeWitnessArguments.inspectLimits.witness.control.json` | `345ace5d80fb8d8d1c95178313b6cf713bb4ec9e477d392a53c2f65bce1014aa` |
| `CompositeWitnessArguments.inspectLimits.witness.json` | `48daed2a63e013c37c5f3393f89db3a0bb7ec7f988e9f914230cb8c53b979dec` |
| `CompositeWitnessArguments.inspectLimits.impact.json` | `afa0f4d95c21b24adfe3b44c8ddfb365120ad371a0d7fe6a8062fafe5f2e1386` |
| `CompositeWitnessArguments.inspectLimits.zkir` | `d4bc4eb65c596694afdb5680f4550e94d8faa4b20bc9a9f324fe1d4e2277ae0e` |
| `bindings/rust/CompositeWitnessArguments.inspectLimits.rs` | `87845d56b969ee32c52b64fef5cdda855a0d620799a875f3be9fc65070bb9ce3` |

Expected outputs: Compact prints `passed composite witness argument, disclosure,
and malformed Boolean result checks`. The ordinary Cargo test target compiles
without a replay environment variable. The focused Rust test passes 1/1. Its callback
request names `payload` before `amount`, preserves the nominal `Limits` value
with count 17, enabled true and memo `[0,1,2,255]`, and carries amount 5. A
three-byte memo fails source admission. A crossed provider name fails
`GeneratedBinding::reply` without consuming the pending request. The generated
valid reply completes the same request, and the native checker accepts the
public transcript `[5,17,1,0,1,2,255]` and disclosed `true`.

This is focused SEM, HOST and ZK checker evidence for the selected callback.
It does not add native proof, deployment or general aggregate lowering claims.
