# Two guarded checkpoints on the owned development node

The pinned Compact 0.36.1 source runner matches all four guard pairs. The fresh
Lean 4.35.0 source emits one selected Ledger 9 / ZKIR 3.2.1 native relation.
The native checker accepts three ordered writes, the selected markers, final
state `firstMark=1`, `middleMark=2`, `lastMark=3`, and return `3`. It rejects a
changed marker and a changed return before call signing.

The [funded receipt](guarded-two-checkpoints-localnet-receipt.json) records two
separately deployed cases on the owned development genesis. Both-active has
markers at transcript positions 29 and 41 and finalized at block 64643.
Second-disabled has one marker at position 29 and finalized at block 64649.
Both calls match the checked final state SHA-256
`c687e91d6bb6e60e20aeb3268772db64f0a34fa2d053199ade4b9367b17f3a6d`.
Earlier development runs include one unused deployment stopped at a local
return-width assertion and one complete rehearsal. The retained receipt covers
the final exact-test run's two deployments and calls.
The source, plan, circuit, verifier, manifest, K7 parameter digest, deployment,
call, contract address, finalized block and transaction identities are in the
receipt. The selected native CLI was built from pinned ZKIR source
`7a51b3385bbf4bce3604df87a7c70867c9ab43c0`; its observed SHA-256 is
`79af7ed59269715ffdba3f356c986c8b89dda813607ca1d6c9d16997dffe81bc`.
The node uses the pinned `midnightntwrk/midnight-node` image digest recorded in
the [one-checkpoint receipt](native-checkpoint-localnet-receipt.json).

The existing one-checkpoint funded control also passed from a fresh bundle on
the same node. Its circuit, plan and verifier hashes matched the retained
control (`c1f93eaf`, `3ed52fe8`, `3f97f13a`). The control call finalized at
block 64675 with state SHA-256
`9de2bdf23c6b8f5393d485b101ccec194c9169630eba3786598f58b2ebe34546`.
The test rejected a different operation key, a different profile and an
altered public statement before finality.

Run from the issue branch in a worktree. The shared root contains the pinned
toolchains and K7 parameter cache. The command removes only this issue's
generated scratch directory after the run. The funded test submits two new
deployments and calls to the owned development node.

```sh
set -euo pipefail
shared_root="$(cd "$(dirname "$(git rev-parse --git-common-dir)")" && pwd)"
export PATH="$shared_root/build/toolchains/rustup/toolchains/1.100.0-aarch64-apple-darwin/bin:$PATH"
export CARGO_HOME="$shared_root/build/toolchains/cargo"
export CARGO_TARGET_DIR="$shared_root/runtime/target"
export LAKE_CACHE_DIR="$shared_root/.lake/artifact-cache"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
compactc="$shared_root/build/experiments/1647-immediate-merge/compact-bin/compactc"
compact_runtime="$shared_root/build/experiments/1647-immediate-merge/compact-runtime/package"
zkir="$shared_root/build/experiments/1608-zkir/bin/zkir"
scratch="$PWD/build/experiments/1851-funded-two-checkpoints"
rm -rf "$scratch"
mkdir -p "$scratch/keys"
trap 'rm -rf "$scratch"' EXIT

node tests/compact/guarded-two-checkpoints.mjs "$compactc" "$compact_runtime"
lake build noctium Noctium:shared
lake env lean tests/GuardedTwoCheckpoints.lean
lake exe noctium compile tests/GuardedTwoCheckpoints.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output "$scratch/compiled"
"$zkir" mock-compile "$scratch/compiled/GuardedTwoCheckpoints.apply.zkir"
"$zkir" compile "$scratch/compiled/GuardedTwoCheckpoints.apply.zkir" \
  "$scratch/keys/entrypoint.prover" "$scratch/keys/entrypoint.verifier"
NOCTIUM_TWO_CHECKPOINTS_DIR="$scratch/compiled" \
  cargo test --locked --manifest-path runtime/Cargo.toml \
    --no-default-features --features zkir-321 \
    --test native_guarded_two_checkpoints -- --ignored
cargo run --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --bin noctium-bundle -- \
  assemble tests/fixtures/guarded-two-checkpoints-funded/recipe.json "$scratch/bundle"
NOCTIUM_TWO_CHECKPOINTS_FUNDED_NODE=http://127.0.0.1:19944 \
NOCTIUM_TWO_CHECKPOINTS_FUNDED_BUNDLE="$scratch/bundle" \
NOCTIUM_TWO_CHECKPOINTS_FUNDED_PIN=434a3407fc3f9cfc635ad842de8a330109f98156e9038394587eaf3b650d9e30 \
NOCTIUM_TWO_CHECKPOINTS_FUNDED_PARAMETER_CACHE="$shared_root/build/verified-params/ledger-9-zkir-321" \
NOCTIUM_TWO_CHECKPOINTS_FUNDED_EVIDENCE="$scratch/funded-receipt.json" \
  cargo test --locked --manifest-path runtime/Cargo.toml \
    --no-default-features --features localnet,zkir-321 --lib \
    two_guarded_checkpoints_finalize_exact_ordered_writes -- --ignored --nocapture
```

The offline Rust replay checks the emitted plan and circuit SHA-256 values
against the retained funded receipt. For all four guard combinations, the
native write prefixes reach `(1, 0, 0)`, `(1, 2, 0)`, then `(1, 2, 3)`. The
first and second active checkpoints preserve their respective prefix states.
The funded cases also match the receipt marker positions. This part of the
replay uses no node or signer.

The test verifies each changed marker and return against the native relation
before it proves or signs a call. It then checks the proved intent with Ledger 9
strict verification and compares each finalized state with the checked native
prediction. The two cases use different contract addresses. This evidence
qualifies the selected two-checkpoint behavior; other guard combinations retain
the source and offline native checks.
