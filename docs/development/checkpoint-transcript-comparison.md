# Full and prefix-only checkpoint outcomes

This page describes a historical run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands require the
original tool and target versions. The page does not report a current-target result.

This comparison uses two pinned source pairs. `Checkpoint.compact` and
`NativeCheckpoint.lean` write `firstMark = 1`, conditionally checkpoint, then
write `secondMark = 2`. `CheckpointPartial.compact` and
`NativeCheckpointPartial.lean` write `firstMark = 1`, checkpoint, check a
deadline, then write `secondMark` in order from 1 through 128. The timed pair
has an accepted suffix before the deadline and a failing suffix afterward.

Compact 0.36.1 source execution is the oracle for source behavior and ordered
checkpoint presence. Its runtime 0.21.0 returns `firstMark = 1`,
`secondMark = 128` before the deadline. An expired deadline rejects the source
call without returning a new context. Compact source execution does not report
Ledger 9 transaction settlement. The pinned Ledger 9.1.0.1 node is the oracle
for the `TxPartialSuccess` event and its segment map.

## Artifact and receipt bindings

The original full call receipt records a successful `Call` at block 7. The existing native test checks the true and false source guards, an ordered checkpoint marker, the two writes, and a changed-marker rejection. The record test checks the full receipt against a fresh build and the retained result.

The partial receipt retains the serialized pre-state, prefix prediction and full prediction. The offline replay compares the retained bytes and regenerated verifier key, then checks the native statement and guaranteed transcript. The replay checks that the full and prefix predictions differ.

The retained Ledger event at block 139 is `TxPartialSuccess`. Its call segment 1 failed, while funding segment 0 and segment 2 succeeded. The original localnet test confirmed that the private write stayed staged after recovery. The record replay changes the final suffix write from 128 to 127, then changes the communication commitment separately. Both altered statements fail the native checker. The receipt's finalized prefix bytes are unchanged.

## Reproduce

Use Compact compiler 0.36.1 at commit
`7fa3a117c5e7efe9d2c51da04263e5f0b3509144` and Compact runtime 0.21.0.
Set `COMPACTC_0361` to the binary and `COMPACT_RUNTIME_0210` to the package
directory containing `package.json`. Run from the repository root with fresh
paths under `build/experiments/`:

```sh
scratch="$PWD/build/experiments/checkpoint-transcript"
mkdir -p "$scratch"
"$COMPACTC_0361" --skip-zk tests/compact/Checkpoint.compact "$scratch/compact"
"$COMPACTC_0361" --skip-zk tests/compact/CheckpointPartial.compact "$scratch/compact-partial"
mkdir -p "$scratch/node_modules/@midnight-ntwrk"
ln -s "$COMPACT_RUNTIME_0210" "$scratch/node_modules/@midnight-ntwrk/compact-runtime"
ln -s "$scratch/node_modules" "$scratch/compact-partial/node_modules"
cp tests/compact/checkpoint.mjs "$scratch/checkpoint.mjs"
node "$scratch/checkpoint.mjs"
NOCTIUM_COMPACT_RUNTIME_DIR="$COMPACT_RUNTIME_0210" \
  node tests/compact/checkpoint-partial.mjs "$scratch/compact-partial"

lake exe noctium compile tests/NativeCheckpoint.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output "$scratch/full"
lake exe noctium compile tests/NativeCheckpointPartial.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output "$scratch/partial"
"$NATIVE_ZKIR_321" compile "$scratch/partial/NativeCheckpointPartial.apply.zkir" \
  "$scratch/partial/NativeCheckpointPartial.apply.prover" \
  "$scratch/partial/NativeCheckpointPartial.apply.verifier"
NOCTIUM_CHECKPOINT_RECORD_ARTIFACTS="$scratch" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --no-default-features --features zkir-321 --test checkpoint_receipt_replay \
    -- --ignored
```

`NATIVE_ZKIR_321` is the native ZKIR 3.2.1 binary. The bootstrap script of the
current revision builds only the current ZKIR. The receipt comparison uses the
original network's pre-state bytes and the current emitted artifact hashes. It
does not reconstruct the historical signed transaction from its hash. The
retained funded test records the on-chain acceptance and segment settlement.
The offline replay checks source, verifier, statement and exact post-state
correspondence for the recorded partial call.
