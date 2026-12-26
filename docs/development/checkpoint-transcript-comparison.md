# Full and prefix-only checkpoint outcomes

This page records a run with Compact 0.36.1 on
[an earlier target](../guide/README.md#the-target-profile). Its commands need the
revision of that run. Compact 0.38.0 gives the same results.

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

The original full call receipt records a successful `Call` at block 7 and
state SHA-256 `9de2bdf23c6b8f5393d485b101ccec194c9169630eba3786598f58b2ebe34546`.
The existing native test checks the true and false source guards, an ordered
checkpoint marker, the two writes, and a changed-marker rejection. The new
record test checks the full receipt's source, ZKIR and Impact hashes against a
fresh build and checks the state values against the retained result. The
source hash is `bb48ee790ee7ecd75dbf15cc45758837908b5c0ab45551d1df40b962f99621f8`,
the ZKIR hash is `c1f93eaf27fb62a6bd105f878917ddc8e637d371ce7d9e639141c025b0d35754`,
and the Impact hash is `3ed52fe8bbc93e4b8fdf93a0f7c7d4da24af7c764b1fa7de9c018b17fe86d456`.

The partial receipt retains the original serialized pre-state, the exact
prefix prediction and the full prediction digest. Its source, ZKIR and Impact
hashes are respectively `80000c56ad475336c0c04f377c95f8dde71f8f1a89fa6b2eb0d7f403c2ce3f71`,
`7d39bd67af7534f4916dbe97f23e5a3163d0570b901e1e1b2b013fb02bd24a70`,
and `6f8d43e0f32dcb25d557f5ca2670b92c042aa7af05ef62bfc56c3cc6f9e4e084`.
The pinned native tool regenerates a verifier key with SHA-256
`a2f5f45aa0de4f883443825ff713b4055612a9b1238171f82513c8cb4ddfe32e`.
The offline replay compares its complete bytes with the V3 key installed in
the original pre-state. It then checks the native statement, executes the
guaranteed transcript from that pre-state and matches the retained prefix
bytes exactly. The prefix SHA-256 is
`00a6c7d09ac02e95e98c5dd2302cb7bd4b4ef1f244645d28e2934c5c6dfa04b4`.
The full prediction SHA-256 is
`e4ea480f934a26819e93ad042413bd6273bd5b511b9401feb742c0967551bd53`.
The replay checks both digests and confirms the states differ.

The retained Ledger event at block 139 is `TxPartialSuccess`. Its call segment
1 failed; funding segment 0 and segment 2 succeeded. The original localnet
test also confirmed that the private write stayed staged after recovery. The
record replay changes the final suffix write from 128 to 127, then changes the
communication commitment separately. Both altered statements fail the
native checker. The receipt's finalized prefix bytes are unchanged.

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
