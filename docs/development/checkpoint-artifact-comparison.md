# Checkpoint operation artifact comparison

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

This page compares Compact 0.38.0 and Noctium artifacts for Ledger 10.1.0.0-rc.2.
The retained Compact compiler metadata and finalized receipt are under
`tests/fixtures/checkpoint-artifact/`.

`NativeCheckpoint.apply` is one selected stateful operation. The Compact source is
`tests/compact/Checkpoint.compact`; the Noctium source is
`tests/NativeCheckpoint.lean`. Both write `firstMark = 1`, optionally checkpoint
when `enabled` is true, write `secondMark = 2`, and return `2`. The existing
Compact runtime test checks both branches. The Noctium funded test proves the
true branch and compares the finalized state with it.

This is a comparison of public bindings and observed behavior, not byte
identity. Compact 0.38.0 at `d542da7d7b9ea109ecf73f44eca43e7bdeedcc56` and
Noctium both emit ZKIR 4 for Ledger 10.1.0.0-rc.2.

| Role | Compact | Noctium |
| --- | --- | --- |
| Source argument | `enabled: Boolean` | Public `enabled: Bool` |
| Proof inputs | `%enabled.0` is an IR `inputs` value | `%input_enabled` and `%input_result` are `public_input` instructions |
| Result | One field output, supplied by a `public_input` instruction | Public `current: Native`, bound to `%input_result` and one field output |
| State | Two exported field cells | Two Native cells in the Impact plan |
| Checkpoint | One `0xff` impact guarded by `enabled` | One `0xff` impact guarded by `%input_enabled` |
| Communication | `do_communications_commitment: true` | `do_communications_commitment: true` |

## State of the evidence

The [Ledger 10 receipt](../../tests/fixtures/checkpoint-artifact/finalized-receipt.json)
records a finalized call of `NativeCheckpoint.apply`. The deployed verifier matches
the verifier in the Noctium bundle.

`checkpoint_binds_the_ordered_native_transcript` runs without a node. It checks
the ordered marker of the emitted circuit and plan and refuses a changed one.

The funded test `checkpoint_bundle_binds_proof_key_and_finalized_call` consumes
a bundle authenticated by its manifest digest. It runs the checker, the prover
and the strict ledger verifier, then finalizes one call. It compares the
deployed verifier with the bundle key and the finalized state with checked
execution. It also requires three refusals:

- the verifier key of the independent `readValue` operation, which is
  `other-operation.verifier` in the fixture directory, as `digest_mismatch`;
- another profile file, as `digest_mismatch`;
- a changed communication commitment of the proved call, as `InvalidProof`.

## Rebuild and compare

Set `COMPACTC` to the Compact 0.38.0 compiler and `COMPACT_MODULES` to the
absolute `node_modules` directory with its Runtime 0.23.0. The reference program
imports the compiled contract from its own directory, so copy it there.

```sh
work=build/experiments/checkpoint-artifact
mkdir -p "$work"
"$COMPACTC" --feature-ledger-10 --skip-zk tests/compact/Checkpoint.compact "$work/compact"
cmp "$work/compact/zkir/apply.zkir" tests/fixtures/checkpoint-artifact/compact-apply.zkir
cmp "$work/compact/compiler/contract-info.json" \
  tests/fixtures/checkpoint-artifact/compact-contract-info.json
ln -s "$COMPACT_MODULES" "$work/node_modules"
cp tests/compact/checkpoint.mjs "$work/"
node "$work/checkpoint.mjs"

lake exe noctium compile tests/NativeCheckpoint.lean --emit ledger --output "$work/native"
NOCTIUM_NATIVE_TEST_ARTIFACTS="$PWD/$work/native" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --test native_checkpoint -- --ignored
```

The Compact source SHA-256 is
`d5c895eb3c25b043df8fae0f5a4742428b45ddf7bb98a3868e22e3393585c4b7`;
its ZKIR is
`b4412636e9a434d932d5907e400476558ae62e497aa75afecc1c779b880d625a`.

## Record the finalized call

One command compiles the contract, makes the keys and runs the funded test on a
disposable node. `PARAMETERS` is a directory with the verified public proof
parameters.

```sh
python3 -B scripts/replay-live-receipts.py --cache PARAMETERS \
  tests/fixtures/checkpoint-artifact/finalized-receipt.json
node tests/compact/checkpoint-artifact.mjs "$work/native" \
  tests/fixtures/checkpoint-artifact/finalized-receipt.json
```

The comparison checks both circuits and the plan, then requires that the record
names this Ledger 10 profile, source, circuit and plan, and an applied
deployment and call that changed the state. It covers one operation. Full
equivalence of the Compact and Noctium artifacts and other entrypoints have
separate acceptance work.
