# Checkpoint operation artifact comparison

`NativeCheckpoint.apply` is one selected stateful operation. The Compact source is
`tests/compact/Checkpoint.compact`; the Noctium source is
`tests/NativeCheckpoint.lean`. Both write `firstMark = 1`, optionally checkpoint
when `enabled` is true, write `secondMark = 2`, and return `2`. The existing
Compact runtime test checks both branches. The Noctium funded test proves the
true branch and verifies the resulting finalized state.

This is a comparison of public bindings and observed behavior, not byte
identity. Compact 0.36.1 (commit `7fa3a117c5e7efe9d2c51da04263e5f0b3509144`)
emits ZKIR 3.1. Noctium commit `6cde142bf6fabe69c5f7921464ce251b24404f0e`
selects the Ledger 9 ZKIR 3.2.1 profile and emits ZKIR 3.2.

| Role | Compact 3.1 | Noctium selected 3.2.1 |
| --- | --- | --- |
| Source argument | `enabled: Boolean` | Public `enabled: Bool` |
| Proof inputs | `%enabled.0` is an IR `inputs` value | `%input_enabled` and `%input_result` are `public_input` instructions |
| Result | One field output, supplied by a `public_input` instruction | Public `current: Native`, bound to `%input_result` and one field output |
| State | Two exported field cells | Two Native cells in the Impact plan |
| Checkpoint | One `0xff` impact guarded by `enabled` | One `0xff` impact guarded by `%input_enabled` |
| Communication | `do_communications_commitment: true` | `do_communications_commitment: true` |

The checked fixture files `compact-contract-info.json` and `compact-apply.zkir`
are byte-for-byte output from the pinned Compact compiler. The compact source
SHA-256 is `38babddd3b317ee651a171cb29d2255961aec3a284106065fd72865a823141be`;
the emitted IR SHA-256 is
`743640102b4ad7e07fd44ad4a2719e1fd58b3b5b36a328d996edbae99c471099`.
The comparison script checks these roles against freshly emitted Noctium IR
and the retained funded receipt.

## Rebuild and check

Run from a checkout of the recorded Noctium commit. Set `COMPACTC_0361` to the
official Compact 0.36.1 binary and `NATIVE_ZKIR_321` to the pinned native ZKIR
binary built by `scripts/zkir/bootstrap-native.mjs --version 3.2.1`. The native
binary SHA-256 is
`0acb4a68adea80f679fd3f2b10626d73a1f4b8267934656fea21f8ac80871fa8`.
The funded runtime test acquires official K7 proving parameters through its
public parameter cache.

```sh
"$COMPACTC_0361" --version
"$COMPACTC_0361" tests/compact/Checkpoint.compact build/experiments/checkpoint-artifact/compact
cmp build/experiments/checkpoint-artifact/compact/zkir/apply.zkir tests/fixtures/checkpoint-artifact/compact-apply.zkir
cmp build/experiments/checkpoint-artifact/compact/compiler/contract-info.json tests/fixtures/checkpoint-artifact/compact-contract-info.json

lake exe noctium compile tests/NativeCheckpoint.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --emit ledger \
  --output build/experiments/checkpoint-artifact/compiled
mkdir -p build/experiments/checkpoint-artifact/keys
"$NATIVE_ZKIR_321" compile \
  build/experiments/checkpoint-artifact/compiled/NativeCheckpoint.apply.zkir \
  build/experiments/checkpoint-artifact/keys/entrypoint.prover \
  build/experiments/checkpoint-artifact/keys/entrypoint.verifier
cargo +1.100.0 run --manifest-path runtime/Cargo.toml --locked \
  --no-default-features --features zkir-321 --bin noctium-bundle -- \
  assemble tests/fixtures/checkpoint-artifact/recipe.json \
  build/experiments/checkpoint-artifact/bundle
node tests/compact/checkpoint-artifact.mjs \
  build/experiments/checkpoint-artifact/compiled \
  tests/fixtures/checkpoint-artifact/finalized-receipt.json \
  build/experiments/checkpoint-artifact/bundle
```

The retained receipt pins the source, emitted IR, Impact plan, profile,
verifier key and manifest SHA-256. The expected Noctium hashes are source
`bb48ee790ee7ecd75dbf15cc45758837908b5c0ab45551d1df40b962f99621f8`,
IR `c1f93eaf27fb62a6bd105f878917ddc8e637d371ce7d9e639141c025b0d35754`,
plan `3ed52fe8bbc93e4b8fdf93a0f7c7d4da24af7c764b1fa7de9c018b17fe86d456`,
verifier key `3f97f13a5fa2869aa13a2e4ece9037ac0cd79cb0bf2c06528eccf05b3d3b9584`,
and manifest `a61b5888f483bc44657f428323c3c1890faf822103e2f556e6b6040179efd7d6`.
The recipe consumes the existing public Ledger 9 parameters in
`tests/deployment57-public/ledger.params` and retained native toolchain
provenance. The key file is regenerated from the retained circuit and
official K7 parameter file.

## Funded proof and rejection checks

The ignored Rust test
`checkpoint_bundle_binds_proof_key_and_finalized_call` consumes a bundle
authenticated by the expected manifest digest. It runs the Noctium checker,
prover and Ledger 9 strict verifier, then finalizes one call. It compares the
deployed V3 verifier to the bundle key and the finalized state to checked
execution. The call at block 49804 has transaction ID
`62cb687b2cd722f4162d4a6b214faa6c98ee1973217c3f881e67d92d4b99f8e7`.
The state SHA-256 is
`9de2bdf23c6b8f5393d485b101ccec194c9169630eba3786598f58b2ebe34546`.

The same test replaces the verifier payload with the independent `readValue`
operation's public verifier key and replaces the selected profile payload with
the default profile. Both fail bundle authentication with `digest_mismatch`.
It also changes the proved call's public communication commitment before
Ledger 9 verification. The verifier reports `InvalidProof`; the unmodified
call succeeds. The replacement key is retained only as a focused rejection
fixture. It has the same 1,353-byte encoded length as the selected key and
SHA-256 `a376621c6915f53ad3276a5231976c1bda7d192f1b8f4f03e96c1eba5e578f15`.

To repeat the funded check against a controlled, funded local node and public
K7 parameter cache:

```sh
NOCTIUM_CHECKPOINT_ARTIFACT_NODE=http://127.0.0.1:19944 \
NOCTIUM_CHECKPOINT_ARTIFACT_BUNDLE="$PWD/build/experiments/checkpoint-artifact/bundle" \
NOCTIUM_CHECKPOINT_ARTIFACT_PIN=a61b5888f483bc44657f428323c3c1890faf822103e2f556e6b6040179efd7d6 \
NOCTIUM_CHECKPOINT_ARTIFACT_PARAMETER_CACHE=/path/to/public-parameter-cache \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --no-default-features --features localnet,zkir-321 --lib \
    checkpoint_bundle_binds_proof_key_and_finalized_call -- --ignored --nocapture
```

The receipt records the finalized deployment and call, compiler revision,
selected profile, artifact hashes and all three rejection results. It records
one operation and one funded node. Full Compact/Noctium artifact equivalence
and other entrypoints have separate acceptance work.
