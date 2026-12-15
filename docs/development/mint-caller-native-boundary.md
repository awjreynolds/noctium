# Mint caller native boundary

This local slice binds the source caller's checked `claimContractCall` operation
to the exact JSON operation row emitted by the compiler. It keeps the caller's
visible target, selector and commitment tuple separate from proof of the mint
callee's private preimage.

The worktree started from local Big Bang HEAD `c874c22f`. The proof source SHA256
is `9335df545dba6453b295394cf94335f4727e42afce1a44c0c35ac1cf2d9e777c`.
The final replay script SHA256 is
`14fcf741ecb6753d9349c9b829701966aa3a35da303e68c11d923ee82a8c8783`.

## Lean boundary

`ConfidentialTokenMintCallerNative.lean` starts from
`TokenMinter.claimMint`, prunes the entry as the compiler does, and proves the
fourth lowered operation is the source `claimContractCall`. It proves the plan
passed `Impact.lower` validation, then conditionally proves that any successful
`Zkir.lowerPrunedEntrypoint` result returns this same plan. The condition matters:
Lean does not establish total success of the ZKIR relation validator here. The
fresh compiler run below observed a successful wrapper result by emitting the
caller artifact.

The proof also shows that the production native plan JSON's `operations` field
contains `nativeOperationsJson` for this plan, and that row 3 serializes the
source claim operation. The source evaluator gives the visible tuple
`(target, mintSelector, digest)`. Separate source controls reject a changed
target, selector or commitment tuple. A source pair-model control rejects the
swapped caller/callee order.

## Offline native replay

The fresh-artifact replay passed at runner SHA256
`309e1052f6c5edc6a3b58c2b30472576f73c30518f3a29a4bf806f8ff10dfbc2`.
It built a 64-module isolated proof closure, scanned 12 theorem roots with no
axioms outside `[propext, Classical.choice, Quot.sound]`, emitted
the caller and callee plans, and passed
`confidential_token_mint_binds_recipient_and_amount_across_calls` with 1 passed,
0 failed. The final runner adds `caller_source_claim_effect` as a 13th axiom
root. That unchanged `actual_effects.2.1` theorem was separately scanned from
the earlier source-first OLEAN at
`build/experiments/caller-native-proof.ICu4VJ/oleans` and reported only
`[propext]`. That temporary OLEAN directory will be removed after review. The
final runner's syntax check passed. Its artifact generation and Rust test
command are unchanged from the successful full replay.

The generated plan JSON hashes from the successful replay were:

- Caller `OpenZeppelinPort.TokenMinter.claimMint.impact.json`:
  `3d5b6095c1ebf074d89a51ed1e147ce766d15f9c0625820ee0a00e8a75dd11d9`
- Callee `OpenZeppelinPort.ConfidentialToken.mint.impact.json`:
  `665f043814838dcfcbb6d2b9092c28618745745a5d45f3052252346cedf1c0b0`

The replay summary transcribed from completed tool output is retained temporarily at
`build/experiments/mint-caller-native-review.log` for independent review.

Run the full source-first proof, axiom scan and native replay with:

```sh
scripts/proofs/replay-mint-caller-native.sh
```

The script runs this Rust check with its fresh temporary artifact directory:

```sh
NOCTIUM_MINT_BINDING_ARTIFACTS="$artifacts" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
    --no-default-features --features zkir-321 --test confidential_token \
    confidential_token_mint_binds_recipient_and_amount_across_calls \
    -- --ignored --exact --nocapture
```

The script writes OLEANs and fresh caller/callee artifacts beneath a unique
`build/experiments/mint-caller-native.*` directory and removes that directory on
exit. It reuses `.lake/` and `runtime/target/` caches. The only retained project
changes are the proof source, replay script and this focused note.

The Rust test decodes the fresh JSON with serde, checks the caller and mint
circuits, accepts the caller claim followed by the matching mint, and rejects
caller executions with a changed recipient or amount. It asserts the successful
caller-to-mint call relation. It does not submit a reversed call list or mutate
the native selector or route as integration negatives. Those negatives exist in
the Lean source tuple and source pair model only.

## Limits

The Lean proof does not formalize Rust serde decoding or `CompositionOffer`
assembly. The native replay exercises those Rust paths as an integration test;
it does not make their code a Lean theorem.

The proof does not establish equality of the caller and callee private
preimages. To connect this boundary to a mint `NativeTrace`, a later proof needs
to relate the decoded caller row to the accepted Rust call tree, bind the
caller target and selector to the actual callee address and mint entrypoint,
and relate both uses of the commitment to the same recipient and amount. A
commitment alone does not reveal its preimage. Any inference from equal digests
to equal private arguments also needs an explicit canonical-encoding and
collision-resistance assumption. No such assumption is introduced here.
