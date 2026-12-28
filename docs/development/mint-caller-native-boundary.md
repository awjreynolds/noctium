# Mint caller native boundary

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The compiler emits the caller's checked `claimContractCall` operation at JSON
row 3. For an accepted two-call link, the Lean model connects the source
claim to the mint call's address, entry hash and public commitment.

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

## Callee failure

The [rollback theorem](../../proofs/ConfidentialTokenMintPairRollback.lean)
starts with an admitted review, a fresh intent identifier and matching inputs.
The source caller succeeds and emits the expected claim. If the source mint
entry returns an error, the pair has no commit and the settled snapshot
equals the entering snapshot, including both contracts and the spent IDs.
The overflow example satisfies those premises together, even with an
accepting host decision. The model takes the review and initial snapshot as
inputs. This result covers source settlement and does not authenticate a
ledger receipt.

## Ordered calls and selected observations

`ConfidentialTokenMintComposition.lean` models the two-call case of
`runtime/src/assembly.rs::composition_parents`. Distinct commitments and
two empty claim lists give two independent calls. A link requires a single
matching claim from the first call, no claims from the second and distinct
addresses. The checker rejects a reversed link, duplicate commitments,
extra claims, reentry and changes to any of the three matching fields.

`successful_composition_binds_source_claim` starts with a valid caller
request, an accepted mint `NativeTrace` and a successful link in this model.
The theorem relates the evaluated claim to the supplied callee address,
the hash of the mint entry name and the commitment at index 1 in the
checked public inputs. The compiler-row result still requires successful
production lowering.

`two_run_selected_observation` compares two accepted links with equal
caller targets, claim digests and authorized mint releases. The proof
derives equality of the checked commitment fields and of the selected
observations. These cover the parent indices, caller claim, public
commitment and accepted callee release. They exclude timing, fees,
failures, proof bytes and other ledger fields.

## Offline native replay

These generated plan hashes belong to the earlier Ledger 9 / ZKIR 3.2.1 replay. The current retained mint fixture has Impact SHA-256 `d064281e5d7e2085246351c85379a8190086e481725df30442055bdb9fa1385b`, recorded in [the 26 December mint replay record](mint-replays-2026-12-26.json).

The earlier replay's plan hashes were:

- Caller `OpenZeppelinPort.TokenMinter.claimMint.impact.json`:
  `3d5b6095c1ebf074d89a51ed1e147ce766d15f9c0625820ee0a00e8a75dd11d9`
- Callee `OpenZeppelinPort.ConfidentialToken.mint.impact.json`:
  `665f043814838dcfcbb6d2b9092c28618745745a5d45f3052252346cedf1c0b0`

Run the full source-first proof, axiom scan and native replay with:

```sh
scripts/proofs/replay-mint-caller-native.sh
```

For changes confined to the Rust integration test, use
`scripts/proofs/replay-mint-caller-native.sh --native-only`. This builds the
compiler and generates both plans from source. It runs the Rust parent
resolver and skips the isolated Lean proof build, axiom scan and
cross-language comparison. Use the default command for proof evidence.

The script runs the following Rust check with fresh temporary artifacts.

```sh
NOCTIUM_MINT_BINDING_ARTIFACTS="$artifacts" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
    --test confidential_token \
    confidential_token_mint_binds_recipient_and_amount_across_calls \
    -- --ignored --exact --nocapture
```

The script writes OLEANs and fresh caller/callee artifacts beneath a unique
`build/experiments/mint-caller-native.*` directory and removes that directory on
exit. Both modes reuse the Lake and Cargo caches.

The Rust test checks both circuits, assembles the caller and mint, and
rejects a changed recipient or amount. It also decodes and re-encodes both
public offers and the ordered draft. Truncated bytes fail decoding.
Reversing the offers, changing the target route or changing the mint
commitment fails draft construction. The native selector check changes the
entry name from `mint` to `burn` in the public offer, keeping the callee
address and communication commitment fixed. The changed bytes round-trip
and form a standalone draft. The original caller no longer selects this
call, and combining both offers returns `InvalidIntent`. Standalone draft
construction does not authorize execution of the renamed entry.

## Comparing decoded offers with Lean

The default and linked replays compare eight two-call inputs.
The [Rust test](../../runtime/src/assembly/mint_parent_replay.rs) decodes
the four public offers from the fresh integration test. It partitions the
linked pair and each changed callee, then runs `composition_parents` on
the following pairs of typed calls.

| Pair | Parent indices |
| --- | --- |
| Caller and mint | No parent for the caller, parent 0 for the mint |
| Mint and a second mint with a distinct commitment | Neither has a parent |
| Reversed pair, changed selector, changed commitment, duplicate commitment, reentry, changed target | Rejected |

The [Lean replay](../../scripts/proofs/MintParentReplay.lean) checks the
source entry hashes and matching claim, reconstructs each variation from
the linked pair, and compares the Rust results with `compositionParentsTwo`.
Each call includes every claim from both guaranteed and fallible transcripts.
Both checks ignore the first element of the native claim tuple. The comparison
uses the target address, entry hash and communication commitment.

The independent pair reuses the same address. The reentry and changed-target
cases change an address after decoding. These controls exercise the parent
resolver only. The full partitioner separately checks caller context and
state continuity. Scratch files are removed when the replay exits.

## Limits

The model takes the offer addresses, callee entry hash and caller
commitment as inputs.
The native test exercises Rust decoding and offer assembly. The Lean proof
does not verify those implementations, authenticate the offer headers, or
prove ledger acceptance. A link between equal commitments supplies no
proof of equal private recipients and amounts. Such an inference would
require a separate argument about encoding and collision resistance.
