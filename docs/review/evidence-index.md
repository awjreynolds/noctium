# Evidence index

This index describes commit `28361bcceb9dd8cb9e77f92d4866898a8c89cb5b`. Claim IDs come from [scope](scope.md#claims-offered).

Theorems were opened in the source at that commit. They were **not rebuilt** for this pack. A theorem's presence in source does not confirm kernel acceptance on a reviewer's machine. Receipts marked **historical** come from an earlier revision and do not qualify the current commit.

## Theorems

### Private claim

| Claim | Theorem | What it states |
| --- | --- | --- |
| C1 source behavior | `eligible_claim_correct` in [PrivateClaim.lean](../../proofs/PrivateClaim.lean) | A canonical, eligible, unspent claim returns the nullifier, records it, preserves other entries and refuses an immediate replay. |
| C1 native to source | `decoded_execution_sound` in [PrivateClaimNativeState.lean](../../proofs/PrivateClaimNativeState.lean) | Any decoded native execution gives the source result and matching state under `HashAgreement`. |
| C1 source to native | `decoded_execution_complete` in [PrivateClaimNativeState.lean](../../proofs/PrivateClaimNativeState.lean) | An eligible canonical source input has a decoded native execution. |
| C1 native replay | `native_replay_rejected` in [PrivateClaimNativeState.lean](../../proofs/PrivateClaimNativeState.lean) | The modeled plan rejects a nullifier already marked spent. |
| C1 artifact bytes | `concrete_preservation`, `concrete_complete` in [PrivateClaimArtifacts.lean](../../proofs/PrivateClaimArtifacts.lean) | Carries the execution results to bytes covered by a certificate. |
| C2 source privacy | `successful_public_observations_equal` in [PrivateClaim.lean](../../proofs/PrivateClaim.lean) | Two successful source claims with the same root, campaign, nullifier and prior state have the same outputs and next state. |
| C2 native privacy | `decoded_obligation` in [PrivateClaimNativePrivacy.lean](../../proofs/PrivateClaimNativePrivacy.lean) | Decoded artifacts meet the declared two-run observation condition. |
| C2 artifact privacy | `concrete_privacy` in [PrivateClaimArtifacts.lean](../../proofs/PrivateClaimArtifacts.lean) | Carries that condition to certified bytes. |

### Bounded scalars and guarded witness

| Claim | Theorem | What it states |
| --- | --- | --- |
| C3 | `soundness`, `completeness` in [BoundedScalarsOperation.lean](../../proofs/BoundedScalarsOperation.lean) | Source and native executions agree for certified bytes. Inputs and prior total stay within the stated limits. |
| Related example | `source_native_iff` in [GuardedWitnessOperation.lean](../../proofs/GuardedWitnessOperation.lean) | Source success is equivalent to modeled native acceptance for the checked guarded operation. |

### Confidential token

| Claim | Theorem | What it states |
| --- | --- | --- |
| C4 mint, native to source | `native_to_source` in [ConfidentialTokenMintSoundness.lean](../../proofs/ConfidentialTokenMintSoundness.lean) | A satisfying decoded mint, with matching account and supply reads, yields the source operation. |
| C4 mint, both directions | `mint_equivalence` in [ConfidentialTokenMintCompleteness.lean](../../proofs/ConfidentialTokenMintCompleteness.lean) | Source success is equivalent to a matching native witness under history, supply and oracle-law premises. It does not run the Impact plan. `mint_preservation` in [ConfidentialTokenMintPreservation.lean](../../proofs/ConfidentialTokenMintPreservation.lean) covers the transcript, plan execution and successor. |
| C4 mint processor | `packed_mint` in [ConfidentialTokenMintProcessorStatement.lean](../../proofs/ConfidentialTokenMintProcessorStatement.lean) | One accepted model of the processor satisfies the relation, binding and transition under explicit premises. |
| C4 mint history | `accounting`, `replay_after` in [ConfidentialTokenMintPairHistory.lean](../../proofs/ConfidentialTokenMintPairHistory.lean) | Modeled histories keep issuance and supply totals and refuse an intent already used. |
| C4 mint observer | `committed_two_run_iff` in [ConfidentialTokenMintChainPrivacy.lean](../../proofs/ConfidentialTokenMintChainPrivacy.lean) | Characterizes equality of the declared chain observations for two commits. It does not hide public supply changes. |
| C4 burn, native to source | `native_to_source` in [ConfidentialTokenBurnSoundness.lean](../../proofs/ConfidentialTokenBurnSoundness.lean) | A satisfying burn circuit and accepted plan yield the matched source result. |
| C4 burn, both directions | `iff_source` in [ConfidentialTokenBurnSoundness.lean](../../proofs/ConfidentialTokenBurnSoundness.lean) | Source success is equivalent to the existence of a satisfying witness and accepted plan. |
| C5 delegated burn, source to native | `checked_execution` in [ConfidentialTokenBurnFromFullSuccessor.lean](../../proofs/ConfidentialTokenBurnFromFullSuccessor.lean) | Starts from source success and successful witness preparation and gives native execution facts. |
| C5 delegated burn, native to source (`5c4452d0`) | `native_to_source` in [ConfidentialTokenBurnFromSoundness.lean](../../proofs/ConfidentialTokenBurnFromSoundness.lean) | A satisfying assignment and accepted plan yield recovered arguments, a successful source call and the encoded successor. |
| C5 delegated burn, both directions (`5c4452d0`) | `iff_source` in [ConfidentialTokenBurnFromExact.lean](../../proofs/ConfidentialTokenBurnFromExact.lean) | A satisfying assignment and accepted plan exist exactly when the matching ledger read and source call succeed. Plan operands come from the hand-written map `Recover.wires`. |
| C5 related native facts | `checked_burn` in [ConfidentialTokenBurnFromNativeProgram.lean](../../proofs/ConfidentialTokenBurnFromNativeProgram.lean) | Starts from a satisfying assignment and gives debit facts, given a matching owner key and agreeing incoming escrow copies. It does not conclude source success. |
| Total supply | `native_sound_arbitrary`, `native_complete` in [ConfidentialTokenTotalSupplyNative.lean](../../proofs/ConfidentialTokenTotalSupplyNative.lean) | `native_sound_arbitrary` relates the read and returned supply to the source state. `native_complete` only builds a circuit witness for a bounded supply. `complete_for_encoded_state` in the same file starts from the encoded state. |
| Transfer, source only | `successful_transfer_conserves_authenticated` in [ConfidentialTokenTransferOperation.lean](../../proofs/ConfidentialTokenTransferOperation.lean) | Relates a successful source transfer to conserved amounts under key, ciphertext and curve premises. |
| Approve, source only | `approve_establishes_agreement` in [ConfidentialTokenApproveOperation.lean](../../proofs/ConfidentialTokenApproveOperation.lean) | A successful source approval gives owner and spender copies of the same amount. |
| Escrow, source only | `escrow_history_conservation` in [ConfidentialTokenEscrowConservation.lean](../../proofs/ConfidentialTokenEscrowConservation.lean) | Relates liquid, reserved and spent amounts over the defined history. |

`iff_source` in [ConfidentialTokenApproveNative.lean](../../proofs/ConfidentialTokenApproveNative.lean) and [ConfidentialTokenTransferNative.lean](../../proofs/ConfidentialTokenTransferNative.lean), added at `e136c24b`, relates `approve` and `transfer` to their emitted circuits and plans in both directions. Its [premises and limits](../development/confidential-token.md#token-call-equivalence) are listed in the token guide.

`iff_source` in [ConfidentialTokenRegisterNative.lean](../../proofs/ConfidentialTokenRegisterNative.lean), [ConfidentialTokenSweepNative.lean](../../proofs/ConfidentialTokenSweepNative.lean) and [ConfidentialTokenTransferFromNative.lean](../../proofs/ConfidentialTokenTransferFromNative.lean), added at `f0cb7996`, does the same for `registerWithKey`, `sweep` and `transferFrom`, with the same premises. These three calls have no theorem about conserved amounts. For the other read and helper entrypoints, this pack found no operation theorem to offer.

### Registry and vault

| Claim | Theorem | What it states |
| --- | --- | --- |
| C6 eligibility | `verified_iff`, `funded_iff` in [EligibilityEscrowPair.lean](../../proofs/EligibilityEscrowPair.lean) | Verified evidence exists exactly when the request is eligible. The funded attempt commits only with that evidence and the matching child. |
| C6 linked behavior | `progress`, `preservation`, `refusal`, `replay_refused` in [EligibilityEscrowLinkedFunctional.lean](../../proofs/EligibilityEscrowLinkedFunctional.lean) | Enabled calls commit, commits satisfy the postcondition, disabled calls leave state unchanged and later attempts reject. All assume `Scope`: a locked amount above zero and below 2^64, with hash and context agreement. They say nothing about an empty vault. |
| C6 registry | `soundness`, `completeness`, `replay_rejected` in [EligibilityRegistryOperation.lean](../../proofs/EligibilityRegistryOperation.lean) | Relates registry authorization to native execution under hash agreement and refuses reuse. |
| C6 atomic model | `committed`, `unchanged` in [AtomicPair.lean](../../Noctium/Verification/AtomicPair.lean) | A modeled commit applies both successors. A modeled refusal changes neither. |

### SDK

| Claim | Theorem | What it states |
| --- | --- | --- |
| C7 scalar | `soundness`, `completeness` in [SDKScalarOperation.lean](../../proofs/SDKScalarOperation.lean) | Source and native outcomes agree for checked artifacts. |
| C7 pair witness | `soundness`, `completeness` in [SDKPairWitnessOperation.lean](../../proofs/SDKPairWitnessOperation.lean) | Same relation for the pair provider. |
| C7 pair arguments | `soundness`, `completeness` in [SDKPairArgumentsOperation.lean](../../proofs/SDKPairArgumentsOperation.lean) | Also requires a matching communication header for native-to-source reasoning. |
| C7 pair caller | `soundness`, `completeness` in [SDKPairCallerOperation.lean](../../proofs/SDKPairCallerOperation.lean) | Covers route, selector and digest inspection under hash agreement. It does not execute the callee. |
| C7 inspection | `soundness`, `completeness` in [SDKConstructorInspectOperation.lean](../../proofs/SDKConstructorInspectOperation.lean) | Covers the initialized amount and one-time inspection flag. |
| C7 constructor | `soundness`, `completeness` in [SDKInitializerOperation.lean](../../proofs/SDKInitializerOperation.lean) | Relates `UInt16` source initialization to the host-state model. |
| C8 receipt | `published_iff`, `recovery_iff` in [SDKReceiptIdentity.lean](../../proofs/SDKReceiptIdentity.lean) | Publication requires consistent accepted observations. Recovery requires the same inclusion snapshot. |
| C8 finality | `post_commit_iff`, `authorized_commit_retries_once` in [SDKFinality.lean](../../proofs/SDKFinality.lean) | Defines accepted commit evidence and retry behavior. |
| C8 lost reply | `lost_then_retry` in [SDKCommitRecovery.lean](../../proofs/SDKCommitRecovery.lean) | A later retry finds the original applied write and receipt under the stated store model. |

## Artifacts, receipts and revisions

| Claim | Record | Source revision | Status and limits |
| --- | --- | --- | --- |
| C1, C2 | [Current development deployment](../../tests/private-claim-current.json), [ledger review](../development/private-claim-ledger-review-2026-12-18.json) | `9d12ae53614e70f1e7179397e6c05ce2f3ed65e1` | **Historical.** The example source is unchanged at the pack commit, but [Noctium/](../../Noctium) changed. `releaseApproved` is false. |
| C1, C2 | [First deployment join](../../tests/private-claim-deployment-evidence.json) | `925164d0e17d994038d77d3b2b71c410619557d3` | **Historical.** The example source has since changed. |
| C1 | [Restored audits](../../tests/private-claim-restored.json) | Restores the deployment in the current development record | **Historical.** Audits at heights 60, 81 and 102. |
| C1, C8 | [Retained private receipts](../development/private-claim-receipts-2026-12-18.json) | See the record | **Historical.** The runbook joins this record and related recovery reports. |
| C3 | [Funded bounded call](../development/bounded-scalars-funded-receipt.json) | `90eb9672648abb9147d3a344e83682e3a8b344b0` | **Historical.** Inclusion at block 8. |
| C3 | [Cold offline replay](../development/bounded-scalars-cold-proof-replay.md) | `a275680540164310e554aea9ccc4f93ffdfe93ad` | **Historical.** The source file is unchanged. One physical host. |
| C4 | [Mint case](../development/confidential-token-mint-case.json) | Basis `f7f6c824bb80eff9558a12164f612aa2f3b502c7` | **Historical basis.** Status `pending_exact_head_replay`. |
| C4 | [Mint replays](../development/mint-replays-2026-12-18.json) | `1c5f6cc0e2db3860641800f6cb70df0f5c334c57` | **Historical.** Token and composition source files are unchanged. The non-funded record says `pending_funded_observer`. |
| C4 | [Funded mint receipts](../development/funded-mint-receipts.json) | `97ef212b708b0e84f789bf93b53eff2e7246bc44` | **Historical.** The token source has since changed. |
| All token entrypoints | [Sixteen-entrypoint localnet scenario](../../tests/confidential-token-localnet-evidence.json) | `ca520fcf3c119229b0018c156b18ad185afcde9e` | **Historical.** The token source has since changed. The record excludes compiler, privacy and production qualification. |
| C6 | [First funded escrow](../development/eligibility-escrow-funded-receipt.json) | `c29220527b21b45497fd93790138d20ef8088a5e` | **Historical.** Composition source is unchanged. |
| C6 | [Second funded escrow](../development/eligibility-escrow-funded-4ed93393.json) | `4ed933939862cdeddde18a25352bd3db157236df` | **Historical.** Composition source is unchanged. |
| C6 | [Third funded escrow](../development/eligibility-escrow-funded-bd1a92cc.json) | `bd1a92cc3e4587c5e75fedc34c5351374d552453` | **Historical.** Composition source is unchanged. |
| C7 | [SDK policy reviews](../development/sdk-policy-reviews.json) | `22a96a09fda12195f8cd85513674a8a4983e15d0` | **Historical agent reviews.** `releaseApproved` is false. |
| C7, C8 | [Linux SDK results](../development/typescript-sdk-replay.md#linux-qualification-results) | `4d48d5bf1be12caf516765de56a10f61841320b9` and `26ec4aef01247c343c9f26eb1f7789ad246a15ba` | **Historical.** `ScalarWitness.claim` only. |
| C7, C8 | [Composed SDK call](../development/sdk-pair-composed-call.json), [pair finality](../development/sdk-pair-finality.json), [private pair finality](../development/sdk-private-pair-finality.json) | Not recorded in the files | **Unassigned revision.** Confirm the source before use as release evidence. |
| Maintenance | [Upgrade and lock](../development/sdk-staged-upgrade.json), [prepared submission](../development/sdk-staged-upgrade-prepared.json) | Not recorded in the files | **Unassigned revision.** Development ledger only. No theorem offered. |

## Claims without enough evidence

- Release readiness of any operation or operation set
- Native ledger correspondence for `_move` and `clearMemos`
- Derivation of the `burnFrom` map from circuit wires to plan operands. The [map is written by hand and checked](../development/confidential-token.md#delegated-burn-equivalence).
- General Rust processor agreement with the Lean models
- Reproducibility by independent builders on separate machines
- Physical iOS or Android operation
- Privacy of proof bytes, timing, fees, logs or network traffic
- Security against a dishonest ledger node or compromised JavaScript host
