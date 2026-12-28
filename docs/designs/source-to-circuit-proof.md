# From source to circuit in one proof

Assessment of 28 December 2026 at `3791729fb`. It changes no code. Theorem statements were read in the source. Nothing was rebuilt and no check was run on Owned.

**Answer.** The middle of the chain exists. For a contract that passes one executable check, a general theorem already runs in both directions from the typed program to the circuit bytes. An ordinary token does not pass that check yet, because it has no rule for `<=` or for `boolNot`. Both ends stay open: the text to the typed program, and Midnight's own code. We estimate 14 nights for a stated class of contracts and about 8 more for the stronger ends.

## 1. The chain today

Two proof families cover the middle, and their gaps differ.

- **Scalar** family: theorems about the lowerer itself, with [`ShippedCertificate`](../../Noctium/Verification/ShippedCertificate.lean) for default files. It has `<` and Poseidon. It has no Bytes32 and no `persistentHash32`.
- **Whole call** family: [`EffectCall.check`](../../proofs/EffectCallExact.lean#L66) reads the final bytes and compares them with the typed program. It has Bytes32, `persistentHash32`, nested maps and conditions. It has no `<`.

| Step | Theorem today | Covers | Only tested, or open |
| --- | --- | --- | --- |
| Source text to typed program | None in general. [`bounded` and `claim`](../../proofs/FoundationSourceBridge.lean#L104) interpret two fixtures independently. | Those two contracts | The [elaborator](../../Noctium/Frontend/Core.lean#L8232) is trusted. The compiler gets the contract through [`evalConstCheck`](../../Noctium/Evaluation.lean#L28), so compiled Lean is trusted too. |
| Helper program to typed program | [`checked_entrypoint`](../../Noctium/Verification/HelperCertificate.lean#L609), both directions | Scalar helpers that pass `inspect` | Helper syntax. A `noctium_contract` such as Owned does not use this step. |
| Pruning | [`pruneEntrypoint_run`](../../Noctium/Passes.lean#L127), an equality | Every entrypoint | Nothing |
| Other passes | [Range](../../Noctium/Verification/RangeDedupKernel.lean#L176) and [assertion](../../Noctium/Verification/RangeDedup.lean#L601) theorems on decoded rows. [`entrypoint_unshared`](../../Noctium/Verification/ReuseApartLedger.lean#L898) for reuse. | Rows that decode. The reuse theorem needs a scope check and two laws of the evaluator. | No proof that every build meets the premises. The whole-call check avoids this, because it reads the final rows. |
| Typed program to ZKIR | [`accepted_entrypoint_run_sound`](../../Noctium/Verification/GenericStateAcceptedSoundness.lean#L30) and [`..._complete`](../../Noctium/Verification/GenericStateConverseCompleteness.lean#L299), rewrites off. For default files, [`checked_bytes_accepted_iff`](../../Noctium/Verification/ShippedGuardedCertificate.lean#L225). | Scalar cells and maps, at most 15 fields | The completeness theorem needs an entrypoint without conditions and returns. |
| Same, whole call | [`iff_source`](../../proofs/EffectCallExact.lean#L392), [`decides`](../../proofs/EffectCallDecides.lean#L189) | [35 cases of effects](../compatibility/compositions.md#state-effects) with Native, Bool, UInt and Bytes32 | No theorem says that the check accepts what the compiler emits. |
| Typed program to Impact, in the circuit | [`effect_agrees`](../../proofs/EffectCallAgree.lean#L935), used by `iff_source` | Same effects. The rows carry the instruction fields that the ledger must run. | Nothing inside the class |
| Typed program to Impact, plan file | [`iff_source`](../../proofs/ConfidentialTokenNativeExact.lean#L413) for token calls. [`fromBytes_nativePlanJson_agrees`](../../Noctium/Verification/ImpactPlanStatementAgreement.lean#L192) for scalar plans. | A ledger that encodes to 12 slots, or scalar plans that pass a match | No plan theorem in the general whole-call family |
| Serialization | The checks parse the exact bytes with [`parseWithLimit`](../../Noctium/Verification/ArtifactBytes.lean#L135). No printer theorem is needed. | Files up to 256 KiB in the whole-call check | That the Rust parser reads the same tree. That Rust builds the ledger program from the plan correctly. |
| Native semantics | None. See the assumptions. | | [`row_checks.rs`](../../scripts/proofs/native/row_checks.rs) and finite runs |

A `check` runs as compiled Lean, so its result for one file is not a kernel theorem. The theorems are.

### Assumptions about Midnight

1. **ZKIR rows.** The pinned ZKIR accepts a row exactly when [`Holds`](../../proofs/ConfidentialTokenNativeSteps.lean#L72) and [`Tested`](../../proofs/ConfidentialTokenNativeSteps.lean#L79) say so.
2. **Ledger instructions.** The ledger VM does what [`decode`](../../proofs/EffectCallMachine.lean#L140) and [`perform`](../../proofs/EffectCallMachine.lean#L222) say. Gas, stack height and size limits are left out. **The file cites `onchain-vm` at commit `a2b3012`. The build now pins `ledger-10.1.0.0-rc.2`, commit `e95ea686c`.** We found no record of a new comparison.
3. **Binding.** The public inputs of an accepted proof are the fields of the program that the ledger runs, on the state it holds. An inactive row does nothing. The whole call commits or nothing does.
4. **Hashes.** Poseidon agrees through [`HashAgreement`](../../Noctium/Verification/NativeRelation.lean#L145). For `persistentHash32` the row model and the source share one function, so agreement with Midnight's function is not even a premise that a reader sees. Collision resistance is separate.
5. **Curve and field.** The modulus is Midnight's. `Coordinates` is a premise of the source-to-circuit direction even for a contract without curves.
6. **Proof system.** It is sound, and the installed key was made from these bytes.
7. **Entering state.** It has an encoding. An accepted call keeps this true. The constructor and deployment are not covered.

If assumptions 1 to 3 hold, the plan file matters for liveness and not for safety: a wrong plan gives a program that the proof does not match.
