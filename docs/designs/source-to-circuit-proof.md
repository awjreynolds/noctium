# From source to circuit in one proof

Assessment of 28 December 2026 at `3791729fb`. Theorem statements were read in the source. The proofs were not rebuilt.

**Answer.** The middle of the chain exists. For a contract that passes one executable check, a general theorem already runs in both directions from the typed program to the circuit bytes. An ordinary token does not pass that check yet, because it has no rule for `<=` or for `boolNot`. Both ends stay open: the text to the typed program, and Midnight's own code. We estimate 10 nights for a stated class of contracts and about 8 more for the stronger ends.

## 1. The chain today

Two proof families cover the middle, and their gaps differ.

- **Scalar** family: theorems about the lowerer itself, with [`ShippedCertificate`](../../Noctium/Verification/ShippedCertificate.lean) for default files. It has `<` and Poseidon. It has no Bytes32 and no `persistentHash32`.
- **Whole call** family: [`EffectCall.check`](../../proofs/EffectCallExact.lean#L66) reads the final bytes and compares them with the typed program. It has Bytes32, `persistentHash32`, nested maps and conditions. It has no `<`.

| Step | Theorem today | Covers | Only tested, or open |
| --- | --- | --- | --- |
| Source text to typed program | None in general. [`bounded` and `claim`](../../proofs/FoundationSourceBridge.lean#L104) interpret two fixtures independently. | Those two contracts | The [elaborator](../../Noctium/Frontend/Core.lean#L8232) is trusted. The compiler gets the contract through [`evalConstCheck`](../../Noctium/Evaluation.lean#L28), so compiled Lean is trusted too. |
| Pruning | [`pruneEntrypoint_run`](../../Noctium/Passes.lean#L127), an equality | Every entrypoint | Nothing |
| Other passes | [Range](../../Noctium/Verification/RangeDedupKernel.lean#L176) and [assertion](../../Noctium/Verification/RangeDedup.lean#L601) theorems on decoded rows. [`entrypoint_unshared`](../../Noctium/Verification/ReuseApartLedger.lean#L898) for reuse. | Rows that decode. Reuse needs a scope check and two evaluator laws. | No proof that every build meets the premises. The whole-call check reads the final rows, so it needs none of them. |
| Typed program to ZKIR | [`accepted_entrypoint_run_sound`](../../Noctium/Verification/GenericStateAcceptedSoundness.lean#L30) and [`..._complete`](../../Noctium/Verification/GenericStateConverseCompleteness.lean#L299), rewrites off. For default files, [`checked_bytes_accepted_iff`](../../Noctium/Verification/ShippedGuardedCertificate.lean#L225). | Scalar cells and maps, at most 15 fields | The completeness theorem needs an entrypoint without conditions and returns. |
| Same, whole call | [`iff_source`](../../proofs/EffectCallExact.lean#L420), [`decides`](../../proofs/EffectCallDecides.lean#L189) | [The listed effects](../compatibility/compositions.md#state-effects) with Native, Bool, UInt and Bytes32 | No theorem says that the check accepts what the compiler emits. |
| Typed program to Impact, in the circuit | [`effect_agrees`](../../proofs/EffectCallAgree.lean#L935), used by `iff_source` | Same effects. The rows carry the instruction fields that the ledger must run. | Nothing inside the class |
| Typed program to Impact, plan file | [`iff_source`](../../proofs/ConfidentialTokenNativeExact.lean#L413) for token calls. [`fromBytes_nativePlanJson_agrees`](../../Noctium/Verification/ImpactPlanStatementAgreement.lean#L192) for scalar plans. | A ledger that encodes to 12 slots, or scalar plans that pass a match. [`accepted_builds`](../../proofs/EffectCallPlan.lean#L1153) for the general family. | The meaning of the state layout and the constructor [in the plan](../compatibility/compositions.md#plan-file). They are only compared with what the compiler writes. |
| Serialization | The checks parse the exact bytes with [`parseWithLimit`](../../Noctium/Verification/ArtifactBytes.lean#L135). No printer theorem is needed. | Files up to 256 KiB in the whole-call check | Rust reads the same tree and builds the right ledger program from the plan. |
| Native semantics | None. See the assumptions. | | [`row_checks.rs`](../../scripts/proofs/native/row_checks.rs) and finite runs |

A `check` runs as compiled Lean, so its result for one file is not a kernel theorem. The theorems are.

### Assumptions about Midnight

1. **ZKIR rows.** The pinned ZKIR accepts a row exactly when [`Holds`](../../proofs/ConfidentialTokenNativeSteps.lean#L72) and [`Tested`](../../proofs/ConfidentialTokenNativeSteps.lean#L79) say so.
2. **Ledger instructions.** The ledger VM does what [`decode`](../../proofs/EffectCallMachine.lean#L140) and [`perform`](../../proofs/EffectCallMachine.lean#L222) say. Gas, stack height and size limits are left out. **The file cites `onchain-vm` at commit `a2b3012`. The build now pins `ledger-10.1.0.0-rc.2`, commit `e95ea686c`.** We found no record of a new comparison of these instructions.
3. **Binding.** The public inputs of an accepted proof are the fields of the program that the ledger runs, on the state it holds. An inactive row does nothing. The whole call commits or nothing does.
4. **Hashes.** Poseidon agrees through [`HashAgreement`](../../Noctium/Verification/NativeRelation.lean#L145). For `persistentHash32` the row model and the source share one function, so no premise shows that it must equal Midnight's. Collision resistance is separate.
5. **Curve and field.** The modulus is Midnight's. `Coordinates` is a premise of the source-to-circuit direction even for a contract without curves.
6. **Proof system.** It is sound, and the installed key was made from these bytes.
7. **Entering state.** It has an encoding. An accepted call keeps this true. The constructor and deployment are not covered.

If assumptions 1 to 3 hold, the plan file matters for liveness and not for safety: a wrong plan gives a program that the proof does not match.

## 2. The test case: Owned `transfer`

The [contract](../../examples/Owned/Contract.lean#L35) has three assertions, two balance reads, a membership read and two map writes.

| Link | State for exactly this contract |
| --- | --- |
| Text to typed program | **Partly.** [`transferShape`](../../examples/Owned/Proof.lean#L102), [`transferInputs`](../../examples/Owned/Proof.lean#L268) and [`stateShape`](../../examples/Owned/Proof.lean#L278) prove by `rfl` that the effects, conditions, inputs, returns, circuit constraints and state equal lists a person can read. |
| Accepted call checks the spender | **Proved** for `Entrypoint.run`: [`transferAuthorized`](../../examples/Owned/Proof.lean#L134). |
| Accepted call keeps the total | **Proved** for `Entrypoint.run`: [`transferSound`](../../examples/Owned/Proof.lean#L611). The entering state must satisfy `Sound`. [`alwaysBalanced`](../../examples/Owned/Proof.lean#L744) shows that a deployment and every accepted call give such a state. |
| Exact amounts, and who may mint | **Proved** for `Entrypoint.run`: [`transferMoves`](../../examples/Owned/Proof.lean#L621) and [`mintAuthorized`](../../examples/Owned/Proof.lean#L896). |
| Typed program to ZKIR | **Missing.** The scalar family refuses Bytes32 keys and `persistentHash32`. The whole-call check has no rule for two expressions, below. |
| Impact instructions in the circuit | **Missing for the same reason**, although each effect kind has a rule. |
| Plan file | **Missing until the check passes.** The general plan theorem has a rule for each operation in it. |
| Bytes | Follows from the whole-call check once that passes. |
| Native semantics | **Assumed.** Tests replay example calls through the compiled circuit. |

The two expressions are `amount <= held`, which is `eq(ult(held, amount), false)`, and `boolNot(...)`, which is `boolXor(..., true)`. [`locate`](../../proofs/ConfidentialTokenNativeExpression.lean#L120) ends in a case that returns `none` for both, and `none` makes the check refuse the call. This follows from the definitions. We did not run it. `mint` has the same gap through its overflow assertion.

So today no theorem relates any Owned circuit to its source. The gap is two missing rules, not a missing method.

## 3. The smallest order of work

**Class C.** One `noctium_contract` with at most 15 fields. Fields are scalar cells and plain maps. Keys and values are Native, Bool, UInt or Bytes32. Calls use assertions, conditions, unsigned `+ - *`, casts, comparisons, Boolean operators, `persistentHash32` and Poseidon. Nothing else is in the class.

**Method.** Do not prove that the lowerer is correct. Prove once that the check is correct, and let the compiler refuse to write a file that fails it. Then "the compiler wrote this file" implies the equivalence. It holds for every pass, and no author writes a proof. The compiler could refuse a good contract, which is visible and safe.

| # | Work | Once, for the compiler | Per contract | Hardest lemma | Nights | Could fail because |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | Compare the instruction model with Ledger 10 rc.2 | Read each instruction at the pinned commit. Run random programs in the model and the VM. | None | None. This is evidence, not proof. | 2 | An instruction changed. The machine then needs repair first. |
| 2 | Rules for `ult`, `boolXor`, `boolOr` and the `not` row | New cases in `locate`, its soundness proof and `scalarExpr` | None | A `less_than` row fixes its result only for operands within its width. The proof must find that width in both directions, also under a false condition. | 2 | The check cannot find a shared range row. |
| 3 | Owned from bytes to conservation. The source half is done. | None | An instance of `iff_source`, joined to `transferSound` and `mintSound` | The state encoding of the check matches `Sound` | 1 | The check refuses another part of the call. |
| 4 | `umul`, Poseidon, hashes under a condition | As step 2, with `HashAgreement` as a new premise | None | Products near the field size do not wrap | 2 | A hash under a false condition needs another lowering. |
| 5 | Put the check in the compiler | Move about 22,000 lines from `proofs/` to the library, free of token fixtures. Prove that `compileChecked = ok bytes` implies `iff_source`. | None. It runs in each build. | None hard | 3 | The check is slow on large calls. Its time was not measured. |
| 6 | Plan file for the general machine. Done for the operations, reads, outputs and returns of class C. | `accepted_builds` | None | Declared reads equal the public transcript | 0 | The Rust host reads a plan in another way. No theorem covers it. |
| | **Typed program to both files, class C** | | | | **10** | |
| 7 | Source text to typed program | An independent interpreter of the class C syntax | Compare with the elaborated contract by `rfl` | Name scope, implicit widths and the placement of conditions | 5 | It copies the elaborator's mistakes, or `rfl` is too slow. |
| 8 | Kernel result for one file | None | Evaluate the check in the kernel | None. It is computation. | 3 | Time or memory. Compiled Lean then stays trusted. |

Steps 1 and 2 can run in parallel. After step 3 one real token has a full statement from typed program to circuit. With a small budget, do steps 1, 2, 3 and 5.

**Where a certificate per contract is the honest choice.** For step 7, a readable list pinned by `rfl`, as Owned has, is cheaper than an interpreter and a person can review it. For step 8, use it for released files only.

**What to leave out.** A theorem that the check accepts everything the lowerer emits. It needs an invariant for the whole caching lowerer and a proof that the parser inverts the JSON printer. We guess 15 nights or more. It would rule out a wrong refusal and add no safety.

The nights are estimates. Step 6 and the source half of step 3 are done. The others were not tried.

## 4. What the result would let us say

After steps 1 to 6:

> If the compiler writes the files of a contract in class C, its circuit accepts exactly the calls that the typed contract accepts, with the same new state and results, provided that Midnight's software behaves as our stated model says.

For Owned we could add: no accepted transfer changes the total or spends without the matching secret hash.

We could still not say:

- that the typed contract is what the author meant, or, before step 7, that it matches the text
- that Midnight's prover, verifier, hashes, ledger or key generation is correct
- that a deployed key belongs to these bytes, or that the constructor set the right first state
- that a call stays within gas and size limits, or that the Rust host submits it
- anything about privacy or about contracts outside class C
- that the proof avoids trust in compiled Lean, unless step 8 succeeds for that file
