# From source to circuit in one proof

Assessment of 28 December 2026 at `3791729fb`, updated the same day for steps 1, 2, 3 and 6.

**Answer.** The middle of the chain exists. For a contract that passes one executable check, a general theorem already runs in both directions from the typed program to the circuit bytes. The Owned token now passes it for `transfer` and `mint`. Both ends stay open: the text to the typed program, and Midnight's own code. We estimate 5 more nights for a stated class of contracts and about 8 more for the stronger ends.

## 1. The chain today

Two proof families cover the middle, and their gaps differ.

- **Scalar** family: theorems about the lowerer itself, with [`ShippedCertificate`](../../Noctium/Verification/ShippedCertificate.lean) for default files. It has `<` and Poseidon. It has no Bytes32 and no `persistentHash32`.
- **Whole call** family: [`EffectCall.check`](../../proofs/EffectCallExact.lean#L81) reads the final bytes and compares them with the typed program. It has Bytes32, `persistentHash32`, nested maps, conditions, `<` and all Boolean operators. Poseidon takes a domain and two values.

| Step | Theorem today | Covers | Only tested, or open |
| --- | --- | --- | --- |
| Source text to typed program | None in general. [`bounded` and `claim`](../../proofs/FoundationSourceBridge.lean#L104) interpret two fixtures independently. | Those two contracts | The [elaborator](../../Noctium/Frontend/Core/Contract.lean#L11) is trusted. The compiler gets the contract through [`evalConstCheck`](../../Noctium/Evaluation.lean#L28), so compiled Lean is trusted too. |
| Pruning | [`pruneEntrypoint_run`](../../Noctium/Passes.lean#L127), an equality | Every entrypoint | Nothing |
| Other passes | [Range](../../Noctium/Verification/RangeDedupKernel.lean#L176) and [assertion](../../Noctium/Verification/RangeDedup.lean#L601) theorems on decoded rows. [`entrypoint_unshared`](../../Noctium/Verification/ReuseApartLedger.lean#L891) for reuse. | Rows that decode. Reuse needs a scope check and two evaluator laws. | No proof that every build meets the premises. The whole-call check reads the final rows, so it needs none of them. |
| Typed program to ZKIR | [`accepted_entrypoint_run_sound`](../../Noctium/Verification/GenericStateAcceptedSoundness.lean#L30) and [`..._complete`](../../Noctium/Verification/GenericStateConverseCompleteness.lean#L299), rewrites off. For default files, [`checked_bytes_accepted_iff`](../../Noctium/Verification/ShippedGuardedCertificate.lean#L225). | Scalar cells and maps, at most 15 fields | The completeness theorem needs an entrypoint without conditions and returns. |
| Same, whole call | [`iff_source`](../../proofs/EffectCallExact.lean#L513), [`decides`](../../proofs/EffectCallDecides.lean#L198) | [The listed effects](../compatibility/compositions.md#state-effects) with Native, Bool, UInt and Bytes32 | No theorem says that the check accepts what the compiler emits. |
| Typed program to Impact, in the circuit | [`effect_agrees`](../../proofs/EffectCallAgree.lean#L793), used by `iff_source` | Same effects. The rows carry the instruction fields that the ledger must run. | Nothing inside the class |
| Typed program to Impact, plan file | [`iff_source`](../../proofs/ConfidentialTokenNativeExact.lean#L414) for token calls. [`fromBytes_nativePlanJson_agrees`](../../Noctium/Verification/ImpactPlanStatementAgreement.lean#L194) for scalar plans. | A ledger that encodes to 12 slots, or scalar plans that pass a match. [`accepted_builds`](../../proofs/EffectCallPlan.lean#L524) for the general family. | The meaning of the state layout and the constructor [in the plan](../compatibility/compositions.md#plan-file). They are only compared with what the compiler writes. |
| Serialization | The checks parse the exact bytes with [`parseWithLimit`](../../Noctium/Backend/ArtifactBytes.lean#L135). No printer theorem is needed. | Circuits up to 256 KiB and plan files up to 1 MiB in the whole-call checks | Rust reads the same tree and builds the right ledger program from the plan. |
| Native semantics | None. See the assumptions. | | [`row_checks.rs`](../../scripts/proofs/native/row_checks.rs) and finite runs |

A `check` runs as compiled Lean, so its result for one file is not a kernel theorem. The theorems are. For the two Owned files [the kernel evaluates it](../../scripts/proofs/OwnedKernel.lean), in the local replay only and not in hosted CI.

### Assumptions about Midnight

1. **ZKIR rows.** The pinned ZKIR accepts a row exactly when [`Holds`](../../Noctium/Zkir/Meaning.lean#L47) and [`Tested`](../../Noctium/Zkir/Meaning.lean#L99) say so. [The comparison](../compatibility/effect-machine.md#zkir-400-rc2) covers Midnight's calculation of the witness, and the constraints of the circuit only for the emergency stop.
2. **Ledger instructions.** The ledger VM does what [`decode`](../../proofs/EffectCallMachine.lean#L141) and [`perform`](../../proofs/EffectCallMachine.lean#L333) say. Gas and stack height are left out. The model was compared with the pinned `ledger-10.1.0.0-rc.2`, commit `e95ea686c`, and [the comparison](../compatibility/effect-machine.md) found no difference after the repairs. It is evidence, not proof.
3. **Binding.** The public inputs of an accepted proof are the fields of the program that the ledger runs, on the state it holds. An inactive row does nothing. The whole call commits or nothing does.
4. **Hashes.** The scalar proof relates Poseidon to the circuit through [`HashAgreement`](../../Noctium/Verification/NativeRelation.lean#L120). In the whole-call proof, the source and row model share `ctx.poseidon2` and `ctx.persistentHash32`. No premise ties either function to Midnight’s implementation. Collision resistance is separate.
5. **Curve and field.** The modulus is Midnight's. `Coordinates` is a premise of the source-to-circuit direction even for a contract without curves.
6. **Proof system.** It is sound, and the installed key was made from these bytes.
7. **Entering state.** It has an encoding, and every field value in it is stored [in short form](../compatibility/effect-machine.md#field-values-in-short-form). An accepted call keeps this true. The constructor and deployment are not covered.

If assumptions 1 to 3 hold, the plan file matters for liveness and not for safety: a wrong plan gives a program that the proof does not match.

## 2. The test case: Owned `transfer`

The [contract](../../examples/Owned/Contract.lean#L35) has three assertions, two balance reads, a membership read and two map writes.

| Link | State for exactly this contract |
| --- | --- |
| Text to typed program | **Partly.** [`transferShape`](../../examples/Owned/Proof.lean#L91), [`transferInputs`](../../examples/Owned/Proof.lean#L184) and [`stateShape`](../../examples/Owned/Proof.lean#L194) prove by `rfl` that the effects, conditions, inputs, returns, circuit constraints and state equal lists a person can read. |
| Accepted call checks the spender | **Proved** for `Entrypoint.run`: [`transferAuthorized`](../../examples/Owned/Proof.lean#L95). |
| Accepted call keeps the total | **Proved** for `Entrypoint.run`: [`transferSound`](../../examples/Owned/Proof.lean#L291). The entering state must satisfy `Sound`. [`alwaysBalanced`](../../examples/Owned/Proof.lean#L398) shows that a deployment and every accepted call give such a state. |
| Exact amounts, and who may mint | **Proved** for `Entrypoint.run`: [`transferMoves`](../../examples/Owned/Proof.lean#L301) and [`mintAuthorized`](../../examples/Owned/Proof.lean#L413). |
| Typed program to ZKIR | **Proved** for the emitted file, by the whole-call check. |
| Impact instructions in the circuit | **Proved** by the same check. |
| Plan file | **Proved** for the emitted file, within [the stated limits](../compatibility/compositions.md#plan-file). |
| Bytes | Both checks read the exact emitted bytes. |
| Native semantics | **Assumed.** Tests replay example calls through the compiled circuit. |

[`transfer_bytes`](../../scripts/proofs/OwnedCalls.lean#L11) joins these links: when the emitted circuit accepts, the sender loses exactly the amount, the receiver gains it, no other balance changes and the plan builds the same program. `mint_bytes` does the same for the owner's mint. Both assume an encoded state that satisfies `Sound`, and the assumptions about Midnight above. The two checks run as compiled Lean.

## 3. The smallest order of work

**Class C.** One `noctium_contract` with at most 15 fields. Fields are scalar cells and plain maps. Keys and values are Native, Bool, UInt or Bytes32. Calls use assertions, conditions, unsigned `+ - *`, casts, comparisons, Boolean operators, `persistentHash32` and Poseidon. Nothing else is in the class.

**Method.** Do not prove that the lowerer is correct. Prove once that the check is correct, and let the compiler refuse to write a file that fails it. Then "the compiler wrote this file" implies the equivalence. It holds for every pass, and no author writes a proof. The compiler could refuse a good contract, which is visible and safe.

| # | Work | Once, for the compiler | Per contract | Hardest lemma | Nights | Could fail because |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | Compare the instruction model with Ledger 10 rc.2. Done. | Read each instruction at the pinned commit. Run random programs in the model and the VM. | None | None. This is evidence, not proof. | 0 | |
| 2 | Rules for `ult`, `boolXor`, `boolOr` and the `not` row. Done. | New cases in `locate`, its soundness proof and `scalarExpr` | None | The circuit of `less_than` refuses operands outside its bound. The proof must show the range of both operands for a source call, also under a false condition. | 0 | The check cannot find a shared range row. |
| 3 | Owned from bytes to conservation. Done. | None | An instance of `iff_source`, joined to `transferSound` and `mintSound` | The state encoding of the check matches `Sound` | 0 | |
| 4 | `umul`, hashes under a condition | As step 2. Unconditional Poseidon is complete without `HashAgreement` | None | Products near the field size do not wrap | 2 | A hash under a false condition needs another lowering. |
| 5 | Put the check in the compiler | Move about 22,000 lines from `proofs/` to the library, free of token fixtures. Prove that `compileChecked = ok bytes` implies `iff_source`. | None. It runs in each build. | None hard | 3 | The check is slow on large calls. Its time was not measured. |
| 6 | Plan file for the general machine. Done for the operations, reads, outputs and returns of class C. | `accepted_builds` | None | Declared reads equal the public transcript | 0 | The Rust host reads a plan in another way. No theorem covers it. |
| | **Typed program to both files, class C** | | | | **5** | |
| 7 | Source text to typed program | An independent interpreter of the class C syntax | Compare with the elaborated contract by `rfl` | Name scope, implicit widths and the placement of conditions | 5 | It copies the elaborator's mistakes, or `rfl` is too slow. |
| 8 | Kernel result for one file. Done for Owned `mint` and `transfer`. | A reducible form of the decimal reader | [Evaluate the check in the kernel](../../scripts/proofs/OwnedKernel.lean) | None. It is computation. | 0 | Memory on large files. |

One real token now has a full statement from typed program to circuit. With a small budget, do step 5 next.

**Where a certificate per contract is the honest choice.** For step 7, a readable list pinned by `rfl`, as Owned has, is cheaper than an interpreter and a person can review it. For step 8, use it for released files only.

**What to leave out.** A theorem that the check accepts everything the lowerer emits. It needs an invariant for the whole caching lowerer and a proof that the parser inverts the JSON printer. We guess 15 nights or more. It would rule out a wrong refusal and add no safety.

The nights are estimates. Steps 1, 2, 3, 6 and 8 are done.

## 4. What the result would let us say

After steps 1 to 6:

> Take a contract in class C whose files the compiler wrote, a state that has an encoding, and canonical arguments in the declared order. The typed call runs exactly when the circuit accepts these arguments and the ledger instructions that it publishes run. The new state, the events and the results are then the same. This holds if Midnight's software behaves as our stated model says.

The circuit alone is not enough: its rows can hold for a read that the ledger then refuses. The curve and the modulus of the source context must be Midnight's. That the new state has an encoding is [proved](../../proofs/EffectCallDecides.lean#L232), not assumed.

For Owned we can already say this for the `transfer` and `mint` files that the replay checked. From a state that is also [`Sound`](../../examples/Owned/Proof.lean#L218), with one row per account and a total equal to the supply, we can add: no accepted transfer changes the total or spends without the matching secret hash. An encoding does not give `Sound`. [A state with two rows for one account](../../scripts/proofs/OwnedCalls.lean#L104) encodes, and a transfer from it loses money. No sequence of calls after a deployment reaches such a state.

We could still not say:

- that the typed contract is what the author meant, or, before step 7, that it matches the text
- that Midnight's prover, verifier, hashes, ledger or key generation is correct
- that a deployed key belongs to these bytes, or that the constructor set the right first state
- that a call stays within gas and size limits, or that the Rust host submits it
- anything about privacy or about contracts outside class C
- that the proof avoids trust in compiled Lean, except for the [two Owned files](../../scripts/proofs/OwnedKernel.lean), and there without the comparison of the plan file with the plan writer
