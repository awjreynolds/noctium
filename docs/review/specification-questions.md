# Specification questions

The kernel checks a proposition under its assumptions. A reviewer must decide whether the proposition, assumptions and observer describe the intended system. Record each answer with the [findings template](findings-template.md), including the commit and operation.

## 1. Jubjub coordinate admission

Does the native VM accept exactly the coordinate pairs accepted by the Lean membership predicate?

No, for one helper outside the circuit. The [coordinate controls](../development/mint-proof.md#coordinate-admission), added at `430913a5`, test 14 pairs on ZKIR revision `7a51b33`:

- **Off-circuit helper.** When `check` runs `from_coordinates`, it recovers the point from y and the lowest bit of x. It ignores the rest of x. For the generator `(x, y)`, it accepts `(x + 2, y)` and stores the generator. It accepts `(x + 1, y)` and stores the generator's negation. The recovered point must still be in the prime-order subgroup. The pairs `[0, 0]` and `[0, -1]` are rejected.
- **Real proofs.** Verification fails for every tested pair that the helper replaced. The prover builds no proof for the pairs that the helper rejects.
- **Compiled circuits.** Noctium's compiler reads the point back and compares both coordinates. In the compiled storage circuit, that comparison rejects a changed x in `check`. The test finds the same comparisons in the ConfidentialToken circuits.
- **Host.** Typed point inputs, Noctium's own construction and stored cells accept only the pairs that the Lean predicate accepts.

The tests found no contract that accepts a wrong pair. They cover selected pairs, not every field value. The mint theorems keep their premises. The coordinate law in `OracleLaws` holds for the tested pairs when membership is `Noctium.Jubjub.pointValid`, and fails if acceptance by the helper defines membership.

Settle:

- whether selected pairs are enough, or the circuit and host checks need a general proof
- whether any relation written without Noctium's compiler uses `from_coordinates` and trusts `check` alone

## 2. Hash agreement

Do the native Poseidon, SHA-256 and hash-to-curve functions match the evaluator for every reachable input? `HashAgreement` assumes equality for the Poseidon calls used by native relations. Review domains, field order, byte order, padding, empty inputs and noncanonical values. Decide where collision or preimage resistance is needed, since functional agreement supplies neither.

## 3. Proof and transaction binding

Do the binding input, communication commitment, entrypoint, contract address, verifier key and public transcript all identify the same call? The [certificate guide](../development/private-claim-artifact-certificates.md#remaining-trust-and-scope) states the limits of the byte certificates. Check replay across contracts, networks, epochs, entrypoints and profiles.

The theorem `concrete_functional` in [PrivateClaimArtifacts.lean](../../proofs/PrivateClaimArtifacts.lean) concludes that four artifacts decode to the expected programs and profile. The execution result is `concrete_preservation`. Do not infer an execution guarantee from the first name.

## 4. Ledger atomicity

Does the pinned ledger commit both calls of a composed intent, or neither, in every phase and failure mode? The [composition evidence](../development/composition-evidence.md) and [AtomicPair model](../../Noctium/Verification/AtomicPair.lean) assume one commit decision. Check fallible sections, fee failure, call order, duplicate calls and state changes between proving and inclusion.

`PairCaller.forward` needs separate attention. Its [theorem](../../proofs/SDKPairCallerBridge.lean) covers claim inspection. The ordinary source evaluator returns an error for a cross-contract claim. The theorem does not state that the caller entrypoint succeeds in that evaluator.

## 5. Ledger and host atomicity

Is recovery acceptable when the ledger commits and the private store does not? Decide the required behavior after journal loss, storage rollback, two active devices, a reorganization before finality and a permanently unavailable node. Confirm which component owns each retry and when manual intervention is required.

## 6. Finality and node trust

Is trust in one loopback node acceptable? If not, specify a light client, several providers or another authority. Define the finality rule, the retained history needed for recovery and the response to conflicting receipts.

## 7. Observer exclusions

Which exclusions are acceptable for each audience?

| Channel | Current treatment |
| --- | --- |
| Fees and DUST | Outside the contract observers |
| Timing and message size | Not modeled |
| Logs and raw errors | Reduced observers omit them. Host output needs separate review. |
| Proof bytes | Relies on the external proof system's zero-knowledge property |
| Success or failure | Some observers expose the decision. The private-claim privacy theorem covers successful runs. |
| Provider traffic | Provider-specific observers exist for selected fixtures |
| Remote proving | The service receives witness material |
| Public state | Mint supply changes reveal the amount |

Decide whether linkability through account identifiers, stored ciphertexts, presence bits and transaction timing meets the intended privacy promise.

## 8. Policy adequacy

Do the source policies describe the intended business rules?

- `mint` checks no caller authority in the [source](../../examples/openzeppelin/ConfidentialToken.lean). Decide whether a wrapper, deployment rule or contract check must supply it.
- Check that each policy permits at least one useful execution. A policy that rejects every call can satisfy an accepted-run theorem.
- Confirm supply limits, zero amounts, self-transfer, repeated registration, approval replacement and burn behavior.
- Confirm refusal, frame and replay requirements for both contracts of a composed call.
- Confirm that provider seeds and openings are fresh and unpredictable. The proofs use supplied values.

## 9. One-direction and source-only results

What evidence is required for `_move` and `clearMemos`, whose source-to-native theorems are absent? A malicious prover is not limited to witnesses produced by a successful source run. For `burnFrom`, [`iff_source`](../../proofs/ConfidentialTokenBurnFromExact.lean) at `5c4452d0` covers arbitrary satisfying assignments with an accepted plan. Is its hand-written [map from circuit wires to plan operands](../development/confidential-token.md#delegated-burn-equivalence) the intended one? For `approve` and `transfer`, added at `e136c24b`, and `registerWithKey`, `sweep` and `transferFrom`, added at `f0cb7996`, is the executable `check` behind [their equivalences](../development/confidential-token.md#token-call-equivalence) an acceptable trusted step?

## 10. Processor and parser correspondence

Which native parser, decoder, circuit and Impact behaviors need general proofs, and where are finite comparisons enough? Cover duplicate names, trailing data, unsupported fields, integer limits, output order and version handling. The mint proof guide records one difference: the native parser accepts trailing hash fields that the mint decoder rejects.

## 11. Maintenance authority

Is one maintenance key acceptable? Specify the approval, delay, notice, rollback and recovery rules for a verifier change. Decide when to lock and who verifies the final verifier. Review the [staged upgrade](../development/staged-verifier-upgrade.md) and [second-authority rotation](../development/second-authority-rotation.md) evidence.

## 12. Approval invalidation

Which changes require another review? At minimum, consider source, operation registry, theorem statement, premise, observer, target profile, artifact and native dependency changes. [Issue #104](https://github.com/awjreynolds/noctium/issues/104) asks for a two-revision comparison and rejection of a reused approval after an observer change.
