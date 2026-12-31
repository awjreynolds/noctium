# Review scope

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

## Revision

| Item | Value |
| --- | --- |
| Repository | [awjreynolds/noctium](https://github.com/awjreynolds/noctium) |
| Commit | `28361bcceb9dd8cb9e77f92d4866898a8c89cb5b` |
| Lean | 4.35.0, from [lean-toolchain](../../lean-toolchain) |
| Rust | 1.100.0, from the [native toolchain guide](../development/native-toolchain.md) |
| Ledger | `midnight-ledger` at `a2b30128ca4b660b73a068e29b56b48ede8c9a74` |
| ZKIR | `midnight-zkir` at `7a51b3385bbf4bce3604df87a7c70867c9ab43c0` |

These are the versions at that commit. The target has since moved to Ledger 10 with ZKIR 4.0.0-rc.2, so [refresh the pack](README.md#refresh-the-pack) before a review starts or uses another commit.

## Profiles

| Profile | SHA-256 | Use |
| --- | --- | --- |
| Ledger 9, ZKIR 3.2.1 target | `02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093` | Main compilation target for this review |
| [Foundation source policy](../../profiles/foundation-source-v1.json) | This review used the policy to limit source and scoped privacy claims for two operations |

The older Ledger 9 profile and the 3.3.0 continuation target are excluded.

## Launch operation set

**Open owner decision.** No launch set has been chosen. The next table lists operations with evidence a reviewer could examine. Inclusion does not propose an operation for launch. The owner must name the set before a release review starts, because operation coverage and strict findings depend on it.

## Operations with evidence

| Group | Operations | Source and SHA-256 |
| --- | --- | --- |
| Private claim | `PrivateClaim.claim` | [PrivateClaim.lean](../../examples/PrivateClaim.lean) (historical digest, refresh pending) `4dce149a260071015fea1e9fd00cba3c167ef465b90f0eea585ee43105dd39d2` |
| Bounded scalars | `BoundedScalars.apply` | [BoundedScalars.lean](../../examples/BoundedScalars.lean) (historical digest, refresh pending) `5777e0bfef7818517c9f83e1c65212460066b05a9adac49335118026645d6e27` |
| Confidential token | `registerWithKey`, `mint`, `sweep`, `transfer`, `_move`, `burn`, `clearMemos`, `totalSupply`, `isRegistered`, `balanceOf`, `pendingOf`, `computeAccountId`, `approve`, `allowance`, `transferFrom`, `burnFrom` | [ConfidentialToken.lean](../../examples/openzeppelin/ConfidentialToken.lean) |
| Composed mint | `TokenMinter.claimMint` with `mint` | [ConfidentialTokenComposition.lean](../../examples/openzeppelin/ConfidentialTokenComposition.lean) |
| Eligibility escrow | `EligibilityRegistry.authorize` with `EscrowVault.release` | [EligibilityEscrowComposition.lean](../../examples/EligibilityEscrowComposition.lean) |
| SDK fixtures | `TypedWitness.ScalarWitness.claim`, `TypedWitness.PairWitness.claim`, `TypedWitness.PairCallArguments.claim`, `TypedWitness.PairCaller.forward` | [WitnessSource.lean](../../contracts/WitnessSource.lean) (historical digest, refresh pending) `b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad` |
| SDK initializer | `ConstructorPreflight.inspect`, `ConstructorPreflight.constructor` | [ConstructorPreflight.lean](../../contracts/ConstructorPreflight.lean) (historical digest, refresh pending) `423a633263754e2ce4c7a3455cb492c9dce44587e4e25f755e813e79137e6211` |
| Maintenance | Staged verifier replacement and lock | [Staged upgrade guide](../development/staged-verifier-upgrade.md) |

The table names the current source files. Each run records its own inputs. Evidence differs by operation. Some have only a historical run. Check the [evidence index](evidence-index.md) before relying on a row.

## Claims offered

| ID | Claim | Limits |
| --- | --- | --- |
| C1 | `PrivateClaim.claim` updates the ledger as its source policy states, refuses a spent nullifier, and its decoded circuit and plan preserve that behavior in both directions. | Hash and binding agreement. Completeness covers eligible canonical inputs. |
| C2 | Two successful private claims with equal public inputs, state and host context have equal declared observations. | Successful runs only, under the stated observer. Hash and binding agreement. |
| C3 | `BoundedScalars.apply` source and native executions correspond in both directions for certified artifacts. | Input bounds in the theorem |
| C4 | `mint` and `burn` source and native executions correspond in both directions for checked artifact bytes. | Evaluation context, curve and hash assumptions |
| C5 | `burnFrom` source and native executions correspond in both directions for checked artifact bytes. The reverse direction was added at `9542a618`, after the pack commit. | Encoded entering ledger, the Midnight field modulus and a hand-written map from circuit wires to plan operands. No curve or hash law is assumed. |
| C6 | A linked registry and vault pair commits exactly when the modeled eligibility conditions hold, with replay refused. | Model of both contracts and the ledger's atomic commit |
| C7 | The six SDK operations have named soundness and completeness theorems for their checked artifacts. | `PairCaller` covers claim inspection, not callee execution. The constructor covers initialization. |
| C8 | The modeled client commits private writes only after accepted evidence matching the request, and recovery returns the retained receipt. | Host model, trusted node and trusted journal |

Fresh-kernel audits admit only `propext`, `Classical.choice` and `Quot.sound`. The [assurance boundaries](../designs/architecture.md#assurance-boundaries) state what each layer establishes.

## Files

| Area | Path |
| --- | --- |
| DSL, elaboration, evaluator, lowering and native models | [Noctium/](../../Noctium) |
| Operation proofs | [proofs/](../../proofs) |
| Proof audits and native comparisons | [scripts/proofs/](../../scripts/proofs) |
| Native runtime, prover integration and ledger client | [runtime/](../../runtime) |
| TypeScript, Node and web hosts | [sdk/typescript/](../../sdk/typescript), [sdk/node/](../../sdk/node), [sdk/web/](../../sdk/web) |
| Observer definitions | [Observer policy](../development/observer-policy.md) |

## Client and auditor of the pair runs

The funded PairWitness and named result runs rest on two programs. Their digests
are in [sdk-pair-builds.json](../compatibility/sdk-pair-builds.json). Two equal
builds only show that a program can be reproduced, so a reviewer reads its sources:

| Program | Sources |
| --- | --- |
| PairWitness client | [pair.ts](../../sdk/typescript/test/proof/pair.ts), [pair-config.mjs](../../sdk/typescript/test/proof/pair-config.mjs), the binding that Noctium generates from [WitnessSource.lean](../../tests/WitnessSource.lean) |
| Named result client | [pair-result.ts](../../sdk/typescript/test/proof/pair-result.ts), the same configuration, the generated PairCallArguments binding |
| Named result recovery client | [pair-result-recovery.ts](../../sdk/typescript/test/proof/pair-result-recovery.ts), the same configuration and binding |
| Library in all three clients | [sdk/typescript/src/](../../sdk/typescript/src) |
| PairWitness auditor | [sdk_pair_witness_receipt_audit.rs](../../runtime/examples/sdk_pair_witness_receipt_audit.rs), [pair_audit/mod.rs](../../runtime/examples/pair_audit/mod.rs), [impact.rs](../../runtime/tests/guarded_witness/impact.rs) |
| Named result auditor | [sdk_pair_result_receipt_audit.rs](../../runtime/examples/sdk_pair_result_receipt_audit.rs), the same two shared files |
| Library in both auditors | [runtime/src/](../../runtime/src) |

The comparison itself is in [pair_builds.py](../../sdk/typescript/test/pair_builds.py).

## Excluded

- Mainnet and public test network operation
- The security of the Midnight ledger, proof system, curves, hashes and public parameters, except where Noctium depends on them incorrectly
- General compiler correctness for arbitrary contracts
- Privacy of fees, timing, logs, proof bytes and network metadata, which the current observers omit
- Secp256k1, Curve25519 and other primitives not used by a selected operation
- Swift, Kotlin and C++ hosts, unless the owner adds them
- Performance and Compact feature comparison
