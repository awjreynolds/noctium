# Review scope

## Revision

| Item | Value |
| --- | --- |
| Repository | [awjreynolds/noctium](https://github.com/awjreynolds/noctium) |
| Commit | `28361bcceb9dd8cb9e77f92d4866898a8c89cb5b` |
| Lean | 4.35.0, from [lean-toolchain](../../lean-toolchain) |
| Rust | 1.100.0, from the [native toolchain guide](../development/native-toolchain.md) |
| Ledger | `midnight-ledger` at `a2b30128ca4b660b73a068e29b56b48ede8c9a74` |
| ZKIR | `midnight-zkir` at `7a51b3385bbf4bce3604df87a7c70867c9ab43c0` |

[Refresh the pack](README.md#refresh-the-pack) before using another commit.

## Profiles

| Profile | SHA-256 | Use |
| --- | --- | --- |
| [Ledger 9, ZKIR 3.2.1 target](../../profiles/midnight-ledger-9-zkir-3.2.1-target.json) | `02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093` | Main compilation target for this review |
| [Ledger 9, ZKIR 3.2.1](../../profiles/midnight-ledger-9-zkir-3.2.1.json) | `b644ce1af2a5af89dd0384db0a6a62e2fe202681401d192883897b29e7176c4e` | Integrated host and network profile |
| [Foundation source policy](../../profiles/foundation-source-v1.json) | `173d14d714fdf89c29866a270c22aa06e85d326bbcf8954f947f4fb08c5730b4` | Limits the source and scoped privacy claims for two operations |

The older [Ledger 9 profile](../../profiles/midnight-ledger-9.json) and the [3.3.0 continuation target](../../profiles/midnight-ledger-9-zkir-continuation-3.3.0-target.json) are excluded.

## Launch operation set

**Open owner decision.** No launch set has been chosen. The next table lists operations with evidence a reviewer could examine. Inclusion does not propose an operation for launch. The owner must name the set before a release review starts, because operation coverage and strict findings depend on it.

## Operations with evidence

| Group | Operations | Source and SHA-256 |
| --- | --- | --- |
| Private claim | `PrivateClaim.claim` | [PrivateClaim.lean](../../examples/PrivateClaim.lean) `060fc202fc93997c65bf68f144d9aa4047a1fa1e80692444e6cd0bb5ac550201` |
| Bounded scalars | `BoundedScalars.apply` | [BoundedScalars.lean](../../examples/BoundedScalars.lean) `e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e` |
| Confidential token | `registerWithKey`, `mint`, `sweep`, `transfer`, `_move`, `burn`, `clearMemos`, `totalSupply`, `isRegistered`, `balanceOf`, `pendingOf`, `computeAccountId`, `approve`, `allowance`, `transferFrom`, `burnFrom` | [ConfidentialToken.lean](../../examples/openzeppelin/ConfidentialToken.lean) `0df82d42434409b927188d5cd8db649ceaece359316183578552b662318efdb3` |
| Composed mint | `TokenMinter.claimMint` with `mint` | [ConfidentialTokenComposition.lean](../../examples/openzeppelin/ConfidentialTokenComposition.lean) |
| Eligibility escrow | `EligibilityRegistry.authorize` with `EscrowVault.release` | [EligibilityEscrowComposition.lean](../../examples/EligibilityEscrowComposition.lean) |
| SDK fixtures | `TypedWitness.ScalarWitness.claim`, `TypedWitness.PairWitness.claim`, `TypedWitness.PairCallArguments.claim`, `TypedWitness.PairCaller.forward` | [WitnessSource.lean](../../tests/WitnessSource.lean) `2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8` |
| SDK initializer | `ConstructorPreflight.inspect`, `ConstructorPreflight.constructor` | [ConstructorPreflight.lean](../../tests/ConstructorPreflight.lean) `79982e251aa13c526f827a5a74a160e368745ef0f82ffa1bd76cb42ca3b9834c` |
| Maintenance | Staged verifier replacement and lock | [Staged upgrade guide](../development/staged-verifier-upgrade.md) |

Evidence differs by operation. Some have only a historical run. Check the [evidence index](evidence-index.md) before relying on a row.

## Claims offered

| ID | Claim | Limits |
| --- | --- | --- |
| C1 | `PrivateClaim.claim` updates the ledger as its source policy states, refuses a spent nullifier, and its decoded circuit and plan preserve that behavior in both directions. | Hash and binding agreement. Completeness covers eligible canonical inputs. |
| C2 | Two successful private claims with equal public inputs, state and host context have equal declared observations. | Successful runs only, under the stated observer |
| C3 | `BoundedScalars.apply` source and native executions correspond in both directions for certified artifacts. | Input bounds in the theorem |
| C4 | `mint` and `burn` source and native executions correspond in both directions for checked artifact bytes. | Evaluation context, curve and hash assumptions |
| C5 | `burnFrom` source and native executions correspond in both directions for checked artifact bytes. The reverse direction was added at `5c4452d0`, after the pack commit. | Encoded entering ledger, the Midnight field modulus and a hand-written map from circuit wires to plan operands. No curve or hash law is assumed. |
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

## Excluded

- Mainnet and public test network operation
- The security of the Midnight ledger, proof system, curves, hashes and public parameters, except where Noctium depends on them incorrectly
- General compiler correctness for arbitrary contracts
- Privacy of fees, timing, logs, proof bytes and network metadata, which the current observers omit
- Secp256k1, Curve25519 and other primitives not used by a selected operation
- Swift, Kotlin and C++ hosts, unless the owner adds them
- Performance and Compact feature comparison
