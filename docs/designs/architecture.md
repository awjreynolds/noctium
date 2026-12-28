# Architecture and assurance

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

[How the compiler works](../compiler.md) explains the stages and the main theorem. [What you have to trust](../trust.md) lists the assumptions. This page adds two things: what happens after compilation, and the evidence for one contract, the private claim.

Noctium keeps the compiler, the typed contract, its meaning and the lowering in Lean. Rust only runs the compiled files. Neither part uses a Compact compiler or runtime.

## After compilation

**Files.** A circuit file holds proof constraints. A plan file holds ledger operations, the state layout and the order of reads. [Bundle verification](../development/portable-artifacts.md) compares the files, the target and the keys with a manifest that the user trusts.

**Call.** The Rust host asks the application for private values, builds the call and makes the proof. It verifies the proof before it attaches it. The [client](../development/native-client.md) then pays for, seals and sends the transaction, and checks the finalized result. Ledger acceptance and the write of private state are two separate steps. A private journal supports recovery between them.

**Hosts.** An application reaches the Rust host through one of these:

| Host | Interface |
| --- | --- |
| C and C++ (paused) | [C ABI](../development/native-client-abi.md) |
| Swift for macOS and iOS (paused) | [Swift SDK](../development/swift-witness-sdk.md) |
| Kotlin for Android (paused) | [Android SDK](../development/android-witness-sdk.md) |
| TypeScript and WASM in a browser | [Web SDK](../development/web-witness-sdk.md) |

The [desktop receipts](../development/private-claim-desktop-receipts-2026-12-26.json) and [mobile receipts](../development/private-claim-receipts-2026-12-26.json) record calls on a local Ledger 10 network. They cover only the recorded files and hosts. Applications have no interface yet to connect their own wallet, node or journal.

## Assurance boundaries

The [private claim](../../examples/PrivateClaim.lean) has the longest chain of evidence: from the source, over the circuit and the ledger, to one deployed contract. Its proofs hold for every assignment that satisfies the circuit, not only for an honest prover. The receipts cover their recorded commits. The later change of [names](../development/namespaces.md) did not renew them.

| Layer | Established today | Remaining boundary |
| --- | --- | --- |
| [Source properties](../development/private-claim-proofs.md) | Eligibility equations, exact updates, invariants, framing, replay rejection and scoped source privacy | Correctness of the intended business specification and stated hash assumptions |
| [Proof audit](../development/proof-registration.md) | Typed obligation matching, pinned model comparison, fresh-kernel replay and transitive axiom checks | Business-specification review and authenticity of external authority pins |
| [Native relation](../development/private-claim-lowering-proofs.md) and [state](../development/private-claim-native-state-proofs.md) | Claim-specific soundness, completeness, state/transcript preservation and JSON-tree certificates | Native implementation agreement and real admission limits |
| [Native privacy](../development/private-claim-native-privacy-proofs.md) | Equal declared public observations for successful runs with coupled host context | Proof-byte zero knowledge, failure channels, timing, logs and provider observations |
| [Deployed claim identity](../development/private-claim-deployment-audit.md) | Exact source authority, independently regenerated native keys, initial state and finalized operation matched by a public-only audit | Native cryptography, SRS provenance, host pins and trusted-node history/finality |
| [Scalar lowerer](../research/generic-scalar-preservation.md) | Generic soundness and source completeness for accepted scalar lowering, exact typed inputs/observations and independently pinned kernel audit | Frontend, raw-byte implementation agreement, other native primitives and general ledger preservation |
| [Native integration](../development/native-client.md#retained-qualification) | Real proofs, finalized localnet execution, state comparison and recovery tests | General feature coverage, public-network qualification and independent security review |

The theorem about privacy covers successful runs. It does not say that the bytes of a proof hide a secret, or that success and failure look the same. A proof of correct function says nothing about privacy.

The theorems about [contracts with scalar state](../proofs.md#4-contracts-with-scalar-state) cover at most 15 ledger fields, because their state model has one root array. A contract with 16 fields or more has [nested root segments](../development/state-layout.md#root). `check` refuses it, and `stateRefusal` gives the reason. Runtime tests cover nested roots.

## Where the design grows

The [capability goal](../compatibility/GOAL.md) follows the full ZKIR and ledger interfaces. The [capability list](../compatibility/zkir-feature-matrix.json) keeps what Midnight offers apart from what Noctium implements. The [public issue map](https://github.com/awjreynolds/noctium/issues/1) gives the order of work.
