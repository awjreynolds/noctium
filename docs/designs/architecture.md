# Architecture and assurance

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The [open list](../compatibility/pending-evidence.json) names each one.

Noctium combines contract authoring, specifications and correctness proofs in Lean 4, then compiles to Midnight's native formats. The compiler, typed IR, reference semantics and primary lowering also use Lean. A finite DSL defines executable contracts. Ordinary Lean theorems and tactics prove their specified properties.

Lean theorems establish only the propositions stated over the definitions and execution models named in them. A theorem about a source evaluator does not establish what compiled output does. Runtime ZK proofs establish satisfaction of a circuit and its bound statement for an invocation. Compilation preservation and artifact certificates connect source properties to native artifacts for the qualified private claim.

![Noctium source, compiler, artifacts and native execution, with published claim-specific evidence and open assurance links.](../assets/noctium-pitch.png)

This picture is the earlier project pitch: its ZKIR v3 label and its counts are from that time, and Noctium now compiles to [ZKIR 4.0.0-rc.2](../guide/README.md#the-target-profile), where it uses [40 of the 44 non-deprecated instructions](../compatibility/comparison.md#pinned-zkir-4-instruction-inventory).

## Four boundaries

**Source.** A circuit relates public inputs, private witnesses and outputs. A contract separately declares state cells, maps, reads, guards and writes around an entrypoint. The [private claim](../../examples/PrivateClaim.lean) uses a two-level Merkle path and records a nullifier to reject reuse. The workload exercises the architecture without defining its permanent scope.

**Lean compiler.** Elaboration produces typed circuit and contract IR. Validation checks the supported target profile. The [scalar disclosure pass](../development/disclosure.md) tracks private origins at public sinks. A [proved pruning pass](../development/assurance.md#kernel-checked-compiler-transformation) removes true constraints without changing reference behavior. Native lowering emits relations and plans, and the [producer gate](../development/native-producer-safety.md) rejects unsupported or invalid scalar descriptors.

**Native artifacts.** ZKIR relations describe proof constraints. Impact plans describe ledger operations, state layout and ordered reads. [Bundle verification](../development/portable-artifacts.md) checks the artifacts, selected profile and keys against an authenticated manifest. The [PrivateClaim deployment audit](../development/private-claim-deployment-audit.md#evidence-and-assumptions) links the [reviewed source and exact artifact bytes](../development/private-claim-artifact-certificates.md) to independently regenerated keys, initialized state and a finalized localnet claim. The public audit covers the recorded deployment, source authority at `925164d0` and qualification implementation at `c48fc4b7`. Its assumptions include the native parser, VM, proving system and cryptography, pinned toolchain and host capabilities, SRS provenance, and a trusted node for canonical history and finality.

**Native application.** The Rust runtime executes plans through explicit host capabilities. The assembler constructs native intents. The proof API verifies the frozen statement before attaching a proof, and the [client](../development/native-client.md) funds, seals, submits and validates finalized results. Private journals support recovery and versioned compare-and-exchange. Chain acceptance and private-store commit are distinct outcomes. The [C control header](../../runtime/include/noctium_control.h) exposes source execution and providers. These hosts use it:

| Host | Interface |
| --- | --- |
| C and C++ (paused) | [C ABI](../development/native-client-abi.md) |
| Swift for macOS and iOS (paused) | [Swift SDK](../development/swift-witness-sdk.md) |
| Kotlin for Android (paused) | [Android SDK](../development/android-witness-sdk.md) |
| TypeScript and WASM in a browser | [Web SDK](../development/web-witness-sdk.md) |

The C, Swift and Kotlin host work is paused. The [desktop receipts](../development/private-claim-desktop-receipts-2026-12-26.json) and [mobile receipts](../development/private-claim-receipts-2026-12-26.json) record host calls on the Ledger 10 localnet. Applications still lack an interface to connect their own wallet, node or journal.

Those receipts include finalized calls and recovery runs. They qualify only the recorded artifacts and host cases. Broader host support and current-source evidence remain open.

The application path needs no Node or Compact runtime. Independent Midnight libraries and the pinned native ZKIR toolchain supply proving and ledger interfaces. Optional JavaScript tools remain for development orchestration and selected conformance checks.

## Assurance boundaries

Retained exact-byte and deployment receipts qualify their recorded historical commits.
The canonical namespace migration does not requalify the renamed source or native ABI.
See the [namespace and evidence boundary](../development/namespaces.md).

The published contract-to-artifact guarantees apply to the actual private-claim program. Its proofs connect imported source definitions to independent native relation and state models, then to retained artifact bytes. Soundness quantifies over arbitrary satisfying assignments and checked VM traces. The proof does not assume an honest witness generator.

| Layer | Established today | Remaining boundary |
| --- | --- | --- |
| [Source properties](../development/private-claim-proofs.md) | Eligibility equations, exact updates, invariants, framing, replay rejection and scoped source privacy | Correctness of the intended business specification and stated hash assumptions |
| [Proof audit](../development/proof-registration.md) | Typed obligation matching, pinned model comparison, fresh-kernel replay and transitive axiom checks | Business-specification review and authenticity of external authority pins |
| [Native relation](../development/private-claim-lowering-proofs.md) and [state](../development/private-claim-native-state-proofs.md) | Claim-specific soundness, completeness, state/transcript preservation and JSON-tree certificates | Native implementation agreement and real admission limits |
| [Native privacy](../development/private-claim-native-privacy-proofs.md) | Equal declared public observations for successful runs with coupled host context | Proof-byte zero knowledge, failure channels, timing, logs and provider observations |
| [Deployed claim identity](../development/private-claim-deployment-audit.md) | Exact source authority, independently regenerated native keys, initial state and finalized operation matched by a public-only audit | Native cryptography, SRS provenance, host pins and trusted-node history/finality |
| [Scalar lowerer](../research/generic-scalar-preservation.md) | Generic soundness and source completeness for accepted scalar lowering, exact typed inputs/observations and independently pinned kernel audit | Frontend, raw-byte implementation agreement, other native primitives and general ledger preservation |
| [Native integration](../development/native-client.md#retained-qualification) | Real proofs, finalized localnet execution, state comparison and recovery tests | General feature coverage, public-network qualification and independent security review |

Fresh-kernel audits admit only the pinned foundational axioms `propext`, `Classical.choice` and `Quot.sound`. User axioms, admitted proofs and native-computation axioms reject. The checker enforces this policy over transitive dependencies and matches exact theorem statements.

The kernel checks the modeled propositions. Native parser, hash, VM, proof-system and host implementations retain explicit agreement assumptions. The compiled circuit check also runs [three functions without a proof](../development/assurance.md#unproved-functions-in-the-compiled-circuit-check). The scoped privacy theorem does not prove cryptographic secrecy of proof bytes or hide success versus failure. Functional correctness supplies no automatic confidentiality guarantee.

The theorems about shipped ledger artifacts cover contracts with at most 15 ledger fields, because their state model has one root array. A contract with 16 fields or more has [nested root segments](../development/state-layout.md#root). `check` refuses it, and `stateRefusal` gives the reason. The runtime tests cover nested roots. No theorem about the scalar lowering covers them.

The selected claim now has a [qualified source/key/deployment identity join](../development/private-claim-deployment-audit.md). [Generic scalar lowering](../research/generic-scalar-preservation.md) has soundness and source completeness for its stated scope and premises. Frontend, other native primitives and general ledger effects need their own preservation evidence. Historical source-audit flags retain their original scope, including `compiledContractVerified: false`. The deployment audit adds its separate `PrivateClaimDeploymentIdentity/v1` guarantee without granting universal compiler or unconditional business-specification verification.

## Scope and growth

The current source slice includes `Native`, `Bool`, bounded unsigned scalars, [typed helpers](../development/named-helpers.md) and [lazy host control](../development/structured-control.md). Host control schedules witness work but does not itself add a guarded native circuit or ledger effect. The separate [native helper route](../development/native-helper-branches.md) has focused native evidence for specific guarded effects. Composite layouts and codecs have checked foundations. [Component-aware source helper outputs](../development/component-disclosure.md) now preserve origins through checked flattening to native scalar leaves. General aggregate ledger effects and native private-state operations remain separate.

The [capability goal](../compatibility/GOAL.md) follows the full native ZKIR and ledger interfaces. Compact supplies comparison cases and compiler engineering lessons, with no compiler or runtime dependency. [Capability inventories](../compatibility/zkir-feature-matrix.json) track the target surface separately from implemented and qualified source features.

For implementation order and active work, use the [public issue map](https://github.com/awjreynolds/noctium/issues/1). For reproducible checks, start at the [documentation index](../README.md).
