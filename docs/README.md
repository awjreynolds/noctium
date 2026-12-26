# Noctium documentation

Write a contract, prove its specified behavior in Lean, and compile for Midnight. Start with the [compiler quick start](../README.md#try-the-compiler). To assess the guarantees, read [what is proved and what is trusted](designs/architecture.md#assurance-boundaries).

[Proof-first roadmap](ROADMAP.md) · [Linux SDK results](development/typescript-sdk-replay.md#linux-qualification-results) · [Transaction recovery](development/big-bang-11-handoff.md) · [Contract upgrades](development/big-bang-12-handoff.md) · [Replay the mint proof](development/mint-proof.md)

## Choose a path

Swift, Kotlin and C/C++ hosts are paused until after 1.0.

| Your task | Start here |
| --- | --- |
| Follow one path from checkout to a local claim | [Contract author guide](guide/README.md) |
| Prove a property of your own contract | [First proof](guide/first-proof.md) |
| Practise a proof, or run an outside author session | [Proof exercises](guide/exercises/README.md) |
| Write and compile a contract | [Current private claim example](../examples/NoctiumPrivateClaim.lean), [example guide](../examples/README.md), [bounded scalars](../examples/BoundedScalars.lean), [named helpers](development/named-helpers.md), [compile-time generics](development/generics.md) |
| Understand private and public data | [Scalar disclosure](development/disclosure.md), [structured host control](development/structured-control.md), [private-state lifecycle](designs/private-state-lifecycle.md) |
| Recover a transaction after a lost reply | [TypeScript client on Node and Chrome](development/typescript-sdk-replay.md), [worker restart evidence of 20 December](development/big-bang-11-handoff.md#current-local-evidence) |
| Replace a verifier and lock a contract | [Staged upgrade](development/staged-verifier-upgrade.md), [Node submission and recovery](development/big-bang-12-handoff.md#prepared-maintenance-submission), [Node adapter](../sdk/node/README.md#submit-and-recover-a-staged-maintenance-transaction) |
| Exchange contract state with Compact | [State layout](development/state-layout.md) |
| Embed native execution | [Rust runtime](development/native-rust-runtime.md), [C/C++ control header](../runtime/include/noctium_control.h) |
| Build a native application | [Rust client](development/native-client.md), [C/C++ client ABI](development/native-client-abi.md) for proofs and local net transactions, [proof API](development/native-proof-api.md), [native assembler](development/native-assembler.md) |
| Understand native call composition | [Call claims, intent assembly and proof attachment](development/native-call-claims.md) |
| Track Midnight's upcoming contract features | [Roadmap and pinned ledger capabilities](research/midnight-roadmap.md) |
| Review contract correctness | [Actual-source proofs](development/private-claim-proofs.md), [registered obligations and axiom policy](development/proof-registration.md) |
| Start an outside security or specification review | [Review pack](review/README.md), with scope, threat model, runbook, open questions and known gaps |
| Review compilation and trust | [Layered guarantees](designs/architecture.md#assurance-boundaries), [source-to-artifact proof chain](#follow-the-proof-chain) |
| Review scope and contribute | [Capability goal](compatibility/GOAL.md), [public issue map](https://github.com/awjreynolds/noctium/issues/1), [contributing](../CONTRIBUTING.md) |
| Compare Noctium and Compact | [ZKIR 4 inventory and witness targets](compatibility/comparison.md), [OpenZeppelin benchmark](development/oz-compile-performance.md) |
| Follow the complex-contract POC | [OpenZeppelin token port and feature dependencies](development/openzeppelin-port.md) |

## Reproduce native evidence

The compiler-only quick start requires Git and the pinned Lean toolchain. Native qualification has a larger environment. Follow each guide's exact profile, source pins and prerequisites.

The compiler has [one target](guide/README.md#the-target-profile), ZKIR 4.0.0-rc.2 for Ledger 10. Results that name Ledger 9 or ZKIR 3.2 come from earlier targets. Their row counts, keys and digests do not apply to current output.

1. Build the [independent native ZKIR toolchain](development/native-toolchain.md).
2. Prepare [retained public bundles](development/portable-artifacts.md) and an [isolated localnet](../scripts/localnet10/README.md).
3. Use the [Rust client and its qualification test](development/native-client.md), or the [C/C++ proof and transaction ABI](development/native-client-abi.md), which completes transactions on the local net only. Both have qualified private-claim deployment, call and recovery evidence on the earlier ZKIR 3.2.0 and 3.2.1 targets. The [JavaScript development harness](development/native-contract.md) is optional.
4. Compare the retained evidence for the [native claim](development/native-localnet.md), [bounded scalars](development/unsigned-localnet.md) and [earlier 3.2.1 profile](development/zkir-3.2.1-integrated.md).

Keep private invocation files separate from public artifacts. Receipt reports identify their tested program, compiler and target profile. A passing example does not qualify the full capability inventory.

## Follow the proof chain

These layers establish different properties. Contract theorems describe intended source behavior. Preservation and artifact certificates connect those properties to the qualified native claim. Runtime ZK proofs serve the separate role of proving an invocation satisfies its bound circuit statement.

| Boundary | Evidence and reproduction |
| --- | --- |
| Actual source semantics | [Private-claim functional and source privacy proofs](development/private-claim-proofs.md) |
| Accepted theorem statements and dependencies | [Typed proof registration, model pins and fresh-kernel audit](development/proof-registration.md) |
| Source relation to native constraints | [Arbitrary-witness soundness and source completeness](development/private-claim-lowering-proofs.md) |
| Source transition to native VM and transcript | [State, framing, replay and public transcript preservation](development/private-claim-native-state-proofs.md) |
| Source privacy to native observations | [Successful-run native privacy and its excluded observables](development/private-claim-native-privacy-proofs.md) |
| Exact bytes and build provenance | [Qualified immutable builds and exact retained-byte certificates](development/private-claim-artifact-certificates.md), with functional/privacy composition |
| Deployed claim identity | [Qualified source/key/deployment join](development/private-claim-deployment-audit.md), with public-only verification and explicit trusted-node assumptions |
| Generic scalar lowering | [Qualified soundness and source completeness](research/generic-scalar-preservation.md), exact two-role checks and independent model pin |
| Broader compiler preservation | Open [assurance work](https://github.com/awjreynolds/noctium/issues/21), including frontend, other native primitives and general ledger preservation |

The [November assurance report](development/assurance.md) records the proved pruning pass and the boundaries at that date. The [proof audit chain research](research/lean-proof-audit-chain.md) explains the required release chain. Claim-specific proofs do not establish correctness for every source program.

## Language and capability references

- [Private/public state, witnesses and readable privacy authoring](research/human-readable-privacy-authoring.md), including Compact's bounds, current guarantees and proposed source syntax. The [example guide](../examples/README.md) separates current Noctium examples from historical qualified source.

- [Scalar design](designs/scalar-types.md), [native unsigned lowering](development/native-unsigned-scalars.md) and [producer safety gate](development/native-producer-safety.md).
- [Fixed byte values](development/fixed-bytes.md), including bounded lengths, reversal, slicing, concatenation, typed results and empty-value checks.
- [SHA-512 and Keccak-256](development/byte-hashes.md), with explicit preimages, private origins and direct native empty-input hashing.
- [Typed Boolean gates](development/boolean-gates.md), with eager operand checks, typed native bridges and preserved Boolean input encodings.
- [Hash-to-curve](development/hash-to-curve.md), from ordered Native fields to composable Jubjub points, including empty input.
- [Typed Secp transport](development/foreign-transport.md), public/private inputs, literals, equality, selection and results across six foreign types.
- [Secp arithmetic and bytes](development/foreign-operations.md), field/group operations, coordinates, canonical points, reducing field conversions and guarded partial operations.
- [Secp cells and map values](development/foreign-storage.md), canonical multi-field storage, constructor defaults and guarded reads.
- [Packed public Bytes32](development/public-bytes32.md), full byte identity with two bounded public chunks.
- [Byte ledger values](development/byte-storage.md), exact-length cells, map values and nested leaves, including empty cells.
- [Byte decoding](development/scalar-from-bytes.md), checked decoding with `fromBytes` and reduction modulo a field order with `reduceBytes`.
- [Ordered transient hashing](development/transient-hash.md), raw field-vector hashing, empty inputs and the exact pinned Schnorr preimage boundary.
- [Typed signature helpers](development/signatures.md), ECDSA, Schnorr, Ed25519 and Ethereum addresses with explicit disclosure and protocol boundaries.
- [Native helper branches](development/native-helper-branches.md), witness-free lazy control, scoped bindings and guarded cell updates through shared native lowering.
- [Structured state entries](development/structured-cells.md), typed cell/map reads, membership and writes inside guarded helper bodies, plus state-dependent typed witnesses and private staging.
- [Anonymous operators, map and fold](development/iteration.md), staged Lean source construction with lexical captures, strict sequence evaluation and ordered typed providers.
- [Guarded typed witnesses](development/guarded-witnesses.md), conditional providers, canonical skipped slots and sparse static call bindings.
- [Jubjub ledger storage](development/jubjub-storage.md), checked scalar/point values across cells, maps and nested leaves.
- [Foreign ledger state](development/foreign-trees.md), typed scalar leaves and keys, explicit parent creation, guarded defaults and preserved sibling entries.
- [Curve25519 types](development/curve25519.md), prime-order Edwards points, distinct scalar encoding, typed operations and point storage.
- [Foreign-field implementation plan](designs/foreign-types.md), delivered Secp slices and remaining Curve25519, storage and assurance work.
- [Resumable native preparation](development/native-preparation-cursor.md), checked ledger reads before private inputs arrive, with one ordered native executor.
- [Sequential native cell reads](development/sequential-state.md), with source-generated read-after-write fixtures on both runtime profiles. Generic state preservation remains separate proof work.
- [Composite type identity and bounded layouts](development/composite-types.md), plus [checked values and Rust/C++ codecs](development/composite-values.md). [Component-aware helper outputs](development/component-disclosure.md) compile to native circuit leaves with disclosure checks. Bytes32-keyed ledger records support nonempty Native-only layouts.
- [Portable runtime design](designs/portable-runtime.md) and the [host/runtime boundary](research/noctium-portable-runtime-boundary.md).
- [Typed source witnesses](development/typed-witnesses.md), including canonical composite calls, source-staged reads, public witness artifacts and the consuming native proof/client handoff.
- [Compiler optimisation strategy](research/compiler-optimisation-strategy.md), a primary-source review of Lean compilation, explicit artifact targets, ZKIR constraints and plan size.
- [ZKIR capability research](research/zkir-v3-full-coverage.md), [native inventory](compatibility/zkir-feature-matrix.json), [overload rows](compatibility/zkir-overloads.md) with a [note on the missing forms](development/zkir-missing-overloads.md), [composition inventory](compatibility/compositions.md) and [ledger capability research](research/midnight-ledger9-capabilities.md). The [raw native guard experiment](research/native-guard-prerequisites.md) records verified prerequisites, with source guard support still gated.
- [Compact comparison baseline](research/compact-equivalence-baseline.md). Inventory entries are not a completion percentage.
- [Glossary](../GLOSSARY.md) for the distinctions between circuits, Impact execution, target profiles and ledger state.

Older spike and packaging reports preserve historical evidence. Use the current native client and selected-profile guides for new integration work.

The [Verity comparison](research/verity-lessons.md) records lessons for compiler proof structure, theorem scope and audit reporting, with immutable upstream sources.

## Benchmark graphic

The [OpenZeppelin benchmark graphic](assets/noctium-performance.png) shows compile times and circuit K and rows for 15 paired entrypoints, measured on 19 November 2026 with Compact 0.36.1 and ZKIR 3. They are not measured with the current versions yet. [Editable SVG](assets/noctium-performance.svg) · [Measurements](development/oz-compile-performance.md)

The [earlier project pitch](assets/noctium-pitch.png) records the initial research preview. [Editable SVG](assets/noctium-pitch.svg) · [MIT license](../LICENSE)
