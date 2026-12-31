# Noctium documentation

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](compatibility/pending-evidence.json) names each one.

Write a contract, prove a rule about its source in Lean, and compile it for Midnight. Start with the [token guide](guide/README.md). To see the design, read [how the compiler works](compiler.md). To assess the guarantees, read [the main theorems](proofs.md) and [what you have to trust](trust.md).

[Roadmap](ROADMAP.md) · [Linux SDK results](development/typescript-sdk-replay.md#linux-qualification-results) · [Transaction recovery](development/big-bang-11-handoff.md) · [Contract upgrades](development/big-bang-12-handoff.md) · [Replay the mint proof](development/mint-proof.md)

## What is in this directory

- `compiler.md`, `proofs.md`, `trust.md`: the design, the main theorems and what they leave open
- [`add-an-operation.md`](add-an-operation.md) follows a Counter read through the compiler, host and proofs
- `guide/`: how to write a contract
- `language.md`, `language/`: syntax, examples and checker coverage
- `development/`: reports on features, hosts, experiments and evidence runs
- `compatibility/`: what Midnight and Compact offer, and what Noctium covers
- `designs/`: design decisions
- `review/`: the pack for an outside reviewer
- `research/`: earlier studies
- `agents/`: how coding agents work here
- `ROADMAP.md`, `assets/`: what works, what is open and what comes next, and pictures

## Choose a path

Swift, Kotlin and C/C++ hosts are paused until after 1.0.

| Your task | Start here |
| --- | --- |
| Look up syntax and check coverage | [Contract language](language.md) |
| Check a Lean theorem | [Proof commands](../proofs/README.md) |
| Build a token with balances | [Contract author guide](guide/README.md) |
| Prove a token accounting rule | [First proof](guide/proof.md) |
| Practise a proof, or run an outside author session | [Proof exercises](development/exercises/README.md) |
| Write and compile a contract | [Current private claim example](../examples/NoctiumPrivateClaim.lean), [example guide](../examples/README.md), [bounded scalars](../examples/BoundedScalars.lean), [named helpers](development/named-helpers.md), [compile-time generics](development/generics.md) |
| Understand private and public data | [Scalar disclosure](development/disclosure.md), [structured host control](development/structured-control.md), [private-state lifecycle](designs/private-state-lifecycle.md) |
| Recover a transaction after a lost reply | [Rust exercise on a local network](guide/localnet.md), [TypeScript client on Node and Chrome](development/typescript-sdk-replay.md), [historical worker restart run of 20 December](development/big-bang-11-handoff.md#current-local-evidence) |
| Replace a verifier and lock a contract | [Staged upgrade](development/staged-verifier-upgrade.md), [Node submission and recovery](development/big-bang-12-handoff.md#prepared-maintenance-submission), [Node adapter](../sdk/node/README.md#submit-and-recover-a-staged-maintenance-transaction) |
| Exchange contract state with Compact | [State layout](development/state-layout.md) |
| See what the Rust, Node and Chrome hosts did in one run | [Results of the three hosts](compatibility/host-results.md), with [the kept numbers](compatibility/host-run.json) |
| Embed native execution | [Rust runtime](development/native-rust-runtime.md), [C control header](../runtime/include/noctium_control.h) for Node. Separate C and C++ hosts are paused. |
| Build an application | [Generate a TypeScript mint client](../sdk/typescript/README.md#try-the-generated-typescript-client), [Rust client](development/native-client.md), [TypeScript with WASM](development/web-witness-sdk.md), [paused hosts](development/paused-hosts.md), [proof API](development/native-proof-api.md), [native assembler](development/native-assembler.md) |
| Understand native call composition | [Call claims, intent assembly and proof attachment](development/native-call-claims.md) |
| Review contract correctness | [Actual-source proofs](development/private-claim-proofs.md), [registered obligations and axiom policy](development/proof-registration.md) |
| Start an outside security or specification review | [Review pack](review/README.md), with scope, threat model, runbook, open questions and known gaps |
| Review compilation and trust | [Compiler stages](compiler.md), [main theorems](proofs.md), [trust](trust.md), [evidence for the private claim](designs/architecture.md#assurance-boundaries), [source-to-artifact proof chain](#follow-the-proof-chain) |
| Review scope and contribute | [Roadmap](ROADMAP.md), [long-term capability gates](compatibility/GOAL.md), [public issue map](https://github.com/awjreynolds/noctium/issues/1), [contributing](../CONTRIBUTING.md) |
| Compare Noctium and Compact | [Five usual contracts side by side](compatibility/compact-side-by-side.md), [ZKIR 4 inventory and witness targets](compatibility/comparison.md) |
| Follow the complex-contract POC | [OpenZeppelin token port and feature dependencies](development/openzeppelin-port.md) |

## Reproduce native evidence

The compiler-only quick start requires Git and the pinned Lean toolchain. Native qualification has a larger environment. Follow each guide's exact profile, source pins and prerequisites.

The compiler has [one target](guide/README.md#the-target-profile), ZKIR 4.0.0-rc.2 for Ledger 10. Results that name Ledger 9 or ZKIR 3.2 come from earlier targets. Their row counts, keys and digests do not apply to current output.

1. Build the [independent native ZKIR toolchain](development/native-toolchain.md).
2. Prepare [retained public bundles](development/portable-artifacts.md) and an [isolated localnet](../scripts/localnet10/README.md).
3. Use the [Rust client and its qualification test](development/native-client.md). The [JavaScript development harness](development/native-contract.md) is optional. Swift, Kotlin/Android and C/C++ hosts are [paused](development/paused-hosts.md).
4. Compare the retained evidence for [bounded scalars](development/unsigned-localnet.md), and read the [earlier 3.2.1 profile](development/zkir-3.2.1-integrated.md) as historical evidence only.

Keep private invocation files separate from public artifacts. Receipt reports identify their tested program, compiler and target profile. A passing example does not qualify the full capability inventory.

## Follow the proof chain

These layers establish different properties. A contract theorem describes the definitions and execution model in its statement. It establishes intended source behavior only when those definitions model the source, and says nothing about compiled output unless it states a preservation result. Runtime ZK proofs establish that an invocation satisfies its bound circuit statement.

| Boundary | Evidence and reproduction |
| --- | --- |
| Actual source semantics | [Private-claim functional and source privacy proofs](development/private-claim-proofs.md) |
| Accepted theorem statements and dependencies | [Typed proof registration, model pins and fresh-kernel audit](development/proof-registration.md) |
| Source relation to native constraints | [Arbitrary-witness soundness and source completeness](development/private-claim-lowering-proofs.md) |
| Source transition to native VM and transcript | [State, framing, replay and public transcript preservation](development/private-claim-native-state-proofs.md) |
| Source privacy to native observations | [Successful-run native privacy and its excluded observables](development/private-claim-native-privacy-proofs.md) |
| Deployed claim identity | [Public-only audit of current source, native keys, initialized state and finalized operation](development/private-claim-deployment-audit.md), for one claim on a trusted local node with ledger 10.1.0.0-rc.0 |
| Generic scalar lowering | [Soundness and source completeness](research/generic-scalar-preservation.md) under the stated typed-input and hash premises |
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
- [Foreign-field implementation](designs/foreign-types.md), with typed Secp and Curve25519 operations and storage shapes whose broader qualification remains open.
- [Resumable native preparation](development/native-preparation-cursor.md), checked ledger reads before private inputs arrive, with one ordered native executor.
- [Sequential native cell reads](development/sequential-state.md), with source-generated read-after-write fixtures and historical Ledger 9 runtime records. Generic state preservation remains separate proof work.
- [Composite type identity and bounded layouts](development/composite-types.md), plus [checked values and Rust codecs](development/composite-values.md). [Component-aware helper outputs](development/component-disclosure.md) compile to native circuit leaves with disclosure checks. Bytes32-keyed ledger records support nonempty Native-only layouts.
- [Constructors](development/constructors.md) with sealed metadata, and [Counter operations](development/native-counter.md).
- [Lists](development/native-lists.md) and [conditional removal from a Map](development/native-map-remove.md).
- [Explicit copy](development/native-copy.md), [field inversion with its refusal of zero](../tests/NativeInverse.lean) and [byte reversal](../tests/NativeByteReverse.lean).
- [Committed results and typed call arguments](development/committed-returns.md), which bind values to Midnight's communication commitment.
- [Encryption to a named key](development/directed-disclosure.md), an example with a sealed Jubjub key. Its proof does not show that only one reader learns the value.
- [Confidential token](development/confidential-token.md), a 1,073-line example contract, with its evidence and gaps.
- [Names in Lean, C and headers](development/namespaces.md).
- [Portable runtime design](designs/portable-runtime.md) and the [host/runtime boundary](research/noctium-portable-runtime-boundary.md).
- [Typed source witnesses](development/typed-witnesses.md), including canonical composite calls, source-staged reads, public witness artifacts and the consuming native proof/client handoff.
- [Compiler optimisation strategy](research/compiler-optimisation-strategy.md), a primary-source review of Lean compilation, explicit artifact targets, ZKIR constraints and plan size.
- [ZKIR capability research](research/zkir-v3-full-coverage.md), [native inventory](compatibility/zkir-feature-matrix.json), [overload rows](compatibility/zkir-overloads.md) with a [note on the missing forms](development/zkir-missing-overloads.md), [composition inventory](compatibility/compositions.md) and [ledger capability research](research/midnight-ledger9-capabilities.md).
- [Compact comparison baseline](research/compact-equivalence-baseline.md). Inventory entries are not a completion percentage.
- [Glossary](../GLOSSARY.md) for the distinctions between circuits, Impact execution, target profiles and ledger state.

Older spike and packaging reports preserve historical evidence. Use the current native client and selected-profile guides for new integration work.

The [Verity comparison](research/verity-lessons.md) records lessons for compiler proof structure, theorem scope and audit reporting, with immutable upstream sources.

[MIT license](../LICENSE)
