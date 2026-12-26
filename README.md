# Noctium

Noctium is a Lean 4 contract compiler for Midnight. Its goal is to let a contract author prove a property in Lean and an independent auditor trace the proof to the exact deployed operation.

<p align="center">
  <a href="https://github.com/awjreynolds/noctium/issues/94">Assurance roadmap</a> ·
  <a href="docs/compatibility/comparison.md">Capability comparison</a> ·
  <a href="#openzeppelin-benchmark">Benchmark</a> ·
  <a href="#try-the-compiler">Quick start</a> ·
  <a href="docs/README.md">Documentation</a> ·
  <a href="https://awjreynolds.github.io/noctium/clients/">SDK guide</a> ·
  <a href="docs/designs/architecture.md">Architecture &amp; assurance</a> ·
  <a href="https://github.com/awjreynolds/noctium/issues/1">Roadmap</a>
</p>

<p align="center">
  <a href="https://github.com/awjreynolds/noctium/actions/workflows/ci.yml">Compiler checks</a> (started by hand)
</p>

[![Toolchain goal. Authors prove properties of the source. The typed compiler lowers the contract to ZKIR 4 circuits and Impact ledger plans. Private hosts prepare proofs and ledger operations. Midnight verifies calls and finalizes public state. Validation requires differential tests, localnet checks and reproducible builds. An auditor checks the source theorems, artifact bytes, verifier key, finalized operation and assumptions.](docs/assets/noctium-toolchain.png)](docs/assets/noctium-toolchain.svg)

## Recover transactions and upgrade contracts

- **Use one TypeScript client on Node and Chrome.** Generate types and codecs from Lean. [Replay a claim](docs/development/typescript-sdk-replay.md) and recover the original receipt if the worker loses the acknowledgement.
- **Replace a verifier at the same address.** In a [staged upgrade](docs/development/sdk-staged-upgrade-proposal.json) on a Ledger 9 development ledger, Node submitted the new verifier and the lock once each, and both were finalized. The contract kept its saved value of 14, accepted a call under the new verifier and locked at 15.
- **Check the recovery evidence.** The [installed SDK replay](docs/development/sdk-staged-upgrade-installed.json) recovered both maintenance operations after worker exits. Each committed private state once, with no repeat submission.

The [Linux checks](docs/development/typescript-sdk-replay.md#linux-qualification-results) covered the claim on four fresh Ledger 9 development ledgers per run. The upgrade used a separate development ledger on macOS. All runs in this section need evidence on Ledger 10. Noctium remains a research preview.

Start with the [proof-first roadmap](docs/ROADMAP.md) for the next Lean theorem, the six outcomes and their acceptance criteria.

The [assurance roadmap](https://github.com/awjreynolds/noctium/issues/94) starts with an ordinary Lean specification beside the contract. The planned workbench gives authors reusable proofs and points to unmet obligations in their source. An auditor gets a redacted bundle to check offline, with the exact operation, permitted disclosures and assumptions behind each guarantee. [Planned proof workbench](https://github.com/awjreynolds/noctium/issues/103)

The [six delivery gates](docs/compatibility/GOAL.md#delivery-goals-and-exit-gates) cover the full pinned ZKIR 4 and native ledger surface, including composed contracts and private witnesses across native, web and mobile SDKs. Qualification calls for comparing source and native behavior, testing accepted and rejected calls on localnet, and reproducing the deployed artifacts independently.

**Evidence today.** On an earlier target, the one-time claim links a Lean proof of replay rejection to the exact circuit bytes, regenerated verifier key and finalized localnet operation at its recorded revision. A separate funded transaction finalized a caller and callee together and checked both resulting states. Both are open on Ledger 10. General compiler and ledger preservation is still open. [Claim proofs](docs/development/private-claim-proofs.md) · [Deployment audit](docs/development/private-claim-deployment-audit.md)

## ZKIR and witness targets

Noctium emits ZKIR 4.0.0-rc.2. It registers 40 active opcodes and uses 15 native type families through scoped source and lowering paths. It does not use the four instructions that ZKIR 4 adds. [Native inventory and Compact backend audit](docs/compatibility/comparison.md#pinned-zkir-4-instruction-inventory)

Swift, Kotlin and C/C++ hosts are paused until after 1.0.

| Witness host | Noctium execution path | Compact compiler output |
| --- | --- | --- |
| Rust | ✓ Native | n/a |
| C / C++ | ✓ Native ABI | n/a |
| Kotlin / Android | ✓ Native | n/a |
| Swift / Apple | ✓ Native | n/a |
| TypeScript / web | ✓ WASM | ✓ Generated JavaScript and TypeScript declarations |

A checkmark means that the host has an execution path in this repository. No host has made a call on a Ledger 10 node yet. The Compact column covers generated interfaces for each host. [SDK evidence and scope](docs/compatibility/comparison.md#witness-execution-targets)

## Write and prove a contract

- **Write** circuit constraints and ledger transitions in a typed Lean DSL.
- **Specify and prove** correctness, invariants and scoped privacy with ordinary Lean theorems and tactics.
- **Compile and execute** through native ZKIR circuits, Impact ledger plans and a Rust client for proving, funding, submission and recovery.

The compiler and primary lowering are written in Lean. Contract execution uses a finite supported subset. Proof authoring uses Lean's full theorem language. The Rust and C/C++ application paths need no Node, and Noctium has no Compact compiler or runtime dependency.

The Rust host uses Midnight's pinned on-chain runtime to prepare native Impact ledger operations, reads, costs and transaction transcripts. The node verifies the proof and executes those ledger operations against chain state. Witness execution and persisted private state stay off chain.

A private circuit input supplies a witness value for one call. Persisted private state lives in the application's wallet, and ledger cells and maps are public. Using a secret in arithmetic does not publish the result. `disclose(result)` authorizes public release, while an accepted proof also reveals its declared predicate. The [private state counter](examples/PrivateStateCounter.lean) shows readable private reads, typed callbacks, `prove` conditions and staged updates. See the [example guide](examples/README.md) and [privacy authoring review](docs/research/human-readable-privacy-authoring.md) for the boundaries and Compact's bounds.

**Research preview.** The private-claim example has source correctness, native preservation and scoped privacy proofs, joined to exact retained artifacts by byte/build certificates. Retained byte and deployment receipts qualify their recorded historical commits. They do not qualify the renamed source tree. These are claim-specific guarantees. Native state examples include guarded effects, nested maps, records and Bytes32 SHA-256 account hashes. The historical selected claim has deployed verifier binding. Generic scalar lowering has soundness and source-completeness proofs. Frontend, broader circuit and ledger preservation remain open. See [what is proved and what is trusted](docs/designs/architecture.md#assurance-boundaries).

## Try the compiler

Install [elan](https://github.com/leanprover/elan#installation) and Git. Elan selects the repository's pinned Lean **4.35.0** toolchain. Run:

```sh
git clone https://github.com/awjreynolds/noctium.git
cd noctium
lake build
lake exe noctium check examples/BoundedScalars.lean
lake exe noctium compile examples/BoundedScalars.lean --output build/bounded
```

The output includes the standalone `boundedRelation.zkir`, contract-call `BoundedScalars.apply.zkir`, runtime plan `BoundedScalars.apply.impact.json`, and `noctium.json` manifest. Use a new or empty output directory for each compile. The CLI publishes the complete directory after Lean succeeds. This compiler workflow needs no Rust, Node or running chain. Compile trusted Lean source because imports and elaborators execute development code.

For packaging a contract, `--emit ledger --emit witness` selects the ledger relations, Impact plans and their witness artifacts. Add `--bindings rust` for typed Rust witness modules. See [compiler output roles](docs/development/portable-artifacts.md#select-compiler-outputs).

Add `--dedup-range-checks` to reuse earlier range checks and identical bounded comparisons. Generate fresh keys for any relation the pass changes. [Circuit-size measurements](docs/development/oz-compile-performance.md#reuse-existing-byte-leaves)

For native proofs and transactions, follow the [Rust client guide](docs/development/native-client.md) or [C/C++ client ABI](docs/development/native-client-abi.md), [retained artifact workflow](docs/development/portable-artifacts.md) and [pinned native toolchain setup](docs/development/native-toolchain.md). Those paths add Rust, native build tools, proving parameters and an isolated localnet. A C or C++ host can complete a transaction only on the local development network, with a library built with the `localnet` feature. The [local deployment harness](docs/development/native-contract.md) runs one claim from source on a development chain.

Use `Noctium.Frontend`, the `Noctium` scope and `noctium_*` declarations. Native hosts use `noctium_*` C symbols and `noctium_*.h` headers. The compiler and runtime now use one [canonical namespace](docs/development/namespaces.md).

## A small, real example

This circuit from [`examples/BoundedScalars.lean`](examples/BoundedScalars.lean) constrains the sum of two private 8-bit values to a public result:

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit boundedRelation where
  public expected : UIntRange 511
  private left : UInt 8
  private right : UInt 8
  let sum : UIntRange 511 := add(left, right)
  assert eq(sum, expected)
  output result : UIntRange 511 := expected
end
```

The full example writes the result to a ledger cell. The current [private claim example](examples/NoctiumPrivateClaim.lean) adds private witness calculations, explicit root/nullifier release and a public replay-prevention map. The separate [historical qualified source](examples/PrivateClaim.lean) stays byte-pinned for its [actual-source proofs](docs/development/private-claim-proofs.md). The teaching copy has no inherited proof receipts. See the [example guide](examples/README.md) for the private-input and private-state distinction.

## What is proved

Lean theorems establish specified contract properties. Runtime zero-knowledge proofs establish satisfaction of the emitted circuit and bound statement. The preservation proofs and artifact certificates below connect source properties to native artifacts for the qualified private claim.

| Published result | What the evidence establishes |
| --- | --- |
| [Source behavior](docs/development/private-claim-proofs.md) | Eligibility equations, exact state updates, invariants, framing and replay rejection. Six source mutations invalidate their expected proof clauses. |
| [Proof audit](docs/development/proof-registration.md) | Exact theorem/model checks, fresh-kernel replay and transitive axiom checks. Functional and privacy obligations stay separate. |
| [Native relation](docs/development/private-claim-lowering-proofs.md) and [state](docs/development/private-claim-native-state-proofs.md) | Claim-specific soundness for arbitrary satisfying assignments and checked VM traces, source completeness and transcript preservation. |
| [Scoped privacy](docs/development/private-claim-native-privacy-proofs.md) | Equal public native observations for successful claim executions under explicit assumptions. Proof bytes, failures, logs and timing are excluded. |
| [Exact artifacts](docs/development/private-claim-artifact-certificates.md) | Independent immutable-source builds and kernel checks bind the claim's functional/privacy proofs to retained raw bytes. |
| [Deployed claim identity](docs/development/private-claim-deployment-audit.md) | Public-only auditing joins the pinned source certificate, native key generation, initialized state and finalized operation under explicit trusted-node assumptions. |
| [Generic scalar lowering](docs/research/generic-scalar-preservation.md) | Soundness and source completeness for the actual scalar lowerer, with arbitrary native witnesses, explicit typed input/hash premises and independently pinned two-role kernel auditing. |
| [Native integration tests](docs/development/native-client.md#retained-qualification) | Open on Ledger 10 with ZKIR 4: proofs, funded transactions, finalized state checks and recovery through the Noctium client. |

Native cryptography, parser/VM agreement, host behavior and authenticated authority inputs remain [trusted boundaries](docs/designs/architecture.md#assurance-boundaries). Localnet receipts provide integration evidence. They do not establish generic compiler correctness or production readiness.

## OpenZeppelin benchmark

These numbers are from 19 November 2026, with Compact 0.36.1 and ZKIR 3. They are not measured with Compact 0.38.0 and ZKIR 4 yet. Across 15 entrypoints paired by name, the Noctium port had the same proving-domain exponent (K) as Compact on 11, a lower K on three and a higher K on one. The chart also shows synthesis rows and source build times.

[![OpenZeppelin confidential-token benchmark showing median source compilation time, output sizes, and K and synthesis rows for 15 entrypoints paired by name](docs/assets/noctium-performance.png)](docs/assets/noctium-performance.png)

Three runs per compiler on an Apple M3 Max. The ports use different ABIs, state paths and output formats. Timings exclude key generation and proving. [Method and artifact inventory](docs/development/oz-compile-performance.md) · [Raw data](docs/development/oz-compile-performance.json)

## Direction and contributions

The active work is to [prove Noctium's Lean-to-native compiler](docs/compatibility/GOAL.md) on actual source and emitted artifacts, then extend the proved fragment toward full native ZKIR 4 and Midnight ledger coverage. Compact comparisons are retained for diagnosis of specific discrepancies.

The repository has a client for [Rust and C/C++](docs/development/native-client.md), [Swift](docs/development/swift-witness-sdk.md), [Kotlin Android](docs/development/android-witness-sdk.md) and [TypeScript with WASM](docs/development/web-witness-sdk.md). The C, Swift and Kotlin clients can complete a transaction only on the local development network, because an application cannot connect its own wallet, node or journal to them yet. Calls from each client on a Ledger 10 network are open, and so are physical devices, public networks and production wallets.

Today: `Native`, `Bool`, bounded unsigned scalars, typed helpers, [bounded type and natural specialization](docs/development/generics.md), scalar and component disclosure checks, and lazy host control. Checked composite layouts and codecs are present. [Source helper outputs](docs/development/component-disclosure.md) flatten checked composite results into native circuit leaves. Source/native examples cover guarded state effects, Bytes32 map keys, [nested owner/spender paths](tests/NestedEscrow.lean), Native-field records, [guarded map deletion](docs/development/native-map-remove.md), [native Counter operations](docs/development/native-counter.md), [memo Lists](docs/development/native-lists.md), account hashes and domain-separated SHA-256 preimages.

Typed Jubjub operations support a [derived-key, ElGamal and ECDH memo example](tests/Issue70DerivedCrypto.lean). [Field inversion](tests/NativeInverse.lean) supports Native and JubjubScalar, including zero rejection and safe inactive guards. [Typed byte conversions](tests/NativeByteConversions.lean) cover Native, JubjubScalar and JubjubPoint with modular field decoding and strict canonical point decoding. This is native-checker evidence, with a [source constructor and sealed metadata](docs/development/constructors.md). Nominal ABI work remains open. These focused primitive checks are separate from the token proof/deployment evidence below. [Byte indexing](tests/NativeByteIndexing.lean) covers raw and computed Bytes32 values. [Byte reversal](tests/NativeByteReverse.lean) emits modern ZKIR `reverse`, preserves private origins and has a Lean reverse-twice theorem plus a focused native checker case.

[Fixed byte values](docs/development/fixed-bytes.md) add `Bytes n` up to 1024 bytes, with reversal, slicing, concatenation, equality and typed results. The source and native checker cases cover field-chunk boundaries and empty-value checks. Existing Bytes32 encodings stay compatible.

[SHA-512 and Keccak-256](docs/development/byte-hashes.md) compile directly from bounded byte preimages, including empty inputs. Their typed digests compose with byte operators, and private origins still require explicit disclosure. Focused source, native-checker, circuit-sizing and host-interpreter cases pass.

[Typed Boolean gates](docs/development/boolean-gates.md) add eager `boolAnd`, `boolOr` and `boolXor`, with explicit native Bool bridges. Both operands retain their assertions, and private results still require disclosure.

[Explicit typed copy](docs/development/native-copy.md) completes registration of 40 of the 44 non-deprecated opcode names in the pinned ZKIR inventory. The seven deprecated names and the four for checking other proofs are not exposed yet. The opcode count measures scoped source support.

[Hash-to-curve](docs/development/hash-to-curve.md) maps ordered Native fields to a typed Jubjub point, including empty input. Results compose with point arithmetic and byte encoding. Application domain fields stay explicit.

[Typed Secp transport](docs/development/foreign-transport.md) adds public/private inputs, canonical literals, equality, selection and results for both Secp256k1 and Secp256r1 Base/Scalar/Point types. [Field/group operations](docs/development/foreign-operations.md) add arithmetic, point multiplication, coordinates and typed byte conversions, with retained active failures and safe inactive guards. [Scalar storage](docs/development/foreign-storage.md) adds six typed cells and map values with canonical decoding and guarded defaults. [Foreign ledger state](docs/development/foreign-trees.md) extends scalar leaves and collection keys to all nine foreign types on ZKIR 3.2.1.

[Curve25519](docs/development/curve25519.md) adds typed Base, Scalar and prime-order Edwards Point values, native operations and byte conversions, with four-field point storage. Lean subgroup checks and native vectors cover the distinct scalar encoding and identity rules.

[Jubjub storage](docs/development/jubjub-storage.md) adds checked scalar and point cells, map values and nested leaves. Missing guarded reads produce zero or identity before native reconstruction.

[Packed public Bytes32](docs/development/public-bytes32.md) reduces each public byte-input prologue from 64 VM operations to two. Private byte inputs are unchanged.

[Byte ledger values](docs/development/byte-storage.md) retain exact lengths from zero through 1024 in cells, map values and nested leaves. Empty byte cells remain distinct from missing state. Private values require explicit disclosure before storage.

[Byte decoding](docs/development/scalar-from-bytes.md) has two forms for up to 1024 little-endian bytes. `fromBytes` refuses every encoding but the canonical one. `reduceBytes` takes the value modulo the field order, for standards that prescribe it.

[Ordered transient hashing](docs/development/transient-hash.md) hashes raw Native field vectors without inserted serialization fields. Empty vectors and legacy Poseidon2 compatibility have focused native checks. Cached results retain operand assertions.

[Typed signature helpers](docs/development/signatures.md) expose secp256k1/P-256 ECDSA, Jubjub Schnorr, Ed25519 and Ethereum address derivation through Lean and existing native operations. Private verification results require explicit disclosure. Protocol bounds and abort-versus-false behavior are documented.

The recipient-bound disclosure example binds ciphertext to a sealed Jubjub key. Lean proves the source policy. A finalized run in which the intended recipient recovers the value needs evidence on Ledger 10. [Directed disclosure example](docs/development/directed-disclosure.md)

[Native helper branches](docs/development/native-helper-branches.md) compile witness-free structured control and lazy expressions into existing native constraints. Focused checks cover inactive failures, lexical scope, aggregate sequencing and a guarded cell update. The separate [structured state entry](docs/development/structured-cells.md) route lowers typed cell and map reads, membership queries and writes inside helper bodies. Typed providers now receive ordered native state reads through `WitnessExecution`, with a focused cell update and private-staging case. Aggregate state bodies and complete guarded proof/ledger qualification remain open.

[Resumable native preparation](docs/development/native-preparation-cursor.md) exposes ledger reads before later private inputs arrive. The current Rust case computes a private input from the checked state read, resumes the same native executor and checks the resulting state. Integration with source witness/state scheduling remains open.

[Guarded typed witnesses](docs/development/guarded-witnesses.md) bind conditional provider calls to native slots, skip inactive callbacks and enforce canonical inactive defaults. Shared continuations, unit and empty results retain exact call records. Straight-line bindings keep their existing format.

[Typed curve callbacks](tests/CurveWitness.lean) also pass Jubjub scalars and points through the Rust witness runtime into native constraints without Node. An [ElGamal witness contract](tests/CurveHelpers.lean) checks key ownership and decryption, then releases four computed ciphertext coordinates. A [private wallet example](tests/HashWitness.lean) derives account IDs, encryption keys and ECDH memos from Bytes32 secrets and a private seed callback. [Committed results and typed call arguments](docs/development/committed-returns.md) bind typed values, including composite SDK views, to Midnight’s communication commitment. [Native call claims](docs/development/native-call-claims.md) assemble into ordered intents with checked identities and preimages. Two processes can prove their own calls after they exchange a public draft. A finalized run of this on Ledger 10 needs evidence.

A [confidential-token milestone](docs/development/confidential-token.md) now combines registration, pending mint, authenticated sweep, transfer, burn, self-moves, epoch-checked memo clearing, encrypted escrow approval/replacement, delegated transfer/burn and checked views in one source module. A finalized run of all sixteen entrypoints on Ledger 10 needs evidence.

To contribute, start with [CONTRIBUTING.md](CONTRIBUTING.md) for clone, Codex or Claude Code setup, and your first ticket. The [public issue map](https://github.com/awjreynolds/noctium/issues/1) tracks project work. The [documentation index](docs/README.md) connects authoring, runtime integration, proof reproduction and capability research.

[MIT license](LICENSE) · [Security reporting](SECURITY.md) · [Shareable project card](docs/README.md#benchmark-graphic)
