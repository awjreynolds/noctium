# Long-term capability gates

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](pending-evidence.json) names each one.

This page is reference for the long term. It is not the current plan. The [roadmap](../ROADMAP.md) says what comes next and what is not planned, and it applies where the two pages differ.

The long-term goal is to prove Noctium's production Lean compiler on an explicitly admitted contract fragment, from actual source policy through exact emitted ZKIR and Impact artifacts to native execution. Extend the proved fragment toward full pinned ZKIR 4 and Midnight ledger capability coverage. The compiler and primary lowering remain Lean 4. Compact is the reference for shared features, as [stated below](#compact-reference). The number of matching programs is not a delivery target or a completion measure.

The release gates below cover the longer term. Include native composition beyond Compact and check guarded disclosure of private state into public state.

The [dated local qualification record](../development/roadmap-local-qualification-2026-12-15.md) lists checked work and open limits against these long-term gates.

Proof-backed functional correctness and contract auditability are core delivery requirements. Authors use ordinary Lean specifications, theorem syntax, tactics and proof libraries. Circuit execution follows a finite compilable subset, while theorem authoring uses Lean's full proof language. A verified-contract claim must identify its exact specification, checked theorems, preserved compilation path, deployed artifacts and remaining assumptions.

## Delivery goals and exit gates

These six goals match the public capability graphic. Each goal requires implementation and retained evidence. A documented upstream blocker keeps the affected capability open. A successful example, a parsed instruction or a closed implementation ticket does not complete a goal.

| Goal | Required result | Completion gate |
| --- | --- | --- |
| G1. Full native ZKIR 4 | Cover every instruction and value type in the pinned implementation through typed source mappings, encodings, checking, key generation, proving and verification. | The complete native inventory has passing semantic and adversarial cases. Applicable operations have proving and ledger acceptance evidence. Deprecated operations have tested compatibility or replacement behavior. No unresolved capability blockers. The [operand type rows](zkir-overloads.md) list the cases. On ZKIR 4.0.0-rc.2 the operand types, the circuit synthesis and the proofs of single operations passed again. The compiled relations have not been tested again, so their rows are open. The four instructions and the `Accumulator` type that check other proofs are open rows too: Noctium does not offer them yet. |
| G2. Lean contract language | Support the required scalar and composite types, functions, modules, generics, bounded loops and guarded control. Use ordinary Lean syntax and tactics for specifications and proofs. | Every admitted language capability has source-to-native semantics and checked positive and negative cases, including combinations of features and resource limits. Extend admission only with its preservation obligations. |
| G3. Ledger capabilities and composition | Support native state ADTs, cryptography, constructors, sealed fields, Kernel effects, contract calls, events and assets. | Source-generated contracts demonstrate accepted state effects, call bindings and failure behavior on the pinned localnet. Native capabilities beyond Compact's exposed surface receive their own cases. |
| G4. Private execution and disclosure | Support witnesses, host providers and private-state lifecycle. Track private value and control dependencies and require explicit authorized release at public sinks. | Positive and rejected-disclosure cases cover outputs, state writes, events and calls, including composite values and private guards. Privacy claims identify an observer, allowed releases, failure scope and host assumptions. |
| G5. Native, web and mobile SDKs | Deliver Rust, C/C++, Kotlin for Android, Swift for iOS and one TypeScript SDK for Node.js and browsers. Browser and native hosts run independently of Node.js. | Each target executes shared contract artifacts and conformance vectors. Node.js and Chrome run identical TypeScript application code and bindings generated from Lean. Proof, transaction, provider and private-state interfaces pass the declared target's integration tests. Runtime-only subsets stay labelled as subsets. |
| G6. Proof-to-deployment assurance | Bind actual-source specifications and proofs through compiler preservation, exact artifact bytes, keys and deployed operations. | Kernel replay, exact theorem-role checks, axiom policy, soundness and source completeness pass for the supported compilation path. Reproducible builds and public deployment audits authenticate the same artifacts and revision. Trust assumptions and independently reviewed limits accompany every verified-contract claim. |

The private one-time claim on the isolated localnet is the regression workload and first assurance case. Public-network deployment requires separate qualification. Full coverage requires all six exit gates, with no open feature rows relabelled as delivered. Research-preview milestones remain useful without implying full coverage or unrestricted compilation of Lean programs.

## Fixed native milestone

The [220-row acceptance table](native-220.json) and [proof, architecture and delivery gates](native-220.md) record a fixed milestone that was accepted at an earlier revision. On the current compiler no row is accepted: 219 need evidence or a review, and one is paused. The six release goals above extend beyond this milestone.

## Compiler proof for BoundedScalars.apply

The [source policy](../../proofs/BoundedScalarsVerification.lean) and [operation proofs](../../proofs/BoundedScalarsOperation.lean) cover the actual production entrypoint. The [replay instructions](../development/bounded-scalars-policy.md) connect source completeness and native soundness for arbitrary satisfying assignments to the decoded ZKIR and Impact artifacts. The [guard bridge](../../Noctium/Verification/ScalarCellArtifactExecution.lean) handles the three unguarded effects. Its [fixture](../../tests/scalars/BoundedScalarsArtifactGuards.lean) rejects shortened and active guard lists.

The [report](../../scripts/proofs/report-bounded-scalars.py) separates the kernel and native checker results from proof generation, host execution and finalized ledger evidence. Broader claims have no evidence here. The [roadmap](../ROADMAP.md#outstanding) lists what is open.

Do not create delivery tickets whose result only expands Compact fixtures, replay assertions, Runtime path handling, register rows or parity counts. The tool pins follow the [Compact reference](#compact-reference) below. Receipts that name Compact 0.36.1 are historical evidence. The earlier 2026-11-17 POC breadth priority produced useful native capabilities and the confidential-token port, but no longer sets the active queue. Full native coverage and release assurance remain long-term gates.

## Baseline

Noctium has one target, Ledger 10 with ZKIR 4.0.0-rc.2. [The target profile](../guide/README.md#the-target-profile) is unqualified. The individual runs below cover specific examples. General qualification of deployment, proofs and state comparisons stays open. The feature inventory compares with Compact 0.38.0, language 0.30.0, compiled for Ledger 10.

The [machine inventory](compact-feature-matrix.json) names the language and library features of Compact 0.38.0, with the evidence for Noctium. [Implementation and proof gaps](comparison.md#implementation-and-proof-gaps) separates source features from proof coverage. The [baseline report](../research/compact-equivalence-baseline.md) is the older research with Compact 0.36.1.

### Compact reference

On 2026-12-24 all work moved to Ledger 10 and ZKIR 4.0.0-rc.2. The reference is the
published [Compact 0.38.0](https://github.com/LFDT-Minokawa/compact/releases/tag/compactc-v0.38.0),
language 0.30.0, source `d542da7d7b9ea109ecf73f44eca43e7bdeedcc56`. Compile with
`--feature-ledger-10` and run the result with `@midnightntwrk/compact-runtime-v2` 0.23.0.

Use Compact as the reference and document departures. The [comparison](comparison.md#different-on-purpose)
lists the known ones. Compact stays outside the Noctium build. The programs in
[tests/compact](../../tests/compact) compile their contracts with this compiler and check what the
generated JavaScript does. Every program stands in
[comparisons.json](../../tests/compact/comparisons.json), with a reason for each one that does not run.
With `--record` the runner also writes the results to [compact-runs.json](compact-runs.json), on which the
[register](compact-parity.md#what-the-register-says-about-each-row) rests.

```sh
npm ci --ignore-scripts --prefix build/native-220/compact/runtime
python3 -B scripts/run-compact-comparisons.py
```

Copy `package.json` and `package-lock.json` from
[scripts/compact-reference](../../scripts/compact-reference) into `build/native-220/compact/runtime`
first, and extract the platform archive of the compiler into `build/native-220/compact/0.38.0`.
The runner refuses a compiler or runtime with another digest.

## Required outcomes

- Every type and instruction in the pinned ZKIR 4 implementation has an explicit source mapping, type/precondition rules and execution evidence, or a recorded upstream blocker. Deprecated operations receive explicit compatibility or tested replacement handling. Raw parser support is not source support or ledger acceptance.
- Defined source and native semantics across admitted types, expressions, bounded control flow, functions/modules/generics, private execution, disclosure, ledger ADTs, cryptography, contracts, events and assets. Expand admission with proof and execution evidence for each new fragment.
- Native-ledger contract composability, including capabilities not yet exposed by Compact, qualified against actual call claims, entrypoints, keys, communication commitments, state effects and failure behavior.
- Compiler-enforced information-flow rules for both private value dependencies and private control dependencies at public outputs, ledger writes, events and contract calls. A constant public write under a private guard still requires explicit authorized disclosure. Track provider/private-state origins and classify assertion/failure side channels separately.
- Native ZKIR, ledger artifacts, proof and transaction construction, with canonical encodings and reproducible provenance.
- A host-neutral runtime and provider ABI, usable without Node by a Rust application, with qualified C/C++, Kotlin, Swift and portable WASM options. One generated TypeScript client targets the native Node.js binding and browser WASM worker.
- Explicit private-state and transaction failure/commit rules, bounded execution and host-capability handling.
- Feature-specific positive, negative, malformed-input, adversarial, composition, cross-host, and ledger acceptance evidence.
- Correctness proofs for internal transformations, clearly scoped external conformance, and independent review before production use.
- Contract-specific preconditions, postconditions and invariants, with proofs over the actual source definitions and explicit non-vacuity evidence. A disconnected helper lemma or a theorem of an unrelated proposition does not establish contract correctness.
- A mandatory proof/audit chain: kernel-checked proof terms, transitive axiom policy, exact theorem-statement/contract identity matching, proof/import/toolchain provenance, compiler/lowering preservation and binding to the emitted circuit, native plan, keys and deployed entrypoint.
- Audit-readable proof obligations and assumptions, including native semantics, cryptography, proving/verifying implementations and host/private-state behavior. Tests and accepted receipts supplement this chain. They do not replace missing preservation proofs or authorize an unqualified verified-contract label.
- A separate privacy specification and proof obligation for proof-qualified private contracts. Define the observer, public inputs/state/results/events/calls/transcript activity, authorized releases and validity/failure scope. Prove public observations do not reveal further private differences, then preserve that property through compilation. Functional correctness alone never implies confidentiality. Proof-byte privacy requires the proving system's stated zero-knowledge assumptions; host services, logs and timing need their own scope.

Unrestricted general-purpose Lean compilation and duplication of wallet UIs, indexer services or explorers are separate products. Missing language or native integration capabilities must remain visible in the matrix. An unavailable upstream API is a blocker to record, not a reason to declare equivalence.

## Execution tracks

The [offline scalar proof](../development/bounded-scalars-proof-binding.md) and [independent reproduction](https://github.com/awjreynolds/noctium/issues/2654) have distinct evidence requirements. Check the [issue map](https://github.com/awjreynolds/noctium/issues/1) for owners and blockers.

## Present evidence

The records below have different targets and scopes. Several receipts dated 2026-12-26 record Ledger 10 localnet activity. Their stated programs and outcomes do not qualify every feature or host path.

The [Rust runtime](../development/native-rust-runtime.md) reproduces native state and checker preimages without Node. Scoped host providers and [private journals](../designs/private-state-lifecycle.md) have a tested transaction-bound lifecycle with private-only transport and correlated compare-and-swap. The [typed source-witness subset](../development/typed-witness-qualification.md) records its own immutable-source and host evidence. Durable storage and truthful acceptance evidence remain host assumptions. Later sections record paused hosts and TypeScript/WASM work on development ledgers. Full witness-language coverage, physical-device qualification, full feature parity and complete formal verification remain outstanding.

The [scalar slice](../development/unsigned-localnet.md) implements source-backed unsigned bounds, conversions, canonical ABI values and native range constraints. Thirty-four raw-witness cases pass with the ZKIR 4.0.0-rc.2 checker. The [funded receipt](../development/bounded-scalars-funded-receipt.json) records a call at commit `56c92f7f` on a local node with ledger 10.1.0.0-rc.0, at inclusion height 9 and final total 510. Additional scalar operators and full feature equivalence remain outstanding.

The mandatory [scalar disclosure pass](../development/disclosure.md) tracks private value and control origins at current public sinks. A native proof of an authorized release is not shown for the current version. This is scoped data-flow enforcement, not a theorem covering failure, timing, host logs or every future native primitive.

The [recipient-bound disclosure example](../development/directed-disclosure.md) combines a sealed key, a Lean proof of the actual source policy and a K12 ciphertext write. Its [receipt](../development/directed-disclosure-receipt.json) records a Ledger 10 deployment at height 448 and call at height 451, including receiver recovery. Midnight's standard wire format and full privacy preservation remain open.

The [native producer gate](../development/native-producer-safety.md) validates emitted relations before artifact publication. The pinned inventory has 51 instruction names, including seven deprecated names. Noctium registers 40 of the 44 non-deprecated instructions, with scoped support across 15 of the 16 native value types. The other four instructions and the `Accumulator` type check other proofs. A contract entry cannot use them yet. The [current source snapshot](zkir-feature-matrix.json) records the supported variants. Sixty-five producer cases and targeted native observations cover typing, range, SSA, assertion, output and public-binding rules. Formal source-to-native preservation remains separate.

[Standard public events](../development/standard-events.md) now bind all eleven event layouts and their execution order to the native transcript. The compiler checks payload and guard disclosure. The catalog bytes matched the pinned Compact reference and a proved catalog call finalized on a funded Ledger 10 localnet. In a separate run, the development indexer delivered three events for the active helper call and two for the inactive call.

[Scalar serialization](../development/scalar-serialization.md) adds type-sized wire encodings and checked decoding through direct native lowering. The focused reference comparison covers Bool, bounded UInt, fixed Bytes, Native, and a secp256k1 scalar. On Ledger 9, the K11 codec finalized on the funded localnet. Noctium refuses a frame with nonzero padding. Compact accepts it. The [aggregate helper codec](../development/aggregate-serialization.md) adds records, tuples, fixed vectors, fixed bytes and fieldless enums. A nested payment codec matches the pinned reference and, on Ledger 9, finalized at K10 on localnet. Both live runs need new evidence on Ledger 10. Readable generic aggregate syntax and comprehensive layout qualification remain open.

[Public fixed bytes](../development/fixed-bytes.md#public-byte-arguments) use the same checked FAB chunk layout across lengths 0 through 1024. The 256-byte public event memo now uses two VM operations, down from 512. On Ledger 9, an all-layout event call with the packed public memo finalized on the funded localnet. That run needs new evidence on Ledger 10.

[Byte ledger storage](../development/byte-storage.md) extends scalar state to Source Bytes0 through Bytes1024 in direct cells, map values and nested leaves. Native FAB alignment retains exact lengths and trailing zeros. Empty byte cells remain explicit ledger values with no native payload fields. Source checks, canonical runtime decoding and guarded defaults retain the existing disclosure and key restrictions. This adds no opcode and establishes no new proof or deployment qualification.

[Scalar byte decoding](../development/scalar-from-bytes.md) exposes arbitrary bounded byte inputs to the existing native `from_bytes` operation for Native and JubjubScalar. Reduction uses the full little-endian input modulo the target field. Empty operands evaluate before typed-zero erasure, including their assertions. The source fixture, native checker and shared host/control routes cover both fields, maximum length and retained 32-byte behavior. Typed signature helpers now have their own scoped implementation evidence. Complete compiler preservation remains separate work.

[Ordered transient hashing](../development/transient-hash.md) exposes zero through 1024 raw Native inputs to the existing `transient_hash` opcode. The compiler inserts no protocol domain or serialization fields, shares equivalent legacy three-field computations and retains cached operand assertions. Native and host/control checks pass. Primary source confirms the pinned Schnorr message is a Native-field vector and its preimage is four point coordinates followed by those fields. The resulting [typed signature helpers](../development/signatures.md) now expose ECDSA, Schnorr, Ed25519 and Ethereum address derivation through existing native operations. Their focused vector checks do not establish full signature or compiler assurance.

The [composite type foundation](../development/composite-types.md) defines nominal/structural identity and checked layouts with proof-linked leaf, logical-expanded and retained-node bounds. [Checked aggregate values and codecs](../development/composite-values.md) now preserve logical identity through Rust/C++ wire round trips and produce a native proof for the nested typed fixture. Chained index bounds remain enforced, including zero-leaf elements. [Component-aware helper outputs](../development/component-disclosure.md) now compile to checked native scalar leaves with disclosure enforcement. General aggregate ledger effects and native private-state execution remain separate work.

The [native proof SDK](../development/native-proof-api.md) authenticates retained artifacts, uses explicit host entropy/parameters/services, verifies the exact frozen statement before native proof attachment and checks serialization. The [Rust client](../development/native-client.md) adds native DUST funding, signing approval, submission, finalized state validation and durable private-journal recovery. The [C/C++ client ABI](../development/native-client-abi.md) drives the same lifecycle through typed requests and owned private buffers. The qualification with independently observed receipts and full contract state was made on earlier targets and needs new evidence on Ledger 10. Production wallets, public networks and physical devices remain separate work.

[Named helpers](../development/named-helpers.md) provide structured Lean declarations with lexical overloads, typed parameters/results, ordered evaluation, transitive effect summaries and scalar origin transfer. Hard source/expansion/execution budgets reject oversized acyclic graphs before construction. The direct/helper scalar fixture emits identical native bytes and passes real proving. Structured guards and external helper backend effects remain separate work.

[Compile-time generics](../development/generics.md) specialize type and natural parameters into the existing monomorphic helper compiler. Transparent aliases normalize, specialized structures retain nominal identity, and bounded expansion preserves declaration identity and source disclosure checks. Independent full compiler/proof regressions, both-profile artifact identity and six native checker cases passed. Two exact retained relations produced native proofs. General witness execution, module visibility, finite iteration and a generic specialization-preservation theorem remain separate work.

The [actual private-claim source proofs](../development/private-claim-proofs.md) establish source eligibility equations, invariant preservation, exact state updates, framing and replay rejection. A two-run theorem establishes equal successful source observations under the declared public-input policy. Six valid source mutations each break their expected proof clause. Hash semantics and canonical inputs remain explicit assumptions rather than cryptographic secrecy claims.

The [standalone native claim relation proofs](../development/private-claim-lowering-proofs.md) establish arbitrary-satisfying-witness soundness, source completeness and pruning composition under a named hash agreement. A kernel-checked JSON-tree certificate covers the actual emitted scalar relation, including public return binding through Impact. Altered path wiring and an omitted root assertion fail their certificates. The [native claim state/transcript proof](../development/private-claim-native-state-proofs.md) now derives actual source acceptance and the exact encoded successor from arbitrary satisfying assignments and independent checked VM traces. Fresh JSON-tree certificates and native mutation checks cover the fixed claim plan. Real native cost/size and implementation agreement remain explicit assumptions. The [scoped native privacy proof](../development/private-claim-native-privacy-proofs.md) and fresh kernel/export audit now cover arbitrary successful native claim observations, including transcript activity and explicit communication-binding assumptions. The [selected deployment audit](../development/private-claim-deployment-audit.md) joins its current source authority to independently regenerated keys, the initialized native state and the actual finalized claim operation under explicit trusted-node assumptions.

The [source proof-audit foundation](../development/proof-registration.md) provides typed functional/privacy obligations, model-digest authentication, fresh kernel replay, exact statement checks and transitive axiom policy. The actual private-claim policy now passes both source obligations, with wrong-policy and changed-source rejection evidence. Checked counterexamples separate functional correctness, successful-only privacy and failure-channel privacy. [Generic scalar lowerer soundness and source completeness](../research/generic-scalar-preservation.md) are proved for the stated scalar profile and premises. Frontend, raw-byte implementation agreement, other native primitives and general ledger preservation remain mandatory assurance work. The selected claim has a separate qualified deployment identity join. Deployment receipts establish integration behavior. Whole-compiler assurance requires generic pass and lowering proofs or proved translation validation, including source completeness. No source proof or accepted receipt establishes the complete verified-contract chain alone.

[Structured host control](../development/structured-control.md) now supports lazy branches, short-circuit scheduling, witness suspension and invocation-local private staging in Rust and C++. Constant-aware disclosure analysis checks scalar return payloads and accumulated private control. Host scheduling remains visible to the host. The separate [native helper route](../development/native-helper-branches.md) now compiles witness-free branches and lazy expressions, reusing contract guard totalization. Focused Source/native checks cover a guarded cell update, inactive failures, lexical scope and zero-leaf aggregate sequencing. Aggregate structured state effects, host-plan native qualification and the complete guarded proof/ledger path remain open under #43.

[Guarded typed witnesses](../development/guarded-witnesses.md) now bind conditional providers to native slots through schema2, with skipped callbacks and native-enforced canonical inactive defaults. The scoped Session/native case covers witness predicates, both branches, a cloned continuation, unit/empty results and private staging. Existing schema1 artifacts remain byte-identical. Scalar helper state effects now have the integration below. Complete guarded proof/ledger qualification and schema2 preservation remain open under #43/#21.


[State-dependent typed witnesses](../development/structured-cells.md#state-dependent-typed-witnesses) now share a structured source body with cell/map effects and private staging. Lean emits paired host/native programs, constraining internal read slots to actual ledger reads. The Rust owner drives one native preparation cursor between source callbacks. A focused Native-cell case passes read 3 -> provider 7 -> write/read/return 10, inactive branch preservation, private staging, and essential host-response/metadata rejection checks. No new opcode, proof or deployment accompanies this slice. Aggregate state bodies, broader native combinations, portable SDK qualification and generic preservation remain open.

[Native byte packing](../development/fixed-bytes.md#native-byte-packing) emits `bytes_into_natives` for computed byte values through the existing typed source representation. Producer checks enforce exact chunk count, type and bounds. A native case covers the 31-byte boundaries and public result binding.

[Typed helper state](../development/structured-cells.md#typed-byte-and-curve-state) now admits existing byte, Jubjub and foreign scalar families through the source witness/ledger bridge. Logical callbacks bind to exact byte/point projections and foreign native input types. A focused contract changes typed cells and a byte-valued map through providers, with inactive and malformed-input/metadata checks. No new opcode, proof or deployment accompanies this slice. Foreign overload combinations, aggregate/nested helper state and general preservation remain open.

[Committed composite results](../development/committed-returns.md) now preserve helper entrypoint returns as Native fields with canonical logical views. The native receipt example binds eight fields to one typed record containing Bool/vector, enum, bytes and Unit values, checks active/inactive execution, and rejects omitted private-field disclosure. Empty composites retain zero-field logical views. This is selected native-checker coverage, without fresh proof/key generation or deployment qualification. Readable composite return declarations and cross-contract claims remain open.

[Native call arguments](../development/committed-returns.md#native-call-arguments) now bind ordered private Native parameters through the ZKIR input header, preimage and communication commitment. The selected state-update case checks exact argument values, no duplicate private transcript fields, and altered-argument rejection even with a fresh matching commitment. This is a prerequisite for native two-contract composition. Call-claim emission, typed wider arguments, hosted witnesses and multi-call forest assembly remain open.

[Native call-claim references](../development/native-call-claims.md) use the pinned nine-op kernel macro and pass a checked caller/callee partition with actual nonempty input and typed returns. Exact call identity, distinct commitments, guarded skip activity and source disclosure rejection have focused evidence.

[Native call forest assembly](../development/native-call-claims.md#assemble-a-native-call-forest) constructs an unbalanced intent and checks ledger order and each circuit preimage. The [native-composition receipt](../development/native-composition-receipt.json) records two deployments and composed calls on Ledger 10, finalized at height 391, with state hashes for both contracts. Broader verifier-key resolution and composition remain open.

[Composed proof attachment](../development/native-call-claims.md#prove-a-composed-intent) now checks retained keys against installed operations and attaches two native V4 proofs to one intent. The sealed transaction passes the pinned ledger verifier with fee balancing disabled. This test stops before submission. The [composition receipt](../development/native-composition-receipt.json) records one finalized pair on Ledger 10. Other pairs remain open.

The native Rust adapter composes a caller and one leaf callee in one transaction, and compares each finalized contract state with the strict ledger prediction. The [native-composition receipt](../development/native-composition-receipt.json) records this Ledger 10 run, finalized at height 391. Private-journal and foreign-language composition remain open.

The [separate-owner composition path](../development/native-call-claims.md#prove-calls-with-separate-witness-owners) finalizes one caller and callee after two Rust processes independently prove their calls against the same public draft. The coordinator exchanges canonical public offers and detached proofs. Private-journal recovery and foreign SDK bindings remain open.

[Generated Rust witness modules](../development/typed-witnesses.md#generate-a-rust-witness-module) are available on request for ledger entrypoints. The private-state counter exercised the generated inputs and provider replies through an authenticated bundle and native proof preparation. The generated Rust layer relies on the same witness scheduler and capability checks as the shared SDK.

[Swift witness sessions](../development/swift-witness-sdk.md) run compiler-generated host-control plans through the shared Rust C ABI. The finalized development transactions and the seedless journal recovery on macOS and the iOS simulator need new evidence on Ledger 10. The iPhone slice links. The package can complete a transaction only on the local development network. Execution on a physical device and an interface for an application's own wallet, node and journal remain open.

The one-time claim from Swift needs evidence on Ledger 10.

[Kotlin witness sessions](../development/android-witness-sdk.md) run on an arm64 Android 35 emulator through the shared native runtime. The finalized development transaction and the seedless journal recovery on the emulator need new evidence on Ledger 10. The K9 claim from Android needs evidence on Ledger 10. The archive can complete a transaction only on the local development network. Execution on a physical device and an interface for an application's own wallet, node and journal remain open.

[TypeScript/WASM witness sessions](../development/web-witness-sdk.md) run in a dedicated Chrome worker. The typed test covers five correlated callbacks and staged private values, verifies a call proof against an authenticated bundle, and rejects a mismatched witness binding. The run that [finalizes and recovers a call in Chrome](../development/web-witness-sdk.md#recover-through-two-browser-workers) needs new evidence on Ledger 10. Production wallets and public networks remain open.

[Explicit typed copy](../development/native-copy.md) brought the compiler to 40 of the 44 non-deprecated instruction names in the pinned inventory, across the scoped source paths. The other four check other proofs, and a contract entry cannot use them yet. The inventory also lists seven deprecated names. Full type and overload coverage, compiler assurance and application flows remain separate gates.

[Typed committed call arguments](../development/committed-returns.md#native-call-arguments) now cover scalar families and bounded bytes in direct entrypoints. The Rust checker exercises mixed ordered fields, preserves an independent private witness, and rejects a reordered header and malformed short byte chunk. Direct typed call declarations, full argument overload qualification and hosted argument authoring remain open.

[Typed call commitments](../development/native-call-claims.md#check-the-call-payload-against-a-declared-interface) check ordered arguments and expected results against the declared callee and lower to the existing native hash and ABI field encoding. The mixed source pair assembles a checked intent and rejects an altered expected result. Host plans keep generated bindings flat and retain evaluation of zero-width expressions.

[Registry-selected calls](../development/native-call-claims.md#bind-the-entrypoint-and-read-the-address-from-a-registry) use a ledger `Bytes32` address and a compiler-bound selector. The [native-registry receipt](../development/native-registry-receipt.json) records calls to two addresses after a registry rotation on Ledger 10, with calls at heights 404, 407 and 410. It does not record a finalized height.

[`requireContractCaller`](../development/native-call-claims.md#require-the-immediate-contract-caller) checks the immediate contract parent against the ledger's tagged caller. The [native-caller receipt](../development/native-caller-receipt.json) records caller and callee calls at height 420 on Ledger 10. It does not record a finalized height. The caller operation remains outside the pinned ledger context.
