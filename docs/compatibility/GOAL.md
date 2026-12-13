# Proved native-capability Noctium

The active delivery goal is to prove Noctium's production Lean compiler on an explicitly admitted contract fragment, from actual source policy through exact emitted ZKIR and Impact artifacts to native execution. Extend the proved fragment toward full pinned ZKIR v3 and Midnight ledger capability coverage. The compiler and primary lowering remain Lean 4. Existing Compact observations remain optional diagnostic evidence for a specific semantic discrepancy. They are not a delivery target or a completion measure.

The user's 2026-11-16 clarification explicitly adds native composability beyond Compact's current exposure and compiler checks for guarded disclosure of private state into public state. Existing scalar, runtime and artifact work continues under this expanded destination.

Proof-backed functional correctness and contract auditability are core delivery requirements. Authors use ordinary Lean specifications, theorem syntax, tactics and proof libraries. Circuit execution follows a finite compilable subset, while theorem authoring uses Lean's full proof language. A verified-contract claim must identify its exact specification, checked theorems, preserved compilation path, deployed artifacts and remaining assumptions.

## Delivery goals and exit gates

These six goals match the public capability graphic. Each goal requires implementation and retained evidence. A documented upstream blocker keeps the affected capability open. A successful example, a parsed instruction or a closed implementation ticket does not complete a goal.

| Goal | Required result | Completion gate |
| --- | --- | --- |
| G1. Full native ZKIR v3 | Cover every instruction and value type in the pinned implementation through typed source mappings, encodings, checking, key generation, proving and verification. | The complete native inventory has passing semantic and adversarial cases. Applicable operations have proving and ledger acceptance evidence. Deprecated operations have tested compatibility or replacement behavior. No unresolved capability blockers. |
| G2. Lean contract language | Support the required scalar and composite types, functions, modules, generics, bounded loops and guarded control. Use ordinary Lean syntax and tactics for specifications and proofs. | Every admitted language capability has source-to-native semantics and checked positive and negative cases, including combinations of features and resource limits. Extend admission only with its preservation obligations. |
| G3. Ledger capabilities and composition | Support native state ADTs, cryptography, constructors, sealed fields, Kernel effects, contract calls, events and assets. | Source-generated contracts demonstrate accepted state effects, call bindings and failure behavior on the pinned localnet. Native capabilities beyond Compact's exposed surface receive their own cases. |
| G4. Private execution and disclosure | Support witnesses, host providers and private-state lifecycle. Track private value and control dependencies and require explicit authorized release at public sinks. | Positive and rejected-disclosure cases cover outputs, state writes, events and calls, including composite values and private guards. Privacy claims identify an observer, allowed releases, failure scope and host assumptions. |
| G5. Native, web and mobile SDKs | Deliver Rust, C/C++, TypeScript/WASM for web dapps, Kotlin for Android and Swift for iOS without a mandatory Node process. | Each target executes shared contract artifacts and conformance vectors. Proof, transaction, provider and private-state interfaces pass the declared target's integration tests. Runtime-only subsets stay labelled as subsets. |
| G6. Proof-to-deployment assurance | Bind actual-source specifications and proofs through compiler preservation, exact artifact bytes, keys and deployed operations. | Kernel replay, exact theorem-role checks, axiom policy, soundness and source completeness pass for the supported compilation path. Reproducible builds and public deployment audits authenticate the same artifacts and revision. Trust assumptions and independently reviewed limits accompany every verified-contract claim. |

The private one-time claim on the isolated localnet is the regression workload and first assurance case. Public-network deployment requires separate qualification. Full coverage requires all six exit gates, with no open feature rows relabelled as delivered. Research-preview milestones remain useful without implying full coverage or unrestricted compilation of Lean programs.

## Fixed native milestone

The [220-row acceptance table](native-220.json) and [proof, architecture and delivery gates](native-220.md) define the current milestone under [the roadmap](https://github.com/awjreynolds/noctium/issues/1365). The six release goals above extend beyond this milestone.

## Compiler proof for BoundedScalars.apply

The [source policy](../../proofs/BoundedScalarsVerification.lean) and [operation proofs](../../proofs/BoundedScalarsOperation.lean) cover the actual production entrypoint. The [replay instructions](../development/bounded-scalars-policy.md) connect source completeness and native soundness for arbitrary satisfying assignments to the decoded ZKIR and Impact artifacts. The [guard bridge](../../Noctium/Verification/ScalarCellArtifactExecution.lean) handles the three unguarded effects. Its [fixture](../../tests/scalars/BoundedScalarsArtifactGuards.lean) rejects shortened and active guard lists.

The [report](../../scripts/proofs/report-bounded-scalars.py) separates the kernel and native checker results from proof generation, host execution and finalized ledger evidence. The [roadmap](https://github.com/awjreynolds/noctium/issues/1365) and [assurance goals](https://github.com/awjreynolds/noctium/issues/94) cover broader claims.

Do not create delivery tickets whose result only expands Compact fixtures, replay assertions, tool pins, Runtime path handling, register rows or parity counts. Keep retained comparisons as historical reference evidence. The earlier 2026-11-17 POC breadth priority produced useful native capabilities and the confidential-token port, but no longer sets the active queue. Full native coverage and release assurance remain long-term gates.

## Baseline

Noctium preserves its 3.2.0 default and provides a selectable ZKIR 3.2.1 compiler/runtime profile. An isolated exact-commit build produced authenticated bundles and finalized claim and scalar operations on localnet with matching state bytes. The historical Compact comparison pin is 0.36.1, language 0.28.0, source `7fa3a117c5e7efe9d2c51da04263e5f0b3509144`. [Midnight release profile](https://docs.midnight.network/relnotes/ledger-9) · [Noctium 3.2.1 scope](../development/zkir-3.2.1-integrated.md) · [Midnight roadmap assessment](../research/midnight-roadmap.md)

The [baseline report](../research/compact-equivalence-baseline.md) and [machine inventory](compact-feature-matrix.json) contain the source register, version distinctions, observed implementation gaps, and acceptance requirements. The baseline lists 221 inventory records with equivalence unverified. The machine inventory tracks which feature rows have since met their evidence requirements.

### Current Compact diagnostics

Use [Compact 0.37.0](https://github.com/LFDT-Minokawa/compact/releases/tag/compactc-v0.37.0)
for new Ledger 9 comparisons. Keep the frozen 0.36.1 evidence above for historical replay.
[0.38.0-rc.1](https://github.com/LFDT-Minokawa/compact/releases/tag/compactc-v0.38.0-rc.1)
is an optional check against the next wire format. Both tools run outside Noctium.

Extract each platform archive into `build/toolchains/compact/<version>/` with
`compactc` directly inside. From the repository root with Node 24, run the
first pair for stable or the second pair for the candidate.

```sh
npm install --prefix build/toolchains/compact/0.37.0 --ignore-scripts --save-exact @midnight-ntwrk/compact-runtime@0.22.0
node tests/compact/current-reference.mjs

npm install --prefix build/toolchains/compact/0.38.0-rc.1 --ignore-scripts --save-exact @midnightntwrk/compact-runtime-v1@0.23.0
node tests/compact/current-reference.mjs --candidate
```

The [probe](../../tests/compact/current-reference.mjs) compiles temporary copies
with the matching language pragma and runs the generated JavaScript. Both
JubjubScalar and Secp256k1Scalar encode 7 as `07` followed by 31 zeros on
0.37.0 (language 0.29). This confirms the serialization fix for
[Compact #938](https://github.com/LFDT-Minokawa/compact/issues/938).
The candidate (language 0.30) rejects both 32-byte outputs and prepends
`00 00` to the same payload at width 34. Event payloads retain the raw format.

Both versions compile the Secp256k1Scalar list push control and exit 254 in
`reduce-to-zkir.ss` when adding `head()`
([Compact #857](https://github.com/LFDT-Minokawa/compact/issues/857)).
The probe checks this known failure explicitly. No list runtime result follows
from a compiler assertion. These checks use `--skip-zk` and leave the Noctium
ledger target and 220-row inventory unchanged.

## Required outcomes

- Every type and instruction in the pinned ZKIR v3 implementation has an explicit source mapping, type/precondition rules and execution evidence, or a recorded upstream blocker. Deprecated operations receive explicit compatibility or tested replacement handling. Raw parser support is not source support or ledger acceptance.
- Defined source and native semantics across admitted types, expressions, bounded control flow, functions/modules/generics, private execution, disclosure, ledger ADTs, cryptography, contracts, events and assets. Expand admission with proof and execution evidence for each new fragment.
- Native-ledger contract composability, including capabilities not yet exposed by Compact, qualified against actual call claims, entrypoints, keys, communication commitments, state effects and failure behavior.
- Compiler-enforced information-flow rules for both private value dependencies and private control dependencies at public outputs, ledger writes, events and contract calls. A constant public write under a private guard still requires explicit authorized disclosure. Track provider/private-state origins and classify assertion/failure side channels separately.
- Native ZKIR, ledger artifacts, proof and transaction construction, with canonical encodings and reproducible provenance.
- A host-neutral runtime and provider ABI, usable without Node by a Rust application, with qualified C/C++, Kotlin, Swift, TypeScript and portable WASM options.
- Explicit private-state and transaction failure/commit rules, bounded execution and host-capability handling.
- Feature-specific positive, negative, malformed-input, adversarial, composition, cross-host, and ledger acceptance evidence.
- Correctness proofs for internal transformations, clearly scoped external conformance, and independent review before production use.
- Contract-specific preconditions, postconditions and invariants, with proofs over the actual source definitions and explicit non-vacuity evidence. A disconnected helper lemma or a theorem of an unrelated proposition does not establish contract correctness.
- A mandatory proof/audit chain: kernel-checked proof terms, transitive axiom policy, exact theorem-statement/contract identity matching, proof/import/toolchain provenance, compiler/lowering preservation and binding to the emitted circuit, native plan, keys and deployed entrypoint.
- Audit-readable proof obligations and assumptions, including native semantics, cryptography, proving/verifying implementations and host/private-state behavior. Tests and accepted receipts supplement this chain. They do not replace missing preservation proofs or authorize an unqualified verified-contract label.
- A separate privacy specification and proof obligation for proof-qualified private contracts. Define the observer, public inputs/state/results/events/calls/transcript activity, authorized releases and validity/failure scope. Prove public observations do not reveal further private differences, then preserve that property through compilation. Functional correctness alone never implies confidentiality. Proof-byte privacy requires the proving system's stated zero-knowledge assumptions; host services, logs and timing need their own scope.

Unrestricted general-purpose Lean compilation and duplication of wallet UIs, indexer services or explorers are separate products. Missing language or native integration capabilities must remain visible in the matrix. An unavailable upstream API is a blocker to record, not a reason to declare equivalence.

## Execution tracks

1. Restore current production source and ledger proof roots. Check both soundness for arbitrary satisfying native assignments and completeness for admitted source runs. Reuse the merged output-definition and scalar admission proofs.
2. Instantiate and extend the checked scalar Cell artifact theorem on one actual emitted operation. Bridge its effect-guard premise, decoded target relation, typed public bindings, read tape, state frame and Impact effect order. Keep source policy and failure scope explicit.
3. Register exact theorem roles, fresh kernel replay, axiom policy, decoded artifact bytes, source identity and conditional premises in one operation report. Reject altered propositions, missing constraints, wrong profile and swapped artifacts.
4. Qualify the corresponding native keys, proof and finalized localnet operation only after the proof and artifact roles pass. Keep external prover, ledger and host assumptions separate from Lean-checked statements.
5. Extend the proved source fragment to guarded effects, aggregates, composition and further native instructions in dependency order. Each added operation needs its semantic rule, preservation obligation, focused adversarial case and exact native identity. Qualify SDK hosts against the same authenticated artifact after their native gate.

These tracks contain dependencies, not a delivery estimate. The public issue map is the source of truth for claim ownership, current blockers and implementation order.

## Present evidence

The [native private-claim POC](../development/native-localnet.md) demonstrates one source program through native ZKIR and finalized local ledger execution. The [Rust runtime](../development/native-rust-runtime.md) reproduces its state and checker preimage without Node. The [C ABI](../development/native-runtime-abi.md) also executes the claim in linked C++ and validates resumable scalar-input requests. Scoped host providers and [private journals](../designs/private-state-lifecycle.md) now have a tested transaction-bound lifecycle with private-only transport and correlated compare-and-swap. The [native C/C++ client ABI](../development/native-client-abi.md) adds proof verification, funding, approval, submission and durable recovery for the qualified localnet claim. The [typed source-witness subset](../development/typed-witness-qualification.md) adds immutable-source proof, native Rust/C++ execution and finalized localnet evidence on both profiles. Durable storage and truthful acceptance evidence remain host assumptions. Full witness-language coverage, mobile/WASM SDKs, full feature parity and complete formal verification remain outstanding.

The [scalar slice](../development/unsigned-localnet.md) implements source-backed unsigned bounds, conversions, canonical ABI values and native range constraints. Thirty-four raw-witness cases pass against both qualified checker releases. The Rust-assembled integer contract has finalized local deployment/call and exact state-byte evidence. Nominal aliases, additional scalar operators and full feature equivalence remain outstanding.

The mandatory [scalar disclosure pass](../development/disclosure.md) tracks private value and control origins at current public sinks. An authorized-release native proof binds every tested public field. This is scoped data-flow enforcement, not a theorem covering failure, timing, host logs or every future native primitive.

The [recipient-bound disclosure example](../development/directed-disclosure.md) combines a sealed key, a Lean proof of the actual source policy, and a finalized K12 ciphertext write. The intended key recovered the bounded value from finalized state. Midnight's standard wire format and full privacy preservation remain open.

The [native producer gate](../development/native-producer-safety.md) validates emitted relations before artifact publication. The pinned inventory has 47 instruction names, including seven deprecated names. Noctium registers all 40 non-deprecated instructions and scoped support across 15 native value type families. The [current source snapshot](zkir-feature-matrix.json) records the supported variants. Sixty-five producer cases and targeted native observations cover typing, range, SSA, assertion, output and public-binding rules. Formal source-to-native preservation remains separate.

The [historical confidential-token comparison](../development/oz-compile-performance.md) reports per-entrypoint K and rows from the same pinned ZKIR tool. For `transferFrom`, the Noctium and Compact baseline both reached K16. Their circuits used 63,125 and 62,483 rows respectively, with differences in ABI and state effects. Noctium's opt-in range deduplication reduced this entrypoint to 61,813 rows at K16. [Issue 74](https://github.com/awjreynolds/noctium/issues/74) now tracks measured Noctium baseline-to-optimized cost only after preservation proof.

[Standard public events](../development/standard-events.md) now bind all eleven Ledger 9 layouts and their execution order to the native transcript. The compiler checks payload and guard disclosure. The catalog bytes matched the pinned Compact reference and a proved catalog call finalized on the funded localnet. Reusable helper emission and indexer observation remain open. The [Midnight roadmap comparison](midnight-roadmap.md) records what the pinned target already supports and what needs new upstream interfaces.

[Scalar serialization](../development/scalar-serialization.md) adds type-sized wire encodings and checked decoding through direct native lowering. The focused reference comparison covers Bool, bounded UInt, fixed Bytes, Native, and a secp256k1 scalar. The K11 codec finalized on the funded localnet. The [aggregate helper codec](../development/aggregate-serialization.md) adds records, tuples, fixed vectors, fixed bytes and fieldless enums. A nested payment codec matches the pinned reference and finalized at K10 on localnet. Readable generic aggregate syntax and comprehensive layout qualification remain open.

[Public fixed bytes](../development/fixed-bytes.md#public-byte-arguments) use the same checked FAB chunk layout across lengths 0 through 1024. The 256-byte public event memo now uses two VM operations, down from 512. An all-layout event call with the packed public memo finalized on the funded localnet.

[Byte ledger storage](../development/byte-storage.md) extends scalar state to Source Bytes0 through Bytes1024 in direct cells, map values and nested leaves. Native FAB alignment retains exact lengths and trailing zeros. Empty byte cells remain explicit ledger values with no native payload fields. Source checks, canonical runtime decoding and guarded defaults retain the existing disclosure and key restrictions. This adds no opcode and establishes no new proof or deployment qualification.

[Scalar byte decoding](../development/scalar-from-bytes.md) exposes arbitrary bounded byte inputs to the existing native `from_bytes` operation for Native and JubjubScalar. Reduction uses the full little-endian input modulo the target field. Empty operands evaluate before typed-zero erasure, including their assertions. The source fixture, native checker and shared host/control routes cover both fields, maximum length and retained 32-byte behavior. Typed signature helpers now have their own scoped implementation evidence. Complete compiler preservation remains separate work.

[Ordered transient hashing](../development/transient-hash.md) exposes zero through 1024 raw Native inputs to the existing `transient_hash` opcode. The compiler inserts no protocol domain or serialization fields, shares equivalent legacy three-field computations and retains cached operand assertions. Native and host/control checks pass. Primary source confirms the pinned Schnorr message is a Native-field vector and its preimage is four point coordinates followed by those fields. The resulting [typed signature helpers](../development/signatures.md) now expose ECDSA, Schnorr, Ed25519 and Ethereum address derivation through existing native operations. Their focused vector checks do not establish full signature or compiler assurance.

The [composite type foundation](../development/composite-types.md) defines nominal/structural identity and checked layouts with proof-linked leaf, logical-expanded and retained-node bounds. [Checked aggregate values and codecs](../development/composite-values.md) now preserve logical identity through Rust/C++ wire round trips and produce a native proof for the nested typed fixture. Chained index bounds remain enforced, including zero-leaf elements. [Component-aware helper outputs](../development/component-disclosure.md) now compile to checked native scalar leaves with disclosure enforcement. General aggregate ledger effects and native private-state execution remain separate work.

The [native proof SDK](../development/native-proof-api.md) authenticates retained artifacts, uses explicit host entropy/parameters/services, verifies the exact frozen statement before native proof attachment and checks serialization. The [Rust client](../development/native-client.md) adds native DUST funding, signing approval, submission, finalized state validation and durable private-journal recovery. The [C/C++ client ABI](../development/native-client-abi.md) drives the same lifecycle through typed requests and owned private buffers. Exact published-revision qualification covers both selected profiles, with independently observed receipts and full contract state. Production wallets, public networks and web/mobile integration remain separate work.

[Named helpers](../development/named-helpers.md) provide structured Lean declarations with lexical overloads, typed parameters/results, ordered evaluation, transitive effect summaries and scalar origin transfer. Hard source/expansion/execution budgets reject oversized acyclic graphs before construction. The direct/helper scalar fixture emits identical native bytes and passes real proving. Structured guards and external helper backend effects remain separate work.

[Compile-time generics](../development/generics.md) specialize type and natural parameters into the existing monomorphic helper compiler. Transparent aliases normalize, specialized structures retain nominal identity, and bounded expansion preserves declaration identity and source disclosure checks. Independent full compiler/proof regressions, both-profile artifact identity and six native checker cases passed. Two exact retained relations produced native proofs. General witness execution, module visibility, finite iteration and a generic specialization-preservation theorem remain separate work.

The [actual private-claim source proofs](../development/private-claim-proofs.md) establish source eligibility equations, invariant preservation, exact state updates, framing and replay rejection. A two-run theorem establishes equal successful source observations under the declared public-input policy. Six valid source mutations each break their expected proof clause. Hash semantics and canonical inputs remain explicit assumptions rather than cryptographic secrecy claims.

The [standalone native claim relation proofs](../development/private-claim-lowering-proofs.md) establish arbitrary-satisfying-witness soundness, source completeness and pruning composition under a named hash agreement. A kernel-checked JSON-tree certificate covers the actual emitted scalar relation, including public return binding through Impact. Altered path wiring and an omitted root assertion fail their certificates. The [native claim state/transcript proof](../development/private-claim-native-state-proofs.md) now derives actual source acceptance and the exact encoded successor from arbitrary satisfying assignments and independent checked VM traces. Fresh JSON-tree certificates and native mutation checks cover the fixed claim plan. Real native cost/size and implementation agreement remain explicit assumptions. The [scoped native privacy proof](../development/private-claim-native-privacy-proofs.md) and fresh kernel/export audit now cover arbitrary successful native claim observations, including transcript activity and explicit communication-binding assumptions. [Exact byte/build certificates](../development/private-claim-artifact-certificates.md) now qualify the actual claim through independent immutable builds and retained-byte kernel checks. The [selected deployment audit](../development/private-claim-deployment-audit.md) joins that source authority to independently regenerated keys, the initialized native state and the actual finalized claim operation under explicit trusted-node assumptions.

The [source proof-audit foundation](../development/proof-registration.md) provides typed functional/privacy obligations, model-digest authentication, fresh kernel replay, exact statement checks and transitive axiom policy. The actual private-claim policy now passes both source obligations, with wrong-policy and changed-source rejection evidence. Checked counterexamples separate functional correctness, successful-only privacy and failure-channel privacy. [Generic scalar lowerer soundness and source completeness](../research/generic-scalar-preservation.md) now pass an independently pinned two-role kernel audit. Frontend, raw-byte implementation agreement, other native primitives and general ledger preservation remain mandatory assurance work. The selected claim has a separate qualified deployment identity join. Deployment receipts establish integration behavior. Whole-compiler assurance requires generic pass and lowering proofs or proved translation validation, including source completeness. No source proof or accepted receipt establishes the complete verified-contract chain alone.

[Structured host control](../development/structured-control.md) now supports lazy branches, short-circuit scheduling, witness suspension and invocation-local private staging in Rust and C++. Constant-aware disclosure analysis checks scalar return payloads and accumulated private control. Host scheduling remains visible to the host. The separate [native helper route](../development/native-helper-branches.md) now compiles witness-free branches and lazy expressions, reusing contract guard totalization. Focused Source/native checks cover a guarded cell update, inactive failures, lexical scope and zero-leaf aggregate sequencing. Aggregate structured state effects, host-plan native qualification and the complete guarded proof/ledger path remain open under #43.

[Guarded typed witnesses](../development/guarded-witnesses.md) now bind conditional providers to native slots through schema2, with skipped callbacks and native-enforced canonical inactive defaults. The scoped Session/native case covers witness predicates, both branches, a cloned continuation, unit/empty results and private staging. Existing schema1 artifacts remain byte-identical. Scalar helper state effects now have the integration below. Complete guarded proof/ledger qualification and schema2 preservation remain open under #43/#21.


[State-dependent typed witnesses](../development/structured-cells.md#state-dependent-typed-witnesses) now share a structured source body with cell/map effects and private staging. Lean emits paired host/native programs, constraining internal read slots to actual ledger reads. The Rust owner drives one native preparation cursor between source callbacks. A focused Native-cell case passes read 3 -> provider 7 -> write/read/return 10, inactive branch preservation, private staging, and essential host-response/metadata rejection checks. No new opcode, proof or deployment accompanies this slice. Aggregate state bodies, broader native combinations, portable SDK qualification and generic preservation remain open.

[Native byte packing](../development/fixed-bytes.md#native-byte-packing) emits `bytes_into_natives` for computed byte values through the existing typed source representation. Producer checks enforce exact chunk count, type and bounds. A native case covers the 31-byte boundaries and public result binding.

[Typed helper state](../development/structured-cells.md#typed-byte-and-curve-state) now admits existing byte, Jubjub and foreign scalar families through the source witness/ledger bridge. Logical callbacks bind to exact byte/point projections and foreign native input types. A focused contract changes typed cells and a byte-valued map through providers, with inactive and malformed-input/metadata checks. No new opcode, proof or deployment accompanies this slice. Foreign overload combinations, aggregate/nested helper state and general preservation remain open.

[Committed composite results](../development/committed-returns.md) now preserve helper entrypoint returns as Native fields with canonical logical views. The native receipt example binds eight fields to one typed record containing Bool/vector, enum, bytes and Unit values, checks active/inactive execution, and rejects omitted private-field disclosure. Empty composites retain zero-field logical views. This is selected native-checker coverage, without fresh proof/key generation or deployment qualification. Readable composite return declarations and cross-contract claims remain open.

[Native call arguments](../development/committed-returns.md#native-call-arguments) now bind ordered private Native parameters through the ZKIR input header, preimage and communication commitment. The selected state-update case checks exact argument values, no duplicate private transcript fields, and altered-argument rejection even with a fresh matching commitment. This is a prerequisite for native two-contract composition. Call-claim emission, typed wider arguments, hosted witnesses and multi-call forest assembly remain open.

[Native call-claim references](../development/native-call-claims.md) use the pinned nine-op kernel macro and pass a checked caller/callee partition with actual nonempty input and typed returns. Exact call identity, distinct commitments, guarded skip activity and source disclosure rejection have focused evidence.

[Native call forest assembly](../development/native-call-claims.md#assemble-a-native-call-forest) now constructs an unbalanced intent and checks the ledger order and each circuit preimage. The case covers a caller, its callee and an independent root. Checked verifier-key resolution, proof attachment and composed localnet acceptance remain open.

[Composed proof attachment](../development/native-call-claims.md#prove-a-composed-intent) now checks retained keys against installed operations and attaches two native V3 proofs to one intent. The sealed transaction passes the pinned ledger verifier with fee balancing disabled. Funded node submission, finality and state equality remain open.

[The first funded native composed transaction](../development/native-composition-receipt.json) finalized at block 27627. The native Rust adapter verified both call events in the exact extrinsic and matched each finalized contract state against the strict ledger prediction. This qualifies a caller and one leaf callee through the Rust client. Private-journal and foreign-language composition remain open.

The [separate-owner composition path](../development/native-call-claims.md#prove-calls-with-separate-witness-owners) finalizes one caller and callee after two Rust processes independently prove their calls against the same public draft. The coordinator exchanges canonical public offers and detached proofs. Private-journal recovery and foreign SDK bindings remain open.

[Generated Rust witness modules](../development/typed-witnesses.md#generate-a-rust-witness-module) are available on request for ledger entrypoints. The private-state counter exercised the generated inputs and provider replies through an authenticated bundle and native K7 proof preparation. The generated Rust layer relies on the same witness scheduler and capability checks as the shared SDK.

[Swift witness sessions](../development/swift-witness-sdk.md) run compiler-generated host-control plans through the shared Rust C ABI. The authenticated K7 witness produced local proofs, finalized development transactions and seedless journal recovery on macOS and the iOS simulator. Both runs committed staged private state after observing the finalized call. The iPhone slice links. Physical-device execution and additional wallet adapters remain open. [Public receipts](../development/swift-localnet-receipts.json)

Swift also generated K9 proofs for the original one-time claim from explicit private inputs and finalized both calls. The native checker rejected replay on the exact exported states. [Original claim receipts](../development/swift-private-claim-receipts.json)

[Kotlin witness sessions](../development/android-witness-sdk.md) run on an arm64 Android 35 emulator through the shared native runtime. The instrumentation test completed five callbacks, proved an authenticated K7 witness and finalized its development-ledger call. A seedless recovery client read the journal, checked the same sealed transaction and committed staged private state after finality. The original K9 claim also finalized from Android. The test rejected an altered secret and the native host check rejected replay against the finalized bytes. Physical-device evidence remains open. [Android claim receipts](../development/android-private-claim-receipt.json)

[TypeScript/WASM witness sessions](../development/web-witness-sdk.md) run in a dedicated Chrome worker. The typed test covers five correlated callbacks and staged private values, verifies a K7 call proof against an authenticated bundle, and rejects a mismatched witness binding. Browser funding, signing, finality and durable private-state recovery remain open.

[Explicit typed copy](../development/native-copy.md) closes the remaining non-deprecated opcode name in the pinned registry. The compiler registers all 40 non-deprecated names across the scoped source paths. The upstream enum also lists seven deprecated names. Full type and overload coverage, compiler assurance and application flows remain separate gates.

[Typed committed call arguments](../development/committed-returns.md#native-call-arguments) now cover scalar families and bounded bytes in direct entrypoints. The Rust checker exercises mixed ordered fields, preserves an independent private witness, and rejects a reordered header and malformed short byte chunk. Direct typed call declarations, full argument overload qualification and hosted argument authoring remain open.

[Typed call commitments](../development/native-call-claims.md#check-the-call-payload-against-a-declared-interface) check ordered arguments and expected results against the declared callee and lower to the existing native hash and ABI field encoding. The mixed source pair assembles a checked intent and rejects an altered expected result. Host plans keep generated bindings flat and retain evaluation of zero-width expressions.

[Registry-selected calls](../development/native-call-claims.md#bind-the-entrypoint-and-read-the-address-from-a-registry) use a ledger `Bytes32` address and a compiler-bound selector. The same caller deployment finalized calls to two addresses on localnet after a registry rotation. A stale route, wrong entrypoint or wrong bundle rejected. [Registry receipt](../development/native-registry-receipt.json)

[`requireContractCaller`](../development/native-call-claims.md#require-the-immediate-contract-caller) checks the immediate contract parent against the ledger's tagged caller. A funded Rust composition finalized at block 28533 and moved the protected balance from 10 to 13. The caller operation remains outside the pinned ledger context. [Authenticated caller receipt](../development/native-caller-receipt.json)
