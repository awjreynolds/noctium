# Compiler assurance status, 16 November 2026

This is a historical report. Its list of unproved boundaries describes 16
November 2026 and later work has narrowed several entries. For current status,
read the [assurance boundaries](../designs/architecture.md#assurance-boundaries),
the [proof goals](../ROADMAP.md#proof-goals) and
[where the evidence stops](../ROADMAP.md#where-the-evidence-stops). Later
theorems include:

- [`lowerCircuit_satisfiable_iff`](../../Noctium/Verification/ScalarTranslation.lean)
  relates source success to satisfying assignments of the emitted relation, for
  scalar circuits that meet its admission and hash-agreement premises.
- [`reuseComparisons_preserves_decoded`](../../Noctium/Verification/RangeDedup.lean)
  shows that comparison reuse preserves satisfying assignments of decoded
  scalar instructions, given earlier range checks.
- [`entrypoint_reuse_shipped`](../../Noctium/Verification/ReuseShipped.lean) shows
  that each cached row reused in an ordinary build of a ledger call can be undone,
  one at a time, without changing what the shipped rows accept.
  [`entrypoint_open_shipped`](../../Noctium/Verification/ReuseShipped.lean) shows
  the same for each opened point.
  [`entrypoint_unshared`](../../Noctium/Verification/ReuseApartLedger.lean) relates
  the shipped rows to a build that reuses none of them, for a call that passes an
  executable scope check. Byte leaves and byte packing are covered one place at a
  time. `entrypoint_visits_inside` in
  [ReuseDepth](../../Noctium/Verification/ReuseDepth.lean) lists those places in a
  ledger call that passes the same check. The
  [readiness record](zkir-optimization-readiness.md#what-the-reuse-theorems-say)
  gives the premises and what stays open.
- [`source_native_iff`](../../proofs/GuardedWitnessOperation.lean),
  [`mint_preservation`](../../proofs/ConfidentialTokenMintPreservation.lean) and
  [`iff_source`](../../proofs/ConfidentialTokenBurnSoundness.lean) relate source
  calls to circuits and ledger plans for three named operations, under their
  stated assumptions.

These theorems cover only the programs and premises they name. General ledger
lowering, agreement with the native Rust implementation and independent
security review remain open.

## Original report

Checked 2026-11-16. This report tracks [Establish semantic-preservation and backend conformance checks](https://github.com/awjreynolds/noctium/issues/21). The ticket remains open because the backend transformations and external ledger boundary are not fully proved.

## Kernel-checked compiler transformation

`Noctium.Passes.pruneCircuit` removes only constraints of the form `Expr.bool true`. It leaves inputs, outputs, source locations, other constraints, and their order unchanged. `pruneEntrypoint` applies this transformation to its circuit while preserving every state effect.

Lean checks these complete equality statements without added axioms or `sorry`:

- `pruneCircuit_validate`: validation returns the same result, including the exact first diagnostic and source span, for every capability profile and circuit.
- `pruneCircuit_run`: the executable reference evaluator returns the same result for every circuit, environment, and evaluation context. Equality includes missing or invalid inputs, noncanonical field values, constraint errors, hash-oracle errors, and named outputs.
- `pruneEntrypoint_validate`: contract-entrypoint validation is unchanged for every state schema and capability profile.
- `pruneEntrypoint_run`: the reference transition returns the same outputs and successor state, or the same error, for every initial state and environment.

The proof does not assume a particular Poseidon implementation, successful witness evaluation, or a valid input program. Two recursive helpers make source-order validation and execution explicit. They preserve the earlier evaluator's diagnostics and failure order. Tests cover successful output, empty constraints, missing inputs, unknown references, false-before-hash failure, and a reached hash-oracle error.

The native ZKIR lowerer applies the proven pass before relation and entrypoint lowering. The proof covers the pass's reference semantics. It does not prove the remaining ZKIR lowering correct.

## Current differential evidence

The [first native run](native-localnet.md) on Ledger 9 records finalized deployment and claim acceptance on the local net. This is finite execution evidence for an earlier target, not a compiler correspondence proof.

The earlier [local contract receipts](localnet-receipts.json) describe a historical packaging experiment. That backend has been removed. Current acceptance must use the native route and its own exact source, key, transaction, and receipt evidence. Public-network qualification remains separate.

## Actual contract proofs and source auditing

The [private-claim proof package](private-claim-proofs.md) imports the actual contract and proves its source eligibility equations, state transition, invariant preservation, framing and replay rejection. Its hash trace is an explicit oracle specification. It does not establish Poseidon secrecy, collision resistance or independently modeled tree membership. Six valid source mutations each fail the expected semantic proof clause.

The [proof-registration API](proof-registration.md) separates initialization, accepted-run correctness, enabled progress and non-vacuity. Privacy has its own obligation, based on canonical public inputs, public state and an explicit release policy. The current claim theorem compares successful executions. Failure behavior, proof bytes, host logs and timing are separate observables.

Fresh-kernel auditing authenticates a separately supplied trusted model digest, replays data-only Lean exports, matches exact expected obligation types and walks checked declaration bodies for transitive axioms. Only the pinned foundational `propext`, `Classical.choice` and `Quot.sound` identities are allowed. An admitted theorem, user axiom or native-computation axiom rejects. Kernel replay alone would accept derivations relative to those axioms, so replay is not the axiom policy.

Checked fixtures demonstrate the limits. A contract with an intentional private-value release is functionally correct but fails no-release privacy. A retained private unsigned subtraction passes the scalar disclosure checker and successful-only privacy, but its underflow exposes success versus failure and refutes all-outcomes privacy. Audit reports expose the exact scope, precondition, enabled condition and release definition.

These checks establish source-only guarantees. Independently reviewed specification pins, immutable source/import/build provenance, native lowering preservation, exact-byte certificates and deployed key/entrypoint binding form separate mandatory gates. Current reports keep `compiledContractVerified` and `specificationReviewVerified` false. No documented proof gap waives a required release proof.

The [standalone claim lowering proofs](private-claim-lowering-proofs.md) now establish soundness for arbitrary satisfying native assignments and completeness for eligible actual source executions, under an explicit hash agreement. A kernel-checked decoder certificate binds a freshly emitted quoted JSON tree to an independently specified target graph. The returned nullifier is authenticated by its final public Impact group. Standalone Output alone is a host observation. This selected relation proof does not establish byte-parser/build provenance, full contract-call state/transcript preservation or deployed identity. Those gates remain open.

## Unproved functions in the compiled circuit check

The compiler checks each lowered circuit against the typed source before it returns the circuit. Three functions of [this check](../../Noctium/Backend/NativeMeaning.lean) have two definitions. The theorems use the reference definition. The attribute `implemented_by` makes compiled code run a faster version, which uses object addresses. No theorem says that the two versions agree, so the faster versions are trusted code.

| Function | What it decides | Effect of a wrong result in compiled code | Present tests |
| --- | --- | --- | --- |
| `Term.equal` | Whether two symbolic values are the same. It also decides `==` on them. | The check could accept a row that differs from the source. | [ScalarNormalization](../../tests/ScalarNormalization.lean) compares all pairs of 15 small values with a derived equality. [NativeProducer](../../tests/NativeProducer.lean) compares all pairs of 22 small values, separately built chains of `add` at depths 1, 100 and 1000, and two more pairs. |
| `Term.dagStats` | The number of nodes and edges in a set of values | The check could apply its size limits wrongly. | One comparison with the reference in NativeProducer. That reference also uses the fast `Term.equal`. |
| `Term.boundsCovered` | Whether the circuit has every range limit that the source needs | The check could miss an absent range constraint. | One accepted and one refused case in NativeProducer. |

`Term.equal` changes its method after 256 pairs of nodes. Only the test at depth 1000 is made for the second method, with one equal and one unequal pair. No direct test of that method uses `hash`, `bytes`, `select` or shared objects. The tests of `Term.dagStats` and `Term.boundsCovered` use only small values. The remaining cases in NativeProducer run the whole check, and do not test the result of each function separately.

These claims depend on the three functions when their check runs as compiled code:

- Every claim for a program with the premise that the lowerer returned its circuit, such as `lowerCircuit circuit = .ok json`. In the [composition inventory](../compatibility/compositions.md) these are `circuit-*`, `entrypoint-*`, `guarded-*` and `comparison-reuse`. `scalar-folding` depends only on `Term.equal`.
- The shipped-artifact checks, [unguarded](../../Noctium/Verification/ShippedCertificate.lean) and [guarded](../../Noctium/Verification/ShippedGuardedCertificate.lean), because they lower the source again. `HelperShipped.bytes_follow_helper` uses the unguarded check.
- The `native_decide` results in [ScalarValidatedProgram](../../tests/ScalarValidatedProgram.lean) and [BoundedScalarsOpcodeProfile](../../tests/scalars/BoundedScalarsOpcodeProfile.lean). These are tests, and the axiom policy above refuses such a proof.

These do not depend on them:

- The theorems themselves, and every premise that the kernel evaluates. The kernel uses the reference definitions.
- The whole-call check behind `effect-call`, `effect-call-context` and `helper-call`, the caller check in [CallCertificate](../../Noctium/Verification/CallCertificate.lean), and the helper check behind `helper-circuit` and `helper-entrypoint`. Their compiled code never calls the three functions. They still trust compiled Lean when they run as compiled code.

A contract with private witnesses holds lowered witness circuits, so a program that builds the whole contract value also runs the three functions. The whole-call check takes only the state declarations and the entrypoint.

A search of `Noctium/` and `proofs/` on 2026-12-24 found no other `implemented_by`, and no `csimp`, `extern` or `opaque` declaration. A walk through the definitions that Lean loads for the compiler and the checks named here gave the same three functions. The lists above come from the calls in the compiled code. The other `unsafe` definitions implement source, compiler and proof commands, and no theorem is about them. Lean's own library has replacements of this kind, which are part of the trust in compiled Lean.

A `partial` function has a similar limit: the kernel cannot evaluate it, and no theorem describes its result. The lowerer reaches two, `layoutReturnFieldTypes` and `layoutByteRanges`, for composite returns. The helper check reaches `sourceLeafTypes`, `sourceLeafPaths` and `sequenceSubtype`.

## Unproved compiler and external boundaries

The following work remains before claiming full semantic preservation:

- Prove the ZKIR operation mapping, Native arithmetic and boolean representation, output/public-input binding, and witness ordering against a model of the accepted target semantics.
- Prove that the pinned executor meets the premises of the Lean theorems about common-subexpression elimination. Its current implementation uses serialized operation keys and exact input references, and the native conformance fixtures exercise it. Two theorems cover a ledger call that an ordinary build accepts. `entrypoint_reuse_shipped` shows that undoing one reuse of a cached row leaves the behavior of the shipped rows unchanged. `entrypoint_unshared` compares the shipped rows with a build that reuses no row, opened point or gate. If the pruned call passes the executable scope check `wellScoped`, both accept the same source inputs and show the same input stream, transcript and returned values. Both theorems are about an evaluator that meets `RangeRule`: a value that passes a range check passes every wider one. The second also needs `Lawful`. No theorem shows that the executor meets these two premises, or that every accepted ledger call passes the scope check.
- Prove the native Impact plan, field encodings, state layout, guards, and writes match the reference transition, including failure atomicity.
- Prove the native runtime plan materialization and ledger-parameter budgeting preserve the Lean state-transition semantics. Native acceptance experiments are recorded separately from formal correspondence.
- Preserve the scoped source privacy theorem through native public inputs, state, activity groups and communication commitments. Extend obligations as events, calls, structured control and additional types become supported.
- Bind actual contract proof exports and reviewed policies to exact source/import/build identities, generated circuit/plan bytes, native keys and deployed entrypoints.
- Review the external checker, prover, verifier, proof-server serialization, and ledger execution boundaries. Existing upstream formalization does not cover every current ZKIR instruction, as recorded in the [source capability audit](../research/midnight-zkir-capability-matrix.md).
- Complete independent security review before a production-readiness claim.

Lean's kernel checks the stated internal theorems. It does not verify the Rust, JavaScript, WASM, Docker services, upstream cryptography, or public ledger in this project. No end-to-end formal-verification claim is made.

## Reproduce the internal checks

```sh
lake build
lake env lean tests/Passes.lean
lake env lean tests/IR.lean
lake env lean tests/Claim.lean
lake env lean tests/Frontend.lean
lake env lean tests/ScalarPolicy.lean
lake env lean tests/Disclosure.lean
bash tests/cli.sh
bash tests/uint-cli.sh
bash tests/disclosure-cli.sh
bash scripts/proofs/check-private-claim.sh
python3 scripts/proofs/check-private-claim-audit.py
python3 scripts/proofs/check-private-claim-lowering.py
python3 scripts/proofs/check-registration.py
```

The external conformance commands, exact versions, and artifact limits remain in their linked reports so each piece of evidence stays tied to its own target boundary.
