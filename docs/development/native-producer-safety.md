# Native producer safety

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Noctium now validates its emitted scalar ZKIR before returning an artifact from either public native lowerer. The compiler, descriptor registry, typed-statement normalizer and validator are Lean. No Compact compiler or runtime participates.

The registry follows the exact 51 instruction and 16 value-type inventory at native ZKIR revision `57039d9cb4648424f563197b07be89dd198df704`, which is ZKIR 4.0.0-rc.2. Four instructions and the `Accumulator` type serve circuits that check other proofs. Noctium does not offer them yet, and the validator refuses them. The producer emits IR version 4.0. The external native executable release, its source revision, ledger profile and host ABI remain separate identities.

## Supported extension contract

The [registry](../../Noctium/Backend/Native.lean) defines support per instruction and type. The [inventory test](../../tests/NativeProducer.lean#L138) expects 40 accepted instructions. Registered types include Native, Bool, Byte, Bytes, Jubjub points and scalars, and foreign curve values. Each operation has its own operand rules.

Each supported descriptor requires typing, encoding, privacy, effects, preconditions, guard policy, public-binding policy and exact field metadata. None has a default. A regression tactic verifies an omitted privacy/effect rule does not elaborate. Unknown instructions reject. Known unsupported inventory entries reject with an explicit implementation boundary. Registering a descriptor without an executable validation rule still rejects.

`NativeMeaning.lean` independently normalizes typed scalar expressions into symbolic field computations. `NativeExpected.lean` derives the input schema, ordered source assertions, returns, source range obligations and exact Impact group payloads from the validated, disclosure-checked typed program and native plan. This checks payloads and grouping rather than accepting a matching total field count. Input/read order, group boundaries and returned operands must agree. Required source assertions must occur in order, allowing intervening range assertions.

Symbolic equality is structural. An algebraic optimization needs its own preservation proof and a corresponding checked normalization change. This validator does not prove the entire lowerer correct or prove the native interpretation of the typed Impact plan.

## Executable checks

The validator checks exact JSON-AST fields, canonical minimal little-endian field immediates, Native type encodings, fresh SSA definitions and references before use. It tracks conservative upper bounds through Native arithmetic and explicit constraints. Assert, Not and selectors require an established Native 0/1 fact. LessThan requires both operands to fit its width before use. Supported widths are 1 through 248. Zero-width source integers use equality to zero.

Range obligations also cover declared Bool/UInt inputs and intermediate source expressions, including unused partial bindings retained by the frontend. An asserted bounded LessThan refines its referenced operand's upper bound. Missing input constraints, range assertions, source assertions, public groups or return bindings reject.

Exactly one final Output is mandatory. Standalone relations disable communications commitment and match their declared Native return signature. Ledger-call relations enable commitment and use an empty explicit return. Their exact typed Impact schedule supplies the public binding. This check does not authenticate runtime randomness, binding input, keys or an externally supplied ledger state.

The cases `public_input` and `private_input` of [`validateInstruction`](../../Noctium/Backend/NativeProducer/Instruction.lean) require a null guard unless the source specifies a conditional public ledger read. The Boolean guard must match the expected term. The case `impact` compares each Boolean guard with the source schedule, defaulting to one only for an empty schedule.

Current caps are 8,192 instructions, 4,096 operands per vector, 2,048 transcript input definitions, 256 returns, 65,536 symbolic nodes per computed value and symbolic depth 256. The retained Ledger 10 byte-storage fixture has 4,707 ZKIR instructions. These caps apply to the producer check.

## Typed Bool plan repair

The generated native plan previously represented a public Bool parameter or Bool cell read as `Expr.ref name : Expr.native`, although its schema supplied a Bool. Honest Lean materialization then failed its reference type check. Both cases now use an explicit typed Bool-to-Native cast, matching the existing UInt bridge.

`Impact.Plan.validate` checks generated field and guard expressions against the source/output/read type environment before returning a plan. The regression test reconstructs the former mistyped Bool reference and requires rejection. False and true public-Bool/cell-Bool materialization cases pass. The cast erases to the same native field operand, so the corresponding ZKIR bytes stay unchanged.

## Safety requirement map

This map covers all 22 inventory requirements. A checked scalar rule is not a completion claim for the whole native target.

| Inventory requirement | Current evidence and remaining boundary |
| --- | --- |
| WELLFORMED | Executable SSA/reference and single-final-Output checks, malformed producer tests. Source-to-native preservation remains separate. |
| TYPECHECK | Instruction descriptors constrain operand types and generated Impact fields. |
| BOOLEAN | Assert, Not, selectors and guards require Boolean values. The registry also includes typed Bool operations. |
| RANGES | The validator checks scalar bounds and operand widths before LessThan. |
| GUARDEDINPUTS | A mismatched public read guard or Impact activity guard fails validation. |
| PUBLICBINDING | Exact symbolic public payload/group/read/return schedule checked against typed source/plan. Native ledger interpretation still depends on its separately tested codec and runtime. |
| DISCLOSURE | DF-00 runs before source/native lowering, and descriptors require privacy metadata. Broader native/function/composite privacy analysis remains open. |
| PRIVATEHOST | Outside this producer check. Provider capability, persistence, cancellation and accepted-outcome journal work belong to the native runtime track. |
| COMMITMENT | Header mode and return shape checked. Real randomness, call binding, key identity and encoded preimage agreement remain native assembly/verifier obligations. |
| CANONICAL | The producer checks immediate encodings. The runtime separately decodes witness values. |
| DEPENDENCIES | New compiler checks are Lean-only. Existing pinned native tools remain external dependencies. Compact stays absent from the execution dependency closure. |
| PROOFBOUNDARY | Raw checker observations and native keygen are reported separately below. Malicious internal-witness proving and complete verifier soundness remain open. |
| LEDGERTRANSCRIPT | Exact current typed payloads, activity groups and read ordering checked. Ledger codec semantics, actual costs and guaranteed/fallible partitioning remain separately qualified runtime obligations. |
| COMPOSITION | This check does not establish cross-contract interface or key identity. |
| FAILURE | Ordered source assertions and scalar partial-expression checks retained. Structured partial failure, host outcomes and persistence remain separate packages. |
| LEDGERASSETS | No asset primitive is enabled by this registry. Conservation, ownership, authority and change require the asset implementation packages. |
| LIFECYCLE | Constructors, sealed state and maintenance/authority operations require native ledger lifecycle work. This gate does not qualify them. |
| RESOURCE | Current instruction/vector/symbolic/schema caps enforced. Whole-source, proving-memory and host/network budgets remain a wider policy. |
| SOURCEPROVENANCE | Registry drift test matches all 51/16 names to the pinned source inventory. Executable hashes, artifact authentication and deployed-key identity remain separate provenance checks. |
| FORMAT | Exact current producer JSON-AST schema and IR 4.0 checked. Tool release, ledger and host ABI versions remain independent and profile-validated. |
| HASHALIGNMENT | The registry distinguishes Native vector hashing, fixed bytes and aligned persistent hash preimages. |
| MALICIOUSWITNESS | Raw out-of-range/wrong-statement tests exercise the official checker. This does not replace internal-witness or full native soundness proofs. |

## Qualification results

`tests/NativeProducer.lean` checks the complete inventory order/source pin and 65 positive/negative producer cases, plus the missing-metadata tactic and scoped Lean facts. It covers duplicate/missing SSA, exact fields/types, malformed/noncanonical constants, Assert Booleanity, ordering of constraints, LessThan widths, input guards, partial-op rejection, missing/reordered bindings and missing/reordered source assertions. It also executes the Bool materialization regressions.

`runtime/tests/raw_circuit_checker.rs` makes these observations with the checker and the key generation of the linked ZKIR 4.0.0-rc.2 library:

- Assert of literal one passes the checker. Assert of literal two fails the checker, while key generation succeeds. Keygen success establishes geometry construction only. It does not establish a satisfying witness or proof.
- Two empty Output instructions pass the checker and keygen. A false assertion after Output still executes and rejects. The Lean producer rejects both malformed output structures.
- A guarded-off PrivateInput followed by inversion of its default zero still rejects. The input guard does not skip the following operation.
- A source public Bool accepts zero/one and rejects two or a changed bound return. Ranged LessThan rejects an out-of-range raw witness.

No malicious internal-witness proof or new ledger transaction was produced for these raw observations. Full native soundness and verifier-boundary work remain open. The raw fixture runner deliberately bypasses the Lean gate to measure upstream behavior and is not an artifact-production route.

The [Foundation checker](../../scripts/proofs/check-foundation-source-profile.py) pins the private-claim circuit at SHA-256 `5eff684bae68dafcd4cee2037e1368c39e84e1f7af3d40188d4bb14226b59eb2`. This pin alone gives no current-source qualification.

## Reproduce

```sh
lake build
lake env lean --run tests/NativeProducer.lean
.lake/build/bin/noctium compile tests/NativeProducerSource.lean --output /tmp/noctium-producer-bool
NOCTIUM_PUBLIC_BOOLEAN_DIR=/tmp/noctium-producer-bool \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --test raw_circuit_checker -- --include-ignored
```

## Scoped facts and trust boundary

Lean proves that `requireBoolean` accepts exactly the tracked upper bounds at most one, that values below such an accurate bound are zero/one, and that the output-shape guard requires its executable single-final-output predicate. An unsupported descriptor cannot satisfy `requireInstruction`. Disclosure annotations preserve the normalized symbolic value and its range obligations.

These facts do not prove the abstract bounds sound for every native implementation or prove the normalizer preserves source semantics. They rely on audited native instruction behavior and the typed-source checks. The expected statement is derived by the public source lowerers after type/disclosure validation. A raw caller inventing an `Expected` record gains no source authorization, authenticity or complete compiler-correctness proof. Handwritten native artifacts remain a separate trust boundary.
