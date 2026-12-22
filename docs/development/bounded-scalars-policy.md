# BoundedScalars policy replay

`BoundedScalars.apply` starts with a public `total` cell of zero. The public
`expected` input and `total` range from 0 to 510, inclusive. The private
`left` and `right` operands range from 0 to 255, inclusive. An enabled call
requires the operands to sum to `expected` and the prior total to be zero.
An accepted call writes the sum to `total`, the only ledger cell. The source
circuit produces `result` for the write. The entrypoint declares no committed
call returns.

| Case from total zero | Expected | Left | Right | Scoped result |
| --- | ---: | ---: | ---: | --- |
| Maximum bounded sum | 510 | 255 | 255 | Source and native accept. The new total is 510. |
| Incorrect expected value | 509 | 255 | 255 | The source circuit and native checker reject. Native preparation reaches the checker from total zero. |
| Impossible enabled predicate | 510 | 255 | 255 | The source policy has no reachable enabled call. |

The last row replaces only the enabled predicate of the source specification
with an always-false predicate. The reachability condition asks for an initial
state and inputs satisfying both the precondition and the enabled predicate.
The first row supplies a concrete witness to that condition and checks the
actual source run against the registered postcondition. The mutated policy
fails the same reachability condition for every candidate. The control leaves
the source contract and registered theorem unchanged.

The registered policy and proof names are
`Noctium.BoundedScalarsVerification.policy`, `functional` and `privacy`
under the same namespace. The [Foundation source profile](../../profiles/foundation-source-v1.json)
pins the `bounded-scalars-source-audit-v1` report kind and model SHA-256
`f9e8b76020fdb5314150f593bd8cbf155d7d1cb830b740c599696c03c4dd688f`.
The registered functional theorem covers canonical source inputs and states.
The source privacy theorem compares successful outcomes under the pinned
precondition, with equal public input, initial state and evaluation context.
The public ledger update repeats the sum already supplied as `expected`.
The policy declares no declassification releases.

The native replay uses the pinned Ledger 9.1.0.1 and ZKIR 3.2.1 profile with
locally initialized state and synthetic operands. The native evidence covers
Impact preparation, the ZKIR checker and the decoded state for these vectors.
Proof creation, finalized ledger execution and privacy of rejected calls
require separate evidence.

## Optimized operation proofs

The [operation theorems](../../proofs/BoundedScalarsOperation.lean) use the
registered source entry and the production 3.2.1 ledger emission with
`rangeAndAssertions`. Run the [certificate](../../proofs/BoundedScalarsIdentity.lean)
on the exact plan and circuit. Its acceptance is an explicit premise of both
theorems. The checker re-emits the selected entry, compares the complete plan,
parses the bytes and matches the [35 decoded instructions](../../Noctium/Verification/BoundedScalarsRelation.lean).
The [Impact proof](../../Noctium/Verification/BoundedScalarsImpact.lean)
evaluates all eight operations and checks the aligned reads and final slot.

* `Noctium.BoundedScalarsOperation.completeness` constructs a satisfying
  assignment for every successful source execution in the stated bounds.
  The transcript agrees with the decoded plan and the write stores the source result.
* `Noctium.BoundedScalarsOperation.soundness` takes an arbitrary satisfying
  assignment with public stream `[expected, old]` and private stream `[left, right]`.
  The constraints imply the sum and zero read. The registered source execution
  succeeds with the same postcondition, ordered observations and successor.
  Both roles check the empty committed return.

The [policy bridge](../../proofs/BoundedScalarsPolicyBridge.lean) starts
from an admissible invocation of the registered policy. Under the same
byte certificate, a satisfying assignment with matching streams implies
source success, the postcondition and the ledger invariant. A rejected
invocation has no such assignment. For two accepted assignments with
publicly equivalent invocations, the source outcomes and ordered Impact
groups agree. This last theorem excludes failures, timing and private
witness values. The [controls](../../scripts/proofs/BoundedScalarsPolicyBridge.lean)
check the maximum sum of 510 and reject 509 for inputs 255 and 255.
A control at public input 3 and prior total 0 succeeds for private
operands 1 and 2, but fails for 1 and 1. The successful-only privacy
theorem excludes this observable distinction.

The [reconstruction proof](../../proofs/BoundedScalarsReconstruction.lean)
starts with arbitrary native field streams and a satisfying assignment for
the certified call. The input instructions fix the public stream to
`[expected, old]` and the private stream to `[left, right]`. The width
checks and asserted comparisons establish all four bounds. The streams
identify one canonical source invocation and prior cell. Its execution
produces the exact sum, state update and ordered Impact groups.
`checkInputs_iff` proves the executable stream check accepts exactly when
some assignment satisfies the decoded call.

The [observed-state proof](../../proofs/BoundedScalarsObservedSoundness.lean)
also takes a separate entering cell and a canonical call frame. Given
satisfying streams and a successful decoded Impact step, the cell must
match the observed value. The theorem recovers the source result and the
exact successor. The replay accepts the frame for 1 + 2 = 3 from cell 0
and rejects its unchanged read against cell 1.

Host byte parsing and authentication of the initial cell stay outside this
proof. A different observed cell fails the VM comparison. The kernel checks
the Lean models under `propext`, `Classical.choice` and `Quot.sound`. The certificate
run trusts the executable, file I/O and source build. The caller authenticates
the source, imports, toolchain and hashes independently. Agreement of the
Rust parser, field implementation, prover, verifier and deployed ledger with
the models stays external. These roles cover only this operation and profile.

| Reviewed input | SHA-256 |
| --- | --- |
| examples/BoundedScalars.lean | e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e |
| proofs/BoundedScalarsVerification.lean | 9bf898d9d388b3d64dc9dc0e533c4b0d62523618ba7a026cd28f6c8cceb30691 |
| Target profile | 02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093 |
| BoundedScalars.apply.zkir | 42295d09dfeaf9420f607ea848875522a867dd6f34ce5e7c97c35b393b3c1364 |
| BoundedScalars.apply.impact.json | e1d29e220ab016de0df7366381ae4c634a4fdad193e34a1387ff8d3d328d1f2c |

## Sorted inputs and the prior cell

The [ABI proofs](../../proofs/BoundedScalarsABI.lean) start after Rust
has parsed the input map and read the prior cell. In sorted order the
three keys are `expected`, `left` and `right`. Each value must be a
canonical decimal string. The upper bounds are 510, 255 and 255.
The prior cell must fit the range 0 through 510. Under the existing
artifact certificate, the Lean checker accepts exactly the frames with
a satisfying decoded assignment.

[The Rust test](../../runtime/tests/bounded_scalars_abi.rs) consumes
27 [Lean cases](../../scripts/proofs/BoundedScalarsABI.lean) in the
bounded scalar replay. Four succeed. Three fail the circuit check, 19
have malformed inputs and one has an invalid prior cell. A separate Rust check exercises the
production parser before map construction.
Distinct names work in any order. The parser rejects repeated names in
`inputs` and `state`, including equivalent JSON escapes and identical values.
Private configuration errors report only the line and column.

### From raw configuration bytes to a source call

The [raw ABI proof](../../proofs/BoundedScalarsRawABI.lean) starts with
the exact bytes of a synthetic configuration. Lean's ASCII JSON parser
checks decoded member names before building a map. The envelope must
contain exactly `inputs` and `state`. With the artifact certificate,
`checkRaw_iff` equates acceptance with a successful source call on the
decoded bounded arguments and initial total. `checkRaw_native_iff`
connects the same decision to a satisfying assignment in the decoded circuit.

The [driver](../../scripts/proofs/BoundedScalarsRawABI.lean) preserves
the raw text inside each test vector. Rust passes those bytes directly to
`parse_private_config`. Six cases fail parsing, two fail state creation,
three fail preparation and two reach the circuit and fail there. Three
succeed, including a reordered input with escaped names and the sum 510.
For prepared calls the replay compares both ordered streams, then checks
the successor of each successful call.

The proof covers Lean's fixture grammar and a synthetic initial cell.
The Rust comparison covers these 16 cases. Rust also accepts optional
`negativeCases`, which the fixture grammar excludes. No claim extends to
arbitrary Serde inputs or authenticated ledger reads.

## Reproduce

The [declaration check](../../proofs/BoundedScalarsElaboration.lean)
compares the complete elaborated contract with a separately written
specification after removing source locations. The comparison covers
input order and visibility, types, constraints, guards, storage effects
and the empty public return list. For all in-range inputs and prior
totals, the evaluator agrees with direct addition and the zero guard.
Three controls swap input visibility, compare the prior total with one
and add a public return. Each change breaks declaration equality.
This check trusts the parser and frontend and excludes diagnostic text.

The [elaboration checker](../../scripts/proofs/check-foundation-elaboration.py)
replays the declaration, decision rule and three mutation theorems in a
fresh kernel. Foundation compares the result with the [five-root record](bounded-scalars-elaboration.json).
Both fresh and offline reviews show the propositions and axioms under
`BoundedScalars.apply`. The source profile excludes elaboration preservation,
so the role stays open. No claim extends to the parser or other entrypoints.

The [source history proof](../../proofs/BoundedScalarsSourceHistory.lean)
covers every finite sequence of in-range calls. From zero, successful
writes consist of zero or more zeros followed by at most one positive
total. From any positive total through 510, every call fails and the
state stays unchanged. The proof uses the source evaluator. Native
execution has separate coverage below.

The [observed history proof](../../proofs/BoundedScalarsObservedHistory.lean)
connects modeled decisions to this sequence. Accepted steps require the
certified artifacts, a satisfying circuit assignment and a decoded
machine successor. Refusal requires the frame check to fail against the
actual cell. A counterexample shows why a stale read alone fails to
establish refusal. The plan prepared for cell 1 fails against cell 0,
but the same source inputs succeed at 0 and write 3.

The [native replay](../../tests/scalars/replay-bounded-scalars.sh) compares
six [Lean steps](../../scripts/proofs/BoundedScalarsHistoryReplay.lean)
with Rust. Both start at zero. A wrong sum fails between two zero writes.
Writing three then prevents both a zero retry and another positive write.
Rust checks the prior cell, decision and decoded successor at every step.
This comparison exercises one history on the emitted artifacts.

The [Foundation replay](../../scripts/proofs/replay-foundation-source-profile.sh)
passes the fresh ledger emission to the [history checker](../../scripts/proofs/check-bounded-observed-history.py).
The checker verifies the manifest, 2,456-byte Impact plan and 3,048-byte
ZKIR call against their reviewed hashes. A separate executable checks
production serialization. Lean then decodes the exact plan and call byte
lists, checks the schedule and circuit, and proves both decision agreement
and the history shape. The two history theorems assume a modeled history
and a prior total at most 510.

The [kernel audit](../../scripts/proofs/AuditBoundedObservedHistory.lean)
replays four theorem roots from a 67,042,906-byte export. The checker
pins the proof and trusted axiom model before and after replay.
To audit an existing emission, run
`python3 -B scripts/proofs/check-bounded-observed-history.py --artifacts DIR`.
Adding `--export-proof NEW_FILE` writes a candidate for separate review
and skips kernel verification. These checks establish no deployment or
finality claim.

Run the [focused replay](../../tests/scalars/replay-bounded-scalars.sh) from the
repository root with Lean 4.35.0 and Rust 1.100.0.

```sh
bash tests/scalars/replay-bounded-scalars.sh
```

The script builds the [policy checks](../../tests/scalars/BoundedScalarsPolicy.lean)
and runs the independent [source sequence](../../tests/scalars/BoundedScalarsReplay.lean)
with isolated imports. One ledger-only compilation supplies the
[reconstruction controls](../../scripts/proofs/BoundedScalarsReconstruction.lean)
and all three [native tests](../../runtime/tests/bounded_scalars_replay.rs).
The controls check the axioms of six theorems and exercise four valid
streams and 14 refusals. They test each public field at 510, 511 and 512
before applying the sum and zero-read rules. Reversing private operands
1 and 2 preserves the sum and recovers a distinct invocation.

Before running the native tests, the script checks the manifest association
and compares the profile,
Impact and ZKIR digests with the [retained operation record](../../tests/bounded-scalars-audit-evidence.json).
All three named tests must pass. The repeated-call case accepts totals 0, 0 and 2,
then rejects a sum of 3 and leaves the last accepted total at 2.

### Replay the policy bridge in a fresh kernel

The [independent statements](../../scripts/proofs/BoundedScalarsPolicyModel.lean)
import the operation model without importing the bridge proofs. After the
build above, use the normal Lake dependencies for Lean 4.35.0.

```sh
lake build Noctium.Verification.GenericStateExportAudit
python3 -B scripts/proofs/check-bounded-scalars-policy.py \
  --trusted-model-sha256 9a4b5ee9509dfc5a195216ba66c13dea69ddbbe7eacbeeb519d9319db5319b44
```

Two independent builds reproduced the model digest above and proof export
`26bf45fef6cedf1164f84e8d13a3a5bd230584d1cc63d86c2ae0c14a9fbf17ff`.
The [kernel check](../../scripts/proofs/AuditBoundedScalarsPolicy.lean)
compares every proof with every statement. Five pairs match and the other
20 must fail. The report includes the actual propositions and axioms.
Changing one digit of the model pin stops replay before a report is issued.
Use `--export-model NEW_FILE` for an independent review after changes.
Compiling dependencies manually with asynchronous elaboration disabled
changes generated names in ArtifactCertificate. Review a changed export
before trusting a replacement digest. This check keeps byte certification
as a premise and grants no release approval.

### Artifact and source checks

The [identity fixture](../../tests/scalars/BoundedScalarsIdentity.lean)
checks a fixed assignment against swapped private streams. The replay
challenges the assertion, zero check, visibility, private names, state write,
profile, header, file bytes and file roles.

Use fresh output directories for the [kernel audit](../../scripts/proofs/check-bounded-scalars-operation.py).
Export the roots from the reviewed revision. Verify against the independent
digest below before accepting candidate proofs. The role audit rejects a
wrong pin, missing, swapped or weakened roles and a transitive forbidden axiom.
The executable certificate and native checks above remain separate.

```sh
python3 scripts/proofs/check-bounded-scalars-operation.py --export-model-only \
  --output-dir build/experiments/bounded-model
python3 scripts/proofs/check-bounded-scalars-operation.py \
  --trusted-model-export build/experiments/bounded-model/baseline-model.ndjson \
  --trusted-model-sha256 d16c33cec4c1c7593a995353885f77d2892419dfc0d37523d10acb3734b58fc8 \
  --output-dir build/experiments/bounded-replay
```

The operation model at revision `2819ddda1d3b1108788821dca19b1692bd5133b5`
has SHA-256
`a195193fe28c5ad05dd77d660589858ea18e8900b36af7f601dee4ee3ffe95c5`. Review
against the pinned export from `ba962f2421d3e3305e12b7af6b80f721243974f1`
found identical types and bodies for `soundness`, `completeness`, `Execution`,
`certifiedBytes`, `decode`, `ledgerEnv` and the registered policy. The canonical
context uses empty V1/V2 paged bindings, and the canonical ledger state has no
published pages. The axiom set remains `propext`, `Classical.choice` and
`Quot.sound`.

### Fresh report at revision `0aa3fc77`

The exact-head replay produced these outputs:

| Output | SHA-256 |
| --- | --- |
| report.json | a04fbc078f78fca070ceb2139824ccda975c0ac66e86a8ccff909d84cab9fbaf |
| report.md | ec41200ba491ca93ec233c23ecf1742086649f33f3bb7c336819acf0d6a5273a |
| proof-profile.json | a1e159675a94ed9c0e58c13f763078d2c8483ef59664429b83a6b34c1571c4b9 |
| proof-profile.md | d432f56a68a213c5d9ea0e1b490a5dc763781e88f52a7d2f4434726e21307ee9 |

The report marks `sourcePolicy`, `scopedPrivacy`, `artifactIdentity`,
`completeness`, `soundness` and `nativeChecker` passed. It leaves
`nativeProof`, `host`, `finalizedLedger` and `wholeCompiler` missing. The
profile marks `source-functional`, `source-privacy`,
`operation-soundness-completeness-roles` and `artifact-identity` checked. It
leaves `native-semantics`, `host-abi`, `finalized-ledger` and `whole-compiler`
missing. All operation proof rejection controls and report mutation checks
passed. The native replay tests passed 2/2.

### Historical model reviews

At ba962f2421d3e3305e12b7af6b80f721243974f1, the evaluator and source effects model
admit canonical OpaqueBytes up to 1 MiB. The shared evaluator changes the
source, operation and PrivateClaim export digests. Comparison with the prior
exports found unchanged policy roots, functional and privacy obligations,
and both operation theorem types and bodies. Lean regenerated evaluation
equations and two supporting proofs. The three allowed axioms are unchanged.

The model review at bad566b5e27452f86dc8280fd8a2dd5e8888f32b compared
the BoundedScalars source and operation exports and the PrivateClaim source
export with the reviewed models on 4ad17250. The shared evaluator and compiler
changed for sequence lengths, constructor defaults and shielded effects.
Both operation theorem types and proof bodies matched after resolving export
references and generated matchers. The source obligations and policies retained
their types and values. Some reducibility hints changed. Lean re-elaborated
the proof of `apply_effects_success` with the same statement. The three allowed
axioms stayed unchanged. The previous PrivateClaim pin rejected the new model
before review.

The separate [Foundation profile replay](../../scripts/proofs/replay-foundation-source-profile.sh)
reads its operation list, source paths, and audit adapter settings from the
versioned `foundation-source-v1` profile. The offline checker takes repeated
`--report OPERATION=PATH` and `--artifacts OPERATION=DIR` pairs. It requires an
exact match for each profile operation and rejects duplicate inputs, missing
entrypoints, extra constructors, role swaps, forbidden axioms, changed observer
scope, and unreviewed artifact bytes. JSON and text views use the same validated
evidence. The pinned profile covers PrivateClaim.claim and BoundedScalars.apply.
Both source reports include `selectedOperations` and `sourceProofCoverage`.
The BoundedScalars audit imports the proof module, asks Lean for the registered
proofs and checks the functional and privacy declarations against the single
entrypoint in the compiler manifest. Adding an operation requires a checker
adapter and reviewed source, proof and artifact pins in a new profile revision.
Report authorship, native preservation and deployed identity need separate evidence.

The [manual Foundation workflow](../../.github/workflows/foundation-source-evidence.yml)
runs the registration checks before replaying the source and strict policies.
Run `python3 -B tests/test_bounded_scalars_registration.py` for the BoundedScalars
registration controls and `python3 -B tests/test_foundation_source_profile.py`
for the shared profile controls.

On audited
main `50a8401061a53c1dfcb5091e6ffbf0f0d8524404`, the export from the existing
roots produced the Foundation source digest
`6dd2a58d3395eb55fc74644ac1b449a85e8d9f46c1804b0d7de01f7f89f0eee0`. The original reviewed revision
`5e843ebdfcfcc3b5656d842d7ccafa0eb375a2e7` reproduced SHA-256
`f570ba99a309ae2dd26d532a01ed38e98e2336c910e0fe634398cab0ae33c25e`.
The original pin rejected the current bytes. The original model paired with
the current proofs rejected the changed private declaration
`_private.Noctium.Types.Composite.0.Noctium.Types.layoutType._f`.
[Original audit report](../../tests/bounded-scalars-audit-evidence.json) ·
[Pin regression #1414](https://github.com/awjreynolds/noctium/issues/1414)

Parsed Lean exports contain 111 changed shared declarations, 31 additions
and three removals. The dependency changes include opaque composite layouts,
byte limits and extraction of the existing return evaluator into
`Entrypoint.evalReturns`. `BoundedScalars.apply` has no entrypoint returns.
The policy, subject, fixed evaluation context and five specification
declarations compare equal. Both theorem types match. The privacy obligation
and observer definitions retain their types and bodies, and the kernel checks
report the same role records, specification and privacy scope for both
matching model and proof pairs.

The [state-guard replay](native-unsigned-scalars.md#repeated-call-state-guard)
covers a valid sum rejected after a nonzero write.

## Operation report

Run from the repository root with the toolchains above. Each invocation
requires a fresh directory. The report driver runs the same ledger emission,
byte certificate and two Rust cases as the focused replay. It exports the
source and operation models from the compiled modules, checks the reviewed
pins and replays all four roles in fresh kernels. The artifact checker
selects the entry from the manifest and verifies the exact plan, ZKIR and
profile digests. The [negative controls](../../tests/test_bounded_scalars_report.py)
challenge the observer, roles, manifest and native identity before publication.

```sh
for run in 1 2; do
  python3 scripts/proofs/report-bounded-scalars.py \
    --output-dir "build/experiments/bounded-report-$run" || exit 1
done
cmp build/experiments/bounded-report-{1,2}/report.json
cmp build/experiments/bounded-report-{1,2}/report.md
```

The JSON and Markdown reports distinguish the successful local native checker
from a native proof. The missing gates cover native proving, host integration,
finalized ledger execution and whole-compiler verification. See [#101](https://github.com/awjreynolds/noctium/issues/101)
for release qualification. A saved report records the run. Reproduce the
checks from trusted source before relying on the result.

## Certified comparison reuse

The [byte certificate](../../scripts/proofs/BoundedScalarsCost.lean) checks
the default lowering and the opt-in comparison pass on the same source and
Ledger 9.1.0.1 profile. Two repeated comparisons become copies. For the
decoded programs, every assignment satisfies one exactly when the same
assignment satisfies the other, with the same streams, groups and returns.
The source soundness and completeness theorems retain the bounds above and
the requirement for zero entering total.

The [typed processor replay](mint-proof.md#comparison-reuse-and-processor-execution)
compares all three lowerings. It checks the two redundant range checks
removed from the original 37 instructions and both emitted copies. Run
`scripts/proofs/replay-mint-processor-histories.sh` with the local K15
parameter file in `NOCTIUM_MINT_PROOF_SRS` for the combined replay.

| Native measure | Default | With --dedup-range-checks |
| --- | ---: | ---: |
| Synthesis rows | 119 | 107 |
| K | 7 | 7 |
| ZKIR bytes | 3,048 | 2,990 |
| Instructions | 35 | 35 |
| Comparisons | 5 | 3 |
| Copies | 0 | 2 |
| Impact bytes | 2,456 | 2,456 |

The verifier keys differ. Both proofs verify against the same statement
using their respective keys. Swapping the keys fails in both directions.
The checker also rejects a removed assertion and changed write. Native
execution rejects an incorrect total and a stale read. The upstream
mock-compile sizes exclude key generation, proving, verification, time
and memory. A separate upstream compile reproduced both row counts and
serialized verifier digests. These results apply only to this operation.

Set NOCTIUM_BOUNDED_SCALARS_PROOF_SRS to the official bls_midnight_2p7 file.
Pass the [pinned native tool](native-toolchain.md) build directory containing
bin/zkir and build-manifest.json. The local replay emits JSON with all byte
digests, the measured delta and the certificate name.

```sh
scripts/proofs/replay-bounded-scalars-cost.sh "$ZKIR_BUILD_DIR"
```

A fresh local replay on 15 December 2026 used the compiler and test inputs
from `72441586`. All 134 Lean build jobs passed. The byte certificate and
both K7 proofs reproduced the values above, including the 12-row and
58-byte reductions. Both proofs bound the same ordered statement. The
native checks accepted 510, rejected 509 and rejected both exchanged
verifier keys. This replay measured circuit size only. The timing sample
below comes from the preceding day.

The same replay passed on `28361bcc` on 22 December 2026. It reproduced both
relation digests, the shared Impact digest, both verifier keys and the
statement digest listed below, with the same change from 119 to 107 rows at
K7. The certificate again refused a dropped sum assertion and a changed
storage write in each relation. The native checks accepted 510, rejected 509
and rejected both exchanged verifier keys. This run measured no proving time.

## Local proving-cost measurement

On 2026-12-14, the ignored [measurement harness](../../runtime/tests/bounded_scalars_cost.rs)
ran the exact default and `--dedup-range-checks` relations above. The host was
an Apple M3 Max MacBook Pro (Mac15,9), 16 CPU cores, 48 GB RAM, arm64, macOS
26.7.3 (build 25G342). Rust 1.100.0 built the `zkir-321` test profile. The
measurement used the official K7 SRS. Source and profile SHA-256 values were
`e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e`
and `02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093`.
Both compiler manifests had SHA-256
`3f33edf973b476d9cca7a8913b9aa41da24e7d9b8a085e501aca426471dde208`.
The default and optimized ZKIR digests were
`42295d09dfeaf9420f607ea848875522a867dd6f34ce5e7c97c35b393b3c1364`
and `7dc1f3afba1e67d76f8fbfa0229b599f1a654a0974e7a0b91e2c19f0b34a66f6`.
Both used Impact digest
`e1d29e220ab016de0df7366381ae4c634a4fdad193e34a1387ff8d3d328d1f2c`
and SRS digest
`e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d`.
The common ordered public statement digest was
`de2581236f18a02a86d50e51fe3c3aee11f25d6a184cd4de8006c121dc5e7d54`.
Verifier key digests were
`d8f9d926a3fd6b9edf6dcf59978727b9ea2b39d494f59e060840ce3fd9af4326`
and `971d1d159a44a4e5b7a634ca1ba56e98906d18e9e819463b6ac1eccd1aedafda`.

The harness generated each relation's key pair once, outside the timed trials.
It prepared the same zero-state call with `expected = 510`, `left = right = 255`
for every trial, checked the witness and successor state, and rejected
`expected = 509` and a stale total. Every child process loaded its relation,
SRS and saved key, timed only the native `prove` call with `Instant`, checked
the returned ordered public statement, verified its proof, and rejected a
changed public push. The separate [proof-binding test](../../runtime/tests/bounded_scalars_proof_binding.rs)
also rejects exchanged verifier keys. One warmup proof per relation preceded
20 post-warmup paired trials. Pair order alternated default/optimized and
optimized/default. `resource.getrusage(RUSAGE_CHILDREN).ru_maxrss` measured
each fresh proving child's peak resident set size in macOS bytes. RSS includes
the process, circuit, SRS, key, preparation, proof and verification. The harness
removed its generated keys and scratch directory after printing the digest-rich
result. No proof bytes were retained.

Warmup prove times were 44,084,292 ns (default) and 40,428,500 ns (optimized).
Warmup peak RSS was 21,610,496 and 21,757,952 bytes, respectively. All 42
proofs verified. The raw post-warmup results follow. Ratio is optimized prove
time divided by default prove time within the same pair.

| Pair | Default ns | Optimized ns | Default peak RSS bytes | Optimized peak RSS bytes | Ratio |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 40511250 | 41691667 | 21987328 | 21626880 | 1.029 |
| 2 | 41586583 | 41076875 | 21692416 | 21790720 | 0.988 |
| 3 | 41209375 | 41476750 | 21823488 | 21823488 | 1.006 |
| 4 | 41418458 | 41684959 | 21741568 | 21528576 | 1.006 |
| 5 | 42089792 | 41726083 | 21872640 | 21528576 | 0.991 |
| 6 | 41549042 | 48366833 | 21889024 | 21643264 | 1.164 |
| 7 | 41591125 | 40762708 | 21725184 | 21594112 | 0.980 |
| 8 | 41431083 | 42100041 | 21594112 | 21594112 | 1.016 |
| 9 | 41759958 | 42582917 | 21626880 | 21659648 | 1.020 |
| 10 | 41590375 | 41842167 | 21757952 | 21725184 | 1.006 |
| 11 | 38627250 | 41237084 | 21561344 | 21708800 | 1.068 |
| 12 | 39628042 | 41538000 | 21692416 | 21561344 | 1.048 |
| 13 | 39011000 | 39417958 | 21987328 | 21774336 | 1.010 |
| 14 | 38134459 | 38401791 | 21708800 | 21872640 | 1.007 |
| 15 | 39206584 | 38826459 | 21807104 | 21807104 | 0.990 |
| 16 | 39735958 | 38924083 | 21774336 | 21725184 | 0.980 |
| 17 | 40621125 | 38573542 | 21839872 | 21643264 | 0.950 |
| 18 | 40353459 | 40785167 | 21823488 | 21872640 | 1.011 |
| 19 | 40048834 | 41789125 | 21479424 | 21889024 | 1.043 |
| 20 | 40104917 | 42133500 | 21561344 | 21741568 | 1.051 |

Median default and optimized prove times were 40,566,187.5 and 41,507,375 ns.
The median paired ratio was 1.0087. Its interquartile range was 0.9911 to
1.0327. A 10,000-resample paired bootstrap of the median ratio, using seed
74 and percentile endpoints, gave a 95% interval of 0.9987 to 1.0244.
Median process peak RSS was 21,749,760 bytes for default and 21,716,992
bytes for optimized. The measured proof times do not support a speedup claim
for this operation despite the 12-row reduction.

To reproduce the trial run, point `NOCTIUM_BOUNDED_SCALARS_COST_DIR` at a
directory with `bs-baseline` and `bs-optimized` subdirectories containing the
pinned ledger emission. Set `NOCTIUM_BOUNDED_SCALARS_PROOF_SRS` to the official
K7 file. Run the ignored case with Rust 1.100.0. The harness rejects changed
input bytes.

```sh
NOCTIUM_BOUNDED_SCALARS_COST_DIR="$ARTIFACT_PARENT" \
NOCTIUM_BOUNDED_SCALARS_PROOF_SRS="$K7_SRS" \
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test bounded_scalars_cost \
  measure_cost -- --ignored --exact --nocapture --test-threads=1
```
