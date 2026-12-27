# BoundedScalars policy replay

> Current qualification needs evidence from R16-review, R6-a, R6-a1, R6-a4. See the [pending records](../compatibility/pending-evidence.json) before using the historical results.

The soundness claim needs evidence that the reader accepts the current compiler output. The statements below describe the result under the certificate premise.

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
`10a314b3bfe7b40e457da6c1af8265ff3576e911c9df0c88aae14d794ec4ee3b`.
The registered functional theorem covers canonical source inputs and states.
No theorem covers the constructor.
The source privacy theorem compares successful outcomes under the pinned
precondition, with equal public input, initial state and evaluation context.
The public ledger update repeats the sum already supplied as `expected`.
The policy declares no declassification releases.

The native replay uses the `midnight-ledger-10-zkir-4.0.0-rc.2` profile with
locally initialized state and synthetic operands. The native evidence covers
Impact preparation, the ZKIR checker and the decoded state for these vectors.
Proof creation, finalized ledger execution and privacy of rejected calls
require separate evidence.

## Optimized operation proofs

The [operation theorems](../../proofs/BoundedScalarsOperation.lean) use the
registered source entry and the production ledger emission with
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

The [profile checker](../../scripts/proofs/check-foundation-source-profile.py) pins the
source, relation and Impact digests of this operation.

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
Only the commit of the run may differ. The checker refuses uncommitted changes outside `docs`.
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
The retained operation record lists a 1,832-byte manifest, a 2,531-byte
Impact plan and a 2,726-byte ZKIR call. The history checker verifies the
manifest and artifact hashes against its reviewed inputs. A separate executable checks
production serialization. Lean then decodes the exact plan and call byte
lists, checks the schedule and circuit, and proves both decision agreement
and the history shape. The two history theorems assume a modeled history
and a prior total at most 510.

The [kernel audit](../../scripts/proofs/AuditBoundedObservedHistory.lean)
replays four theorem roots from a 67,042,906-byte export. The checker
pins the proof and trusted axiom model before and after replay.
To audit an existing emission, run
`python3 -B scripts/proofs/check-bounded-observed-history.py --artifacts DIR`.
It builds no library module and does not notice an old one, so build the
library first with `lake build Noctium $(git ls-files 'Noctium/*.lean' | sed 's/\.lean$//; s#/#.#g')`.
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
build above, use the normal Lake dependencies for Lean 4.35.0. The script
builds no library module and does not notice an old one, so run the
whole block again after every change in `Noctium/`.

```sh
lake build Noctium $(git ls-files 'Noctium/*.lean' | sed 's/\.lean$//; s#/#.#g')
python3 -B scripts/proofs/check-bounded-scalars-policy.py \
  --trusted-model-sha256 866f082a87a98e0af9c9009784c0a7d09df02d855fe267e48913e69e06ae0a51
```

The Foundation checker
[pins](../../scripts/proofs/foundation-bounded-completeness.py) the same model digest and proof export
`dea66727ad56393fac6d0480bc1231565c32b17af52c60d24637907a6fb7ea9f`.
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
  --trusted-model-sha256 0bee924d658619770bd183fcec14dfdf86a70f6da2e42feec63935484091fa7f \
  --output-dir build/experiments/bounded-replay
```

### Shared source profile

The [Foundation profile replay](../../scripts/proofs/replay-foundation-source-profile.sh)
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
profile. Repeated comparisons become copies. For the
decoded programs, every assignment satisfies one exactly when the same
assignment satisfies the other, with the same streams, groups and returns.
The source soundness and completeness theorems retain the bounds above and
the requirement for zero entering total.

The [typed processor replay](mint-proof.md#comparison-reuse-and-processor-execution)
compares all three lowerings. Run
`scripts/proofs/replay-mint-processor-histories.sh` with the local K15
parameter file in `NOCTIUM_MINT_PROOF_SRS` for the combined replay.

The [replay](../../scripts/proofs/replay-bounded-scalars-cost.sh) generates a
proof for each relation with its own key. Both proofs must bind the same ordered
statement, both Impact plans must be equal, and each exchanged verifier key must be
rejected. The native cases reject an incorrect total and a stale read. These results
apply only to this operation. No sizes from ZKIR 4 are recorded here.

Set NOCTIUM_BOUNDED_SCALARS_PROOF_SRS to the official bls_midnight_2p9 file.
Pass the [pinned native tool](native-toolchain.md) build directory containing
bin/zkir and build-manifest.json. The local replay emits JSON with all byte
digests, the sizes of both relations and the certificate name.

```sh
scripts/proofs/replay-bounded-scalars-cost.sh "$ZKIR_BUILD_DIR"
```

## Local proving-cost measurement

The ignored [measurement harness](../../runtime/tests/bounded_scalars_cost.rs) times
the default and `--dedup-range-checks` relations above. It pins the digests of the
source, profile, compiler manifest, both relations, the Impact plan, the K9
parameters and both verifier keys, and refuses other input bytes.

The harness generates each relation's key pair once, outside the timed trials.
It prepares the same zero-state call with `expected = 510` and `left = right = 255`,
checks the witness and successor state, and rejects `expected = 509` and a stale
total. Each trial is a fresh process that times only the native `prove` call, verifies
its proof and rejects a changed public statement. One warmup pair precedes 20
pairs in alternating order. The reported peak memory covers the whole process. The
separate [proof-binding test](../../runtime/tests/bounded_scalars_proof_binding.rs) also
rejects exchanged verifier keys.

No measurement on ZKIR 4 is recorded in the repository.

To reproduce the trial run, point `NOCTIUM_BOUNDED_SCALARS_COST_DIR` at a
directory with `bs-baseline` and `bs-optimized` subdirectories containing the
pinned ledger emission. Set `NOCTIUM_BOUNDED_SCALARS_PROOF_SRS` to the official
`bls_midnight_2p9` file. Run the ignored case with Rust 1.100.0.

```sh
NOCTIUM_BOUNDED_SCALARS_COST_DIR="$ARTIFACT_PARENT" \
NOCTIUM_BOUNDED_SCALARS_PROOF_SRS="$K9_SRS" \
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --test bounded_scalars_cost \
  measure_cost -- --ignored --exact --nocapture --test-threads=1
```
