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
`fdc5ad193b068e7598bbf1974f9985f72ec6225e096c51afdef6590cd9af1656`.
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

The host supplies canonical bounded values and the actual initial cell. A
different observed cell fails the VM comparison. The kernel checks the Lean
models under `propext`, `Classical.choice` and `Quot.sound`. The certificate
run trusts the executable, file I/O and source build. The caller authenticates
the source, imports, toolchain and hashes independently. Agreement of the
Rust parser, field implementation, prover, verifier and deployed ledger with
the models stays external. These roles cover only this operation and profile.

| Reviewed input | SHA-256 |
| --- | --- |
| examples/BoundedScalars.lean | e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e |
| proofs/BoundedScalarsVerification.lean | 6bb2fd1d52b8fe7aed49a0f431867741817fdd84001b6f5f5fa16e341b279496 |
| Target profile | 02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093 |
| BoundedScalars.apply.zkir | 42295d09dfeaf9420f607ea848875522a867dd6f34ce5e7c97c35b393b3c1364 |
| BoundedScalars.apply.impact.json | e1d29e220ab016de0df7366381ae4c634a4fdad193e34a1387ff8d3d328d1f2c |

## Reproduce

Run the [focused replay](../../tests/scalars/replay-bounded-scalars.sh) from the
repository root with Lean 4.35.0 and Rust 1.100.0.

```sh
bash tests/scalars/replay-bounded-scalars.sh
```

The script builds the [policy checks](../../tests/scalars/BoundedScalarsPolicy.lean)
and runs the independent [source sequence](../../tests/scalars/BoundedScalarsReplay.lean)
with isolated imports. One ledger-only compilation supplies both
[native tests](../../runtime/tests/bounded_scalars_replay.rs). Before executing
them, the script checks the manifest association and compares the profile,
Impact and ZKIR digests with the [retained operation record](../../tests/bounded-scalars-audit-evidence.json).
Both named tests must pass. The repeated-call case accepts totals 0, 0 and 2,
then rejects a sum of 3 and leaves the last accepted total at 2.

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
  --trusted-model-sha256 29dbd29d163481896ff02ef1c948a91a5242426f8f5d560570e84c8695fcf48d \
  --output-dir build/experiments/bounded-replay
```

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
checks both source reports against the reviewed profile, source and proof
export digests, assumption provenance and exact ledger manifests. The checker
rejects extra operations and constructors. A passing report establishes source
evidence for PrivateClaim.claim and BoundedScalars.apply only. Report authorship,
native preservation and deployed identity require separate evidence.
Run `python3 -B tests/test_foundation_source_profile.py` for mutation checks.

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
