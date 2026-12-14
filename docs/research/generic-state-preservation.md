# Generic native state preservation, issue 66

The current proof work targets the always-active scalar ledger call backend. It uses the actual Lean source evaluator, Impact and ZKIR lowerers, independent native expected statement, producer validator, strict relation decoder, and checked native VM model. It does not use Compact as an intermediate language.

## Current proof seams

- `GenericStateAdmission.lower_validated` and `lower_source_validated` expose the actual accepted Impact validation. `lower_circuit_validated` states the circuit check at `Capabilities.crypto`. `lower_guarded_trace` retains the fallible public-input plan and the ordered `Impact.GuardedEffectTrace`. The old unguarded effect-fold and scalar chunk equations were removed because guarded lowering does not satisfy them.
- `GenericStateAdmission.expected_operation_groups` records the production collector's ordered groups with `pieces.flatMap (fun piece => piece.1)`. A source operation can contribute more than one native field group. Per-operation semantic completeness needs explicit scalar-expression admission, which production crypto validation alone does not supply.
- `GenericStateCheckedReadTrace.lowerWithEffectBoundaries_guarded_read_metadata` and `GenericStateReadTape.lower_read_metadata` preserve projected read names and types under `GuardedScalarReadEffects`. Production `Impact.Read` descriptors also carry guard and provenance fields, so the legacy source record list is not equal to the full plan read list.
- `ScalarSourceReadTape.sourceReadInputs_sound` connects guarded source execution to the same projected read metadata and retains canonical values for each record. `GenericStateReadAssignment.source_read_metadata`, `sourceReadInputs_distinct`, and `assign_circuit_input` use that projection and explicit scalar-effect admission. The converse input and output environment helpers use the current `entrypointSeedAliases` and carry the same admission.
- `GenericStateGuardSoundness.accepted_requires_sound` covers a selected guarded source requirement under explicit scalar admission and successful plan assertions. `active_requires_true` recovers the raw condition only when the selected gate evaluates true. An inactive requirement can have a false raw condition while its totalized plan assertion succeeds.
- `GenericStateOutputSoundness.outputFold_sound`, `GenericStateOutputBindings.outputFold_bindings`, and `GenericStateOutputOrder.outputFold_source_bindings_validated` cover scalar-admitted output expressions with `scalarFragment` validation. Their bound and assertion premises require a successful optional term interpretation. Arbitrary crypto-validated opaque outputs are outside that scalar theorem.
- `ScalarSourceFrame.sourceFrame_of_requirements` constructs the typed source output frame from an accepted expected statement under `ScalarCircuitAdmission` and scalar read-alias premises. It follows the current seed, read-alias fold, output requirements, and source constraints. `GenericStateConverseNativeTrace` supplies the guarded scalar source tape, checked plan, and encoded successor on the converse path.
- `GenericStateProofRoles` remains the live issue-66 root. Its current-head combined replay and independent audit are pending the `expectedImpactPayloads` migration in `GenericStateNativeSchedule` and `ScalarStateSoundness`. The earlier immutable-source qualification below applies to its pinned historical commit.

## Immutable-source qualification

The public soundness and completeness roles now have an independent immutable-source qualification. The checked source is public commit [`675ac78`](https://github.com/awjreynolds/noctium/commit/675ac782161d61af501dea04c4e214643e091014), tree `e881b160b0d63b2b6e2fc02a9d97eeaa8f440663`. Its fresh archive matched 592 exact Git blob and mode entries. [CI passed](https://github.com/awjreynolds/noctium/actions/runs/44059916928), and `bash scripts/check-lean.sh` passed on the archive in 126.159 seconds. Fresh CLI output matched all eight retained Impact and ZKIR artifacts across profiles 3.2.0 and 3.2.1.

The final two-role export is 90,414,390 bytes with SHA-256 `28c25f37d4a5def604466d61252929139a87279cf0de302707dc59de66bab02a`. The independent audit passed in 549.623 seconds. It supplied the reviewed model export and explicit digest, checked the actual soundness and completeness theorem roles, replayed their data in a fresh Lean kernel, and found only `propext`, `Classical.choice`, and `Quot.sound`. All 11 adversarial cases were rejected. The qualified completeness result exposes the successful source read inputs and the equation binding its witness to the source-derived read assignment. From a successful original source call it constructs the decoded relation satisfaction and checked native trace, without assuming desired relation satisfaction, VM success, or a successor. Under its accepted-lowering, admission, and checked-plan premises, the soundness role establishes successful original source execution and its exact encoded native successor from an arbitrary satisfying assignment to the accepted relation.

The historical qualification capped each input export at 128 MiB and each replay process at 300 seconds. These are input and time limits, not a hard memory bound. The separate native checker passed five cases on each profile and rejected eight binding mutations. Those checks generated no proof and submitted no ledger transaction. Public machine-readable results are in [`qualification-evidence.json`](../../tests/generic-state66-public/qualification-evidence.json).

Reproduce the source and role audit from a fresh checkout of the pinned commit. Export the two roles from that source, then require the independently reviewed digest in the audit driver:

```sh
git clone https://github.com/awjreynolds/noctium.git noctium-generic-state66
cd noctium-generic-state66
git checkout 675ac782161d61af501dea04c4e214643e091014
bash scripts/check-lean.sh
lake env leanexport Noctium.Verification.GenericStateProofRoles -- \
  Noctium.Verification.GenericStateAcceptedSoundness.accepted_entrypoint_run_sound \
  Noctium.Verification.GenericStateConverseCompleteness.accepted_entrypoint_run_complete \
  propext Classical.choice Quot.sound > /tmp/generic-state-model.ndjson
python3 scripts/proofs/check-generic-state-proof-audit.py \
  --output-dir /tmp/generic-state-audit \
  --trusted-model-export /tmp/generic-state-model.ndjson \
  --trusted-model-sha256 28c25f37d4a5def604466d61252929139a87279cf0de302707dc59de66bab02a
```

For the finite native-checker reproduction and profile-specific compilation steps, use the existing [fixture instructions](../../runtime/tests/fixtures/generic-state/README.md). The mixed-schema and computed-output checks remain finite evidence. They do not establish general compiler preservation.

The proof result covers the current always-active scalar cells, typed map inserts and absence checks, over arbitrary admitted current state and spans. Map-value reads, general native guards, and aggregate ledger effects remain outside scope. The raw JSON parser, pretty printer, file I/O, compiler frontend, native primitive/Rust agreement, cryptography and chain trust remain separate evidence boundaries. The plan-tree certificate is exact at the Lean compiler's pure constructor. It does not alone authenticate an external file. Generic readMap and guarded control need later backend support. This does not establish whole-compiler verification or completion of goals G1–G6.

The fixed PrivateClaim source and certificate identities, and the historical scalar64 model authority, remain separate from this generic qualification. Four scalar proof helpers became public for this package. The independently rebuilt current scalar companion export has SHA-256 `932c7eced5658b2b8e1055ce4636e855b568333cbed96ffa509466cfd5cf3754` and passes fresh scalar role/type/axiom checks. The historical scalar64 pin is unchanged and correctly rejects changed current declarations. This separate companion pin applies to source `675ac782`, without relabelling either historical authority.

## Replay against current scalar lowering

The two roles retain their declaration names. The current propositions bind the exact decoded scalar call, including its raw argument header, to the accepted Impact plan and ordered native groups. Completeness uses the source read tape and the current output-definition budget to construct the assignment. It proves relation satisfaction, the checked VM run, and the encoded successor. Its always-active scope includes admitted scalar cells, typed map inserts, and absence checks with no public returns. The source and native hash models remain linked by an explicit hash-agreement premise. The soundness role also checks admitted scalar return values against the decoded output row.

The current two-role model export measured 232,348,735 bytes with Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and LeanExport 3.1.0. The current audit therefore caps each export at 256 MiB. The kernel still checks the exact role propositions under the existing transitive axiom policy.

```sh
lake build Noctium.Verification.GenericStateProofRoles
python3 scripts/proofs/check-generic-state-proof-audit.py \
  --output-dir .lake/generic-state-replay
lake env lean tests/Issue66GenericState.lean
lake env lean tests/Issue66OutputBinding.lean
```

The command above generates a model from the checkout for the replay regression. For independent qualification, pass the reviewed export and its separate pin with `--trusted-model-export` and `--trusted-model-sha256`. The historical pin applies to the source above.


## Guarded scalar ledger replay

The guarded roles use default ZKIR lowering with rewrites disabled. The source witness emits the production body with grouped ledger reads, plan guards, guarded Impact operations, and declared returns. Its profile checks residual strict row constraints on the deterministic assignment seeded by the source inputs and ordered ledger-read tape. Source success supplies the tape, evaluated operations, VM run, and exact successor through the source-to-VM proofs. Success alone does not admit the residual row constraints.

The soundness role takes an arbitrary assignment satisfying the ordinary decoded rows, canonical source input bindings, an admitted initial cell/map state, the admitted guard and scalar effect profile, and a checked candidate VM run. It ties exact ZKIR bytes to consumed observations and matches exact Impact bytes to the same ordered activity and statement fields. For admitted scalar return expressions, it proves the full source call result and its correspondence to the emitted return row. The proof bounds instruction rows and emitted output definitions separately. The supported profile excludes aggregate or foreign scalar bindings, recursive ledger state, and ledger effects outside `ScalarEffect`. The hash model, artifact admission, and Impact statement profile remain explicit premises.

The guarded two-role export fits the same 256 MiB per-file cap. Replay accepts candidate proofs only against the selected pair of pinned role propositions, using the same fresh kernel and transitive axiom policy as the always-active audit.

```sh
lake build Noctium.Verification.GenericStateLedgerWitness
lake env lean tests/ScalarLedgerWitness.lean
lake env lean tests/scalars/GuardedScalarWitness.lean
python3 scripts/proofs/check-generic-state-proof-audit.py \
  --guarded-ledger --output-dir .lake/guarded-ledger-replay
```

For independent qualification, export the two guarded roots from `Noctium.Verification.GenericStateLedgerWitness` with the three allowed axiom declarations. Supply that reviewed model and separate pin with `--trusted-model-export` and `--trusted-model-sha256`. The fixture checks both guard outcomes, ordered ledger reads and writes, a missing public binding, a changed producer row, and an invalid Boolean guard value. The cold hash capacity check covers multi-result instruction allocation.
