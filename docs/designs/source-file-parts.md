# Parts of the source files that divide now

Line numbers at `2f8b76694`, 28 December 2026. The reasons and the graph are in [the design](source-file-size.md). Delete this page when the moves are done.

A number is the first line of a piece. The piece ends before the next number, whatever part that belongs to. A part with several numbers collects them in this order. An attribute, a doc text and a `set_option … in` go with the declaration below them.

**`Noctium/IR.lean`** → `Noctium/IR/`

- Term (expressions, ledger value types, constructor values): 7, 568, 994, 1039
- FabHashLayout: 187
- Program (inputs, outputs, state, effects, entrypoint, contract, capabilities): 408, 529, 983, 1004, 1168, 1506
- ExprValidation: 1551, 1578, 2003, 2073
- ConstructorValidation: 1501, 1571, 2075
- CircuitValidation: 2517
- EntrypointValidation: 487, 1980, 2054, 2818

**`Noctium/Backend/Impact.lean`** → `Noctium/Backend/Impact/`

- FieldGroups (operation and its fields): 21, 118, 1089. The names from 46 to 95 belong here
- PlanChecks (reads, plan, nested root, checks): 14, 657, 672, 2631, 2700, 3283
- PublicInputs: 2498, 2756, 2952
- AppendEffect (state schemas, storage operations, one effect): 96, 668, 1068, 1099, 1111, 1668
- GuardedEffects (activity and the loop over effects): 1537, 2056, 2836
- Lowering (whole plan and its JSON): 16, 111, 1104, 2678, 3039, 3287

**`runtime/src/client.rs`** → `runtime/src/client/`

- bound_transaction (policy, snapshot, receipts, signing): 1, 33, 124, 164
- public_reference: 31, 1145
- attempt (journal, recovery, submission): 121, 140, 1364
- tests: fixtures 2465 · receipts 2957 · recovery 3244 · directory_journal 3822 · refused_calls 4099 · funding_and_signing 4199 · attempt_endings 4430 · public_reference 4716

**`runtime/src/localnet.rs`** → `runtime/src/localnet/`

- funding: 66, 1105, 1806, 1910
- tests: block_time 2280 · record_collections 2518 · inclusion 3368 · cells 3570 · constructors 3700 · deploy_and_call 3968 · funded_ledger 4413 · merkle 4742 · events 4903 · token_recipients 5517 · maps 5891, 6368 · counters 6063, 6570 · opaque_cells 6805

**Tests of the other Rust files**

- `control.rs`: ledger_inputs 7915 · source_plans 8208 · byte_operations 8460 · hashes 8690 · curves 9030 · scalars 9450 · completion 9630
- `proof.rs`: preview_and_fees 3416 · maintenance 3571 · state_binding 3973 · activity 4304
- `native_ffi.rs`: one file from 1968
- `aggregates.rs`: one file from 2933
- `lib.rs`: private_config 4834 · stored_number_width 6554 · packed_return_view 6692 · opaque_bytes_codec 10362 · shared_binding 10500 · shielded_claim 10625

The shared helpers of these tests stay in one `fixtures` file or in the test `mod`. Test files do not import each other. The new parts share at most 8 private helpers each.

**Clean ends**

- `Frontend/Core.lean`: Syntax with the registries 28 to 841. Commands for helpers, witnesses and modules 9227 to the end
- `Helpers.lean`: Program 12 to 535
- `Witness/Semantics.lean`: StageErasure 10 to 435. BoundaryExamples 6132 to the end

**The other 63 files, 50 to 154 KB** are not measured for coupling. They divide only when somebody must add to one, with the three tests of the design. Good candidates by subject: the feature tests in Rust and Python, and the jobs of `ci.yml`.

## What makes a move hard

- **Private names.** Lean ties a private name to its module. `open_lowering` gives 40 names of `Zkir.lean` to 37 files through [one module name](../../Noctium/Verification/ReuseAccess.lean), and `open_source` does so for one name of `IR.lean`. `open_source` must point to `IR.FabHashLayout`.
- **Recursion and syntax.** A mutual block moves whole. Syntax must be imported before a file can quote it. Options, `open` lines and `set_option … in` do not cross files.
- **Rust tests.** They move to child modules, which may use private items of the parent. Their paths get one more segment, and `runtime-suites.json`, `native-row-checks.txt` and scripts name them.
- **The evidence register.** 83 files name one of the 16 largest files. Update `known-hits.json`, `bare-refusals.json`, `core-promises.txt`, `runtime-suites.json`, the feature matrices and `reviewed-inputs.json`. Hashes in records of past runs stay. The compiler digest covers all of `Noctium/`, so **every Lean move makes the evidence stale although the output is the same**. Do them in one batch.
- **Links.** 22 lines in the guides give a line number in one of these files. The link check does not see a wrong line. Link to a name.
