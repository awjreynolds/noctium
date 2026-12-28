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

**`Noctium/Compiler.lean`** (step A0a) → modules in the namespace `Noctium.Compiler`

- OperationJson, 43 KB: 18 to 686. Exposes 7 names
- StateJson, 21 KB: 687 to 1089. Imports OperationJson. Exposes 8 names
- PlanJson, 12 KB: 1220 to 1221 and 1229 to 1447, together with Night 205's printer. Exposes 6 names

**`Noctium/Backend/Zkir.lean`** (row 15) → `Noctium/Backend/Zkir/`, internal

- State: 1 to 331 without what is named below, but with `instruction` 150
- JsonRows: 333, 349, 676 to 695, 821 to 863, 1052 to 1073, 2532 to 2540
- ScalarsAndCurves: 352 to 1390, 1627 to 1670
- Bytes: 1391 to 1626, 1671 to 2200
- ForeignValues: 2201 to 2499
- Expressions: 2500 to 3553
- HashFieldCapacity: 3554 to 4115
- ExpressionCapacity: 4116 to 5157
- Entrypoint: 5158 to the end

Rust: see the three designs named in [the design](source-file-size.md#no-tight-coupling).

**Clean ends**

- `Frontend/Core.lean`: Syntax with the registries 28 to 841. Commands for helpers, witnesses and modules 9227 to the end
- `Helpers.lean`: Program 12 to 535
- `Witness/Semantics.lean`: StageErasure 10 to 435. BoundaryExamples 6132 to the end

**The other listed files, 50 to 154 KB** are not measured for coupling. They divide only when somebody must add to one, with the three tests of the design. Good candidates by subject: the feature tests in Rust and Python, and the jobs of `ci.yml`.

## What makes a move hard

- **Private names.** Lean ties a private name to its module. `open_lowering` gives 40 names of `Zkir.lean` to 37 files through [one module name](../../Noctium/Verification/ReuseAccess.lean), and `open_source` does so for one name of `IR.lean`. `open_source` must point to `IR.FabHashLayout`.
- **Recursion and syntax.** A mutual block moves whole. Syntax must be imported before a file can quote it. Options, `open` lines and `set_option … in` do not cross files.
- **Rust tests.** They move to child modules, which may use private items of the parent. Their paths get one more segment, and `runtime-suites.json`, `native-row-checks.txt` and scripts name them.
- **The evidence register.** 83 files name one of the 16 largest files. Update `known-hits.json`, `bare-refusals.json`, `core-promises.txt`, `runtime-suites.json`, the feature matrices and `reviewed-inputs.json`. Hashes in records of past runs stay. The compiler digest covers all of `Noctium/`, so **every Lean move makes the evidence stale although the output is the same**. Do them in one batch.
- **Links.** 22 lines in the guides give a line number in one of these files. The link check does not see a wrong line. Link to a name.
