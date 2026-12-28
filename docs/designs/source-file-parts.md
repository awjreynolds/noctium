# Parts of the source files that divide now

Line numbers at `2f8b76694`, 28 December 2026. The reasons and the graph are in [the design](source-file-size.md). Delete this page when the moves are done.

A number is the first line of a piece. The piece ends before the next number, whatever part that belongs to. A part with several numbers collects them in this order. An attribute, a doc text and a `set_option … in` go with the declaration below them.

**`Noctium/IR.lean`** → `Noctium/IR/`, by concept. "←" means "imports"; an import that another one brings along is left out.

- What a contract is made of. `Expression`: the typed expression. `HashLayout` ← Expression: fields and widths of a hashed value. `LedgerValue` ← Expression: nested ledger values, paths into them, record fields
- `Circuit` ← Expression: inputs, outputs, call and return views. `Effect` ← LedgerValue: events, claims, one state or token effect. `Contract` ← Circuit, Effect: state, constructor, entrypoint, contract
- What makes it valid. `ValidationBasis`: capabilities, diagnostic, types. `ExpressionValidation` ← HashLayout, ValidationBasis. `LedgerValidation` ← ExpressionValidation, LedgerValue. `CircuitValidation` ← Circuit, ExpressionValidation
- `ConstructorValidation`, `EffectValidation` ← Contract, LedgerValidation. `ReturnValidation` ← Contract, ExpressionValidation. `EntrypointValidation` ← CircuitValidation, EffectValidation, ReturnValidation
- `IR.lean` ← ConstructorValidation, EntrypointValidation: `Contract.validate`, the check of the whole contract
- Exposed, with the prefix `Noctium.IR.`: `validateStateScalar`, `validateCellOrKeyScalar`, `Constructor.validate`. The first plan exposed 9 names. The record-map lookups stay with the effect check, their only user

**`Noctium/Modules.lean`** → `Noctium/Modules/`, internal. Shared helpers are in `Noctium.Modules.Internal`; the front end and the module authors import `Noctium.Modules`.

- `Definition`: what an author registers. `Limits`: size limits and refusals. `DefinitionValidation` ← both: a registered module is well formed
- `Arguments` ← Definition, Limits: types and numbers put in for parameters. `Instance` ← Definition, Limits: an expanded module and the lookup of its members. `InstanceKey` ← Arguments, Instance: its canonical bytes and digest
- `Expansion` ← DefinitionValidation, InstanceKey: from a root to all instances
- `Operation` ← Instance: one entrypoint with its state effects and returns. `ContractPlan` ← Operation: state, constructor and entrypoints of a root, and the finished contract
- `Specialization` ← Arguments, ContractPlan: the generic circuits of a plan. `Modules.lean` ← Expansion, Specialization: answers one request
- 32 names are exposed, at most 8 by one part. The script proposed three parts with 22 names, but its parts mix concepts

**`Noctium/Backend/Impact.lean`** → `Noctium/Backend/Impact/`

- FieldGroups (operation and its fields): 21, 118, 1089. The names from 46 to 95 belong here
- PlanChecks (reads, plan, nested root, checks): 14, 657, 672, 2631, 2700, 3283
- PublicInputs: 2498, 2756, 2952
- AppendEffect (state schemas, storage operations, one effect): 96, 668, 1068, 1099, 1111, 1668
- GuardedEffects (activity and the loop over effects): 1537, 2056, 2836
- Lowering (whole plan and its JSON): 16, 111, 1104, 2678, 3039, 3287

**`Noctium/Compiler.lean`** (step A0a, done by Night 205's printer move). A proposal for its files, in the namespace `Noctium.Compiler`:

- OperationJson, 43 KB: 1 to 686. Exposes 7 names
- StateJson, 21 KB: 687 to 1090. Imports OperationJson. Exposes 8 names
- PlanJson, 12 KB: 1229 to 1447. Exposes 6 names
- One line from outside these ranges must come along: `artifactName`, 1220. The file names in 1229 to 1233 use it, and `compileArtifacts` uses them, so leaving it behind makes a circle

Nobody divides 1091 to 1227 otherwise, nor 1448 to 1513 and 1515 to 1769. Steps A0b to A3 rewrite them.

**`Noctium/Backend/Zkir.lean`** (row 15) → `Noctium/Backend/Zkir/`, internal

- LowerState: 154 to 183 without `fieldImmediate`, and `LowerM` 331
- JsonRows: 18 to 24, 150 to 151, 187 to 195, 333 to 335, 349 to 351, 676 to 695, 821 to 863, 1052 to 1073, 2532 to 2540. Steps B3 and B4 delete this file
- Steps: the rest of 1 to 413
- ScalarsAndCurves: 414 to 1390, 1627 to 1670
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

## Proposals for the other listed Lean files

**Not verified.** A script chose cuts between declarations, in the present order, with parts up to 45 KB and the fewest exposed names. It knows nothing about subjects, so whoever divides a file names the parts and may move a cut. Do this when somebody has to add to the file, not before.

| File | KB | First line of each part (KB) | Private names exposed |
| --- | --- | --- | --- |
| `Noctium/Semantics.lean` | 153 | 1 (15) · 328 (45) · 1166 (2) · 1219 (45) · 2012 (45) · 2842 (1) | 19 |
| `proofs/ConfidentialTokenTransferConservation.lean` | 114 | 1 (25) · 551 (44) · 1437 (44) | 9 |
| `proofs/EffectCallWalk.lean` | 99 | 1 (30) · 663 (37) · 1391 (32) | 7 |
| `Noctium/Verification/GuardedScalarWitnessAssembly.lean` | 97 | 1 (25) · 504 (45) · 1263 (29) | 12 |
| `Noctium/Verification/RangeDedupAcceptedArray.lean` | 94 | 1 (45) · 849 (43) · 1621 (5) | 2 |
| `Noctium/Verification/GenericStateCircuitParts.lean` | 93 | 1 (29) · 560 (42) · 1313 (22) | 13 |
| `Noctium/Verification/GenericStateExpressionScope.lean` | 91 | 1 (3) · 85 (88) · 1480 (1) | 6 |
| `Noctium/Verification/ReuseNarrow.lean` | 83 | 1 (43) · 896 (40) | 9 |
| `Noctium/Backend/NativeProducer.lean` | 81 | 1 (6) · 143 (45) · 988 (31) | 16 |
| `proofs/ConfidentialTokenNativeExpression.lean` | 73 | Next: arithmetic and curves, then Booleans and hashes | 12 |
| `proofs/EffectCallEffects.lean` | 65 | Next: from "Changes" to the end (14) | 1 |
| `Noctium/Helpers/Specialization.lean` | 78 | 1 (24) · 542 (42) · 1322 (12) | 12 |
| `Noctium/Verification/GenericStateEncoding.lean` | 68 | 1 (21) · 473 (45) · 1397 (2) | 1 |
| `proofs/ConfidentialTokenTransferLedger.lean` | 63 | 1 (35) · 732 (29) | 16 |
| `Noctium/Backend/NativeMeaning.lean` | 61 | 1 (18) · 394 (43) | 2 |
| `Noctium/Verification/ScalarCircuit.lean` | 60 | 1 (3) · 62 (44) · 869 (14) | 8 |
| `proofs/EffectCallSource.lean` | 60 | 1 (45) · 1002 (16) | 0 |
| `examples/openzeppelin/ConfidentialToken.lean` | 59 | 1 (2) | 0 |
| `proofs/JournalLifecycle.lean` | 58 | 1 (16) · 398 (42) | 5 |
| `Noctium/Verification/ReuseSites.lean` | 58 | 1 (21) · 411 (37) | 0 |
| `Noctium/Backend/RangeDedup.lean` | 58 | 1 (32) · 659 (26) | 4 |
| `proofs/ConfidentialTokenMintAccountFrame.lean` | 56 | 1 (11) · 237 (45) | 11 |
| `Noctium/Verification/RangeDedup.lean` | 55 | 1 (39) · 714 (17) | 4 |
| `Noctium/Verification/ScalarNormalization.lean` | 54 | 1 (11) · 210 (43) | 0 |
| `proofs/EffectCallAgree.lean` | 53 | 1 (6) · 158 (44) · 935 (3) | 0 |
| `proofs/ConfidentialTokenMintProcessorSound.lean` | 53 | 1 (44) · 905 (8) | 0 |
| `tests/CompositionInventory.lean` | 51 | 1 (45) · 887 (6) | 0 |
| `Noctium/Verification/ScalarValidationNativeDefinitions.lean` | 50 | 1 (43) · 882 (7) | 1 |
| `tests/NominalUInt.lean` | 50 | 1 (43) | 0 |

- `Noctium/Semantics.lean` waits for step S, the public interface. Divide it with S or after it.
- `NativeProducer.lean`: `validateInstruction` (485 to 987) gets a file of its own before step B5. `RangeDedup.lean` divides by pass.
- `GenericStateExpressionScope.lean` holds one theorem of 88 KB. Only a new proof makes it smaller.
- The script does not read contract source. `ConfidentialToken.lean` and `NominalUInt.lean` divide by entry and by feature.

**Not Lean.** 24 Rust files: the three designs cover the large ones, and the others divide by the feature they test. 11 Python, 2 JavaScript, 1 C++ and 1 shell file: by test class or by step of the script. `ci.yml`: reusable workflows. `noctium_native.h` belongs to a paused host.

## What makes a move hard

- **Private names.** Lean ties a private name to its module. `open_lowering` gives 72 names of `Zkir.lean` to 37 files through [one module name](../../Noctium/Verification/ReuseAccess.lean), and `open_source` does so for one name of `IR.lean`. `open_source` points to `IR.HashLayout`.
- **Recursion and syntax.** A mutual block moves whole. Syntax must be imported before a file can quote it. Options, `open` lines and `set_option … in` do not cross files.
- **Rust tests.** They move to child modules, which may use private items of the parent. Their paths get one more segment, and `runtime-suites.json`, `native-row-checks.txt` and scripts name them.
- **The evidence register.** 83 files name one of the 16 largest files. Update `known-hits.json`, `bare-refusals.json`, `core-promises.txt`, `runtime-suites.json`, the feature matrices and `reviewed-inputs.json`. Hashes in records of past runs stay. The compiler digest covers all of `Noctium/`, so **every Lean move makes the evidence stale although the output is the same**. Do them in one batch.
- **Links.** 22 lines in the guides give a line number in one of these files. The link check does not see a wrong line. Link to a name.
