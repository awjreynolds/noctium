# Parts of the source files that divide now

Line numbers at `2f8b76694`, 28 December 2026. The reasons and the graph are in [the design](source-file-size.md). Delete this page when the moves are done.

A number is the first line of a piece. The piece ends before the next number, whatever part that belongs to. A part with several numbers collects them in this order. An attribute, a doc text and a `set_option … in` go with the declaration below them.

**`Noctium/IR.lean`** → [14 parts](../../Noctium/IR/README.md) and **`Noctium/Modules.lean`** → [10 internal parts](../../Noctium/Modules/README.md). Done. The first plan of `IR` had 7 parts and exposed 9 names. The code allowed 3: the record-map lookups stay with the effect check, their only user, and the bind lemma with the entrypoint check. For `Modules` the script proposed 3 parts with 22 names, but they mixed concepts. The 10 parts share 32 names, at most 8 from one part, behind a namespace that the code rules guard.

`Noctium/Backend/Impact.lean` and `Noctium/Backend/NativeProducer.lean` are divided. [The page of the back end](../../Noctium/Backend/README.md#parts-of-impact) lists their parts.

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
- `Helpers.lean`: done by concept, not as an end, see below

**`Noctium/Witness/Semantics.lean`** (Night 233), by subject. Below, a name without a folder lies in `Noctium/Witness/Semantics/`. The last column names every direct import. A row imports only rows above it.

| Module | Subject | Imports |
| --- | --- | --- |
| `Witness/StageErasure` | Dropping private stages keeps every term, witness call and result in order | `Witness` |
| `Machine` | Requests, grants, the machine state, its monad and the two basic steps | `Witness` |
| `RuntimeValues` | Types, casts, equality, coercion and aggregates of runtime values | `Machine` |
| `HostBoundary` | What crosses to the host: grants, typed replies, recorded and replayed witness calls, staged writes | `RuntimeValues` |
| `NativeAdmission` | Which programs the model accepts | `Witness` |
| `ReplayInputs` | From a tape to the complete native inputs, and the theorem that keeps the bindings | `HostBoundary`, `NativeAdmission` |
| `Evaluator` | The mutual evaluator of terms and bodies with its environments | `HostBoundary` |
| `Witness/Semantics` | `recordInvocation` and `replayInvocation`, no replay proof | `Evaluator`, `ReplayInputs` |
| `RecordingRules` | A recording step keeps the earlier tape. State and journal may change | `HostBoundary` |
| `RecordingSafety` | The same for the evaluator | `Evaluator`, `RecordingRules` |
| `SuccessfulReplay/Relation` | Simulation of a successful run and its rules | `RecordingRules` |
| `FailedReplay/Relation` | Simulation of a failed run without boundary rejections | `SuccessfulReplay/Relation` |
| `OperationResults` | What follows the operands of an operator: no state change, stable result | `SuccessfulReplay/Relation` |
| `ErasedProgram` | Lookups and checks give the same for the erased program | `Evaluator`, `OperationResults` |
| `SuccessfulReplay/WitnessCall`, `HelperCall`, `Body` | One construct each | `ErasedProgram` |
| `SuccessfulReplay/Term` | Terms | `SuccessfulReplay/WitnessCall` |
| `SuccessfulReplay/Evaluator` | The induction | `RecordingSafety` and `Body`, `HelperCall`, `Term` of its folder |
| `FailedReplay/WitnessCall`, `HelperCall` | One construct each | `FailedReplay/Relation` and the same file in `SuccessfulReplay/` |
| `FailedReplay/Term`, `Body` | One construct each | `ErasedProgram`, `FailedReplay/Relation` |
| `FailedReplay/Evaluator` | The induction | the four files of its folder, `SuccessfulReplay/Evaluator` |
| `Witness/RecordReplay` | A recording without boundary rejections and its replay agree | `Witness/Semantics`, `FailedReplay/Evaluator` |
| `BoundaryExamples` | Runs with grants, refusals and failures | `Evaluator` |

This departs from the cut with the fewest shared names, 78, which put unrelated lemmas together. A cut by subject shares 130. They move to `Noctium.Witness.Semantics.Internal`, so no author sees them. `internal-modules.json` admits `Witness/RecordReplay` and the five SDK proofs that opened the private names of the old file with macros.

**`Noctium/Helpers.lean` and `Noctium/Helpers/Specialization.lean`** (done by Night 234). [The folder's README](../../Noctium/Helpers/README.md) names each part and its subject. Every part but one has 1 to 25 KB. Imports go only to parts above in the README, except that the front file stands on top. What the code said otherwise than the plan:

- *More parts.* The plan had 7 parts of up to 47 KB for `Helpers.lean`, chosen for the fewest shared names. The parts by concept are 18 and share 101 private names instead of 72. No part shares more than 23. `Specialization.lean` has 9 parts and shares 29.
- *Result types and layouts lie below everything.* Lowering needs `subtype` and two scalar rules, not the overloads. With `ResultTypes` and `AggregateLayout` as files of their own, `LoweredValues` and `LoweringState` do not import type checking.
- *`Trace` is no part of compilation.* Only tests use it, so only tests import it.
- *`TermLowering` stays over the limit* with 54 KB. It is one mutual block, so no move can cut it. It needs the step by family, where a function gets the recursion as an argument.
- *The front of `Specialization` imports `SignatureArtifact` without own use*, because `Frontend/Core.lean` reads both through it. Give `Core.lean` a direct import when it divides.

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
| `proofs/ConfidentialTokenNativeExpression.lean` | 73 | Next: arithmetic and curves, then Booleans and hashes | 12 |
| `proofs/EffectCallEffects.lean` | 65 | Next: from "Changes" to the end (14) | 1 |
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
- `RangeDedup.lean` divides by pass.
- `GenericStateExpressionScope.lean` holds one theorem of 88 KB. Only a new proof makes it smaller.
- The script does not read contract source. `ConfidentialToken.lean` and `NominalUInt.lean` divide by entry and by feature.

**Not Lean.** 24 Rust files: the three designs cover the large ones, and the others divide by the feature they test. 11 Python, 2 JavaScript, 1 C++ and 1 shell file: by test class or by step of the script. `ci.yml`: reusable workflows. `noctium_native.h` belongs to a paused host.

## What makes a move hard

- **Private names.** Lean ties a private name to its module. `open_lowering` gives 72 names of `Zkir.lean` to 37 files through [one module name](../../Noctium/Verification/ReuseAccess.lean), and `open_source` does so for one name of `IR.lean`. `open_source` points to `IR.HashLayout`.
- **Recursion and syntax.** A mutual block moves whole. Syntax must be imported before a file can quote it. Options, `open` lines and `set_option … in` do not cross files.
- **Rust tests.** They move to child modules, which may use private items of the parent. Their paths get one more segment, and `runtime-suites.json`, `native-row-checks.txt` and scripts name them.
- **The evidence register.** 83 files name one of the 16 largest files. Update `known-hits.json`, `bare-refusals.json`, `core-promises.txt`, `runtime-suites.json`, the feature matrices and `reviewed-inputs.json`. Hashes in records of past runs stay. The compiler digest covers all of `Noctium/`, so **every Lean move makes the evidence stale although the output is the same**. Do them in one batch.
- **Links.** 22 lines in the guides give a line number in one of these files. The link check does not see a wrong line. Link to a name.
