# Core promise checks

Run `python3 scripts/proofs/check-core-promises.py` from a trusted checkout on Linux with bubblewrap. The command checks the source pins, builds a temporary project and invokes `lake comparator --paranoid`. The [challenge](Challenge.lean.in) is an input to review separately from the [solution](Solution.lean). The runner copies the challenge verbatim as CoreChallenge.lean. No solution imports the challenge.

The [configuration](comparator.json) names every target. Lean 4.35.0 runs its kernel, leanchecker-paranoid, lean4lean, nanoda, con-leche and con-ron. The only allowed solution axioms are propext, Classical.choice and Quot.sound. The [manual](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) assumes trusted challenge imports and isolation from unreviewed code. The reviewer also trusts the runner, configuration, [source hashes](sources.json), [line selections](lines.json), toolchain and sandbox. Comparing two files from the same unreviewed change gives no independent approval.

For trusted local diagnostics on macOS, append `--local --definitions .lake/core-definitions.tsv`. This explicitly disables sandboxing. The TSV names each declaration in the challenge export, including private helpers, generated definitions, instances, constructors, recursors and Lean primitives. The challenge holes account for sorryAx there. A solution using sorryAx fails. Run `python3 scripts/proofs/test-core-promises.py` for the four rejection controls, with the same optional local mode.

On macOS with a warm compiler cache, the local command including the TSV export took 45.2 seconds. All six kernels accepted the solution. The challenge closure included 3,916 definitions and 12 opaque declarations among 9,224 names. Building Noctium.Compiler first took 128.8 seconds separately. These timings exclude queue waits and give no Linux sandbox timing.

## Coverage in inventory order

Each row names the corresponding target from the challenge. These are partial checks of the [24 promises](../core-promises.txt). An equation checks the stated composition, leaving the behavior of its components to review. A source selection checks only an ordered list of trimmed lines at fixed offsets from a unique declaration. Such a check says nothing about reachability, side effects, successful verification or the behavior of compiled Rust.

| Function | Target and limit |
| --- | --- |
| elaborateCompositePathWrite | elaborateCompositePathWriteOrder, source selection of record checks and term construction |
| Op.fields | fieldsInOrder, flatten the operation groups |
| Op.fieldGroups | checkpointGroup, only checkpoint 0xff |
| pathWriteCompositeOps | pathWriteCompositeOpsOrder, source selection of split, depth and insertion |
| compositeWritePathOps | compositeWritePathOpsOrder, source selection of type checks and call |
| appendEffect | appendCheckpoint, only checkpoint |
| lowerWithEffectBoundaries | checkedNames, success excludes the reserved prefix |
| lower | logicalPlan, projection of the checked result |
| nestPlan | rootLayout, root size and error location |
| bindPublicGuarded | guardedInputs, guard and ordered inputs, with the printed row |
| lowerLedgerOperations | orderedGroups, index, default guard and group iteration |
| lowerEntrypointBody | publicReturnLast, order of lowering stages, with the printed output row |
| lowerPrunedEntrypoint | checkedRelation, plan through producer validation |
| validateProduced | acceptedOriginal, exact success equivalence |
| expectedEntrypoint | physicalExpectation, derive from physical plan |
| validate | acceptedBounds, successful instruction and output limits only |
| operationJsonBare | bareDup, unguarded dup via nativeOperationJson |
| nativeOperationsJson | matchingGuards, indexed guard selection |
| nativePlanJsonChecked | nativePlanJsonCheckedOrder, source selection of schema checks |
| compileArtifacts | compileArtifactsOrder, source selection of target check before inspection |
| execute_next | execute_nextOrder, source selection of index and increments in two branches |
| finish | finishOrder, source selection of poison, completion, query and return |
| advance | advanceOrder, source selection of pending check, return and resume |
| verify_service_response | verify_service_responseOrder, source selection of size, V4 and verifier checks |

Both sides import the same implementation. Changing a shared helper in both exports leaves comparator without an independent reference for its original meaning. The runner checks exact bytes before compilation, including the compiler import closure and three Rust files. A change from dup 0x30 to 0x31 leaves fieldsInOrder true and fails the Impact source pin. Pins also flag unrelated edits in those files. No Rust dependency closure or ledger behavior follows from these checks.

## Qualification before this change

At 7f7b747c no core promise or qualification theorem ran through comparator. No script in scripts/proofs invoked con-leche or lean4lean. The [audit chain](../../research/lean-proof-audit-chain.md) records a historical experiment. Existing independent statement checks include pinned model comparison in ExportAudit, GenericStateExportAudit and AuditSDKScalar. Eight scripts mention leanchecker for registration, private claim artifacts, audit, lowering, privacy, state, scalar roles and SDK scalar replay. Fresh Lean kernel replay and axiom checks do not run a second implementation.

The complete uncovered lists are reproducible. `python3 scripts/proofs/statement-inventory.py` lists 5,311 proof declarations including helpers. `python3 scripts/proofs/sdk-propositions.py --json` lists 156 SDK declarations (46 boundary and 110 supplement). These inventories overlap. All 94 labels across the 15 [pinned replays](../../compatibility/proof-export-pins.json) lack comparator coverage, including foundation, escrow, mint, observer, claim, corpus, opaque byte and SDK. The new targets do not qualify any of those application theorems.

## Proof authoring and lint

The [Lean proof skill](https://github.com/leanprover/skills/blob/main/skills/lean-proof/SKILL.md) describes editing practice. The [Lean 4 workflows](https://github.com/cameronfreer/lean4-skills) add search, review, simplification and axiom checks.

| Advice | Existing check | Decision |
| --- | --- | --- |
| Check one tactic at a time, use done on open goals | Elaboration rejects unfinished proofs | Editing order leaves no reliable source evidence |
| Resolve syntax, types, goals, then warnings | Lean diagnoses errors, check-unrun-lean compares fixture warnings | Fail ordinary library builds on warnings too. A redundant simp argument previously stopped BurnFromKey late |
| Attack hard cases first, use temporary holes | code_rules/lean.py rejects sorry, admit forms, axiom and native shortcuts. Export audits inspect dependencies | Keep holes confined to the separate challenge and existing negative fixtures |
| Combine rewrites, try shorter simp proofs | unusedSimpArgs, unnecessarySimpa and unnecessaryRwa | Enforce existing warnings. Proof length alone gives no correctness signal |
| Generalize before dependent rewriting | Type checking rejects invalid motives | No extra syntax rule |
| Search before writing helpers and review axioms | Statement inventory, export pins and transitive axiom checks | Search order needs no gate. Comparator checks the reviewed types and axiom list |

Lean 4.35.0 registers 40 Boolean linter options in Init and Lean. Default-on options under linter are ambiguousOpen, checkUnivs, constructorNameAsVariable, defProp, deprecated, deprecated.arg, deprecated.deprecatedTarget, deprecated.module, deprecated.options, deprecated.syntax, deprecatedCoercions, doc.deferred, suspiciousUnexpanderPatterns, tactic.docsOnAlt, tactic.unusedName, unnecessaryRwa, unnecessarySimpa, unusedRCasesPattern, unusedSectionVars, unusedSimpArgs, unusedVariables, unusedVariables.funArgs and unusedVariables.patternVars. The consecutiveOnly modifier defaults on under disabled extra.dupNamespace. These are option defaults, not a claim every environment linter runs during elaboration.

The other 16 default off, including the all, extra and coreInternal groups. Two scoped unusedSimpArgs suppressions occur in ConfidentialTokenMintPending and ConfidentialTokenMintFrame. The existing code rule flags new suppressions. The library setting covers Noctium modules. Direct Lean invocations, standalone proofs and the executable root retain their own options. The existing check-unrun-lean library build uses --wfail and separately compares expected fixture warnings.
