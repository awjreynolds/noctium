# Core promise checks

The original 24 checks comprise 3 general properties, 9 copies of function bodies, 3 single cases and 9 text comparisons. A body copy holds by definition and proves no behavior beyond the definition. The comparator now checks the 15 original Lean statements plus three general properties (`guardsAligned`, `acceptedSchedule`, `instructionOrder`) and one event case (`pausedLog`). The 19 Lean statements comprise 6 properties, 9 body copies and 4 single cases. Python checks the nine text pins separately. No kernel checks those pins.

Run `python3 scripts/proofs/check-core-promises.py` from a trusted checkout on Linux with bubblewrap. The command checks the source pins, builds a temporary project and invokes `lake comparator --paranoid`. The [challenge](Challenge.lean.in) is an input to review separately from the [solution](Solution.lean). The runner fills each `{{proof}}` in the challenge template with `by sorry` for CoreChallenge.lean. The runner copies the solution verbatim. No solution imports the challenge.

The [configuration](comparator.json) names every target. Lean 4.35.0 runs its kernel, leanchecker-paranoid, lean4lean, nanoda, con-leche and con-ron. The only allowed solution axioms are propext, Classical.choice and Quot.sound. The [manual](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) assumes trusted challenge imports and isolation from unreviewed code. The reviewer also trusts the runner, configuration, [source hashes](sources.json), [line selections](lines.json), toolchain and sandbox. Comparing two files from the same unreviewed change gives no independent approval.

For trusted local diagnostics on macOS, append `--local --definitions .lake/core-definitions.tsv`. This explicitly disables sandboxing. The TSV names each declaration in the challenge export, including private helpers, generated definitions, instances, constructors, recursors and Lean primitives. The challenge holes account for sorryAx there. A solution using sorryAx fails. Run `python3 scripts/proofs/test-core-promises.py` for rejection controls, with the same optional local mode.

The original macOS run at f3b9b3b7a passed all six kernels for 15 Lean statements. Nine additional equalities compared lists of strings. Those equalities have left both Lean files.

The [opcode schedule](../../../Noctium/Verification/ImpactOpcodeSchedule.lean) lists expected instruction heads for each operation independently of fieldGroups. Reviewers must check this pinned table. Equality of the lists of heads checks group count, order and literal opcodes. It leaves payload lengths and contents unchecked, including whether a decoder consumes each entire group. The checked constructor accepts operands from 0 through 15. An index counts keys after the first slot. The group for an invalid operand is empty, which logical validation, nesting and ZKIR binding reject.

The [Lean instruction decoder](../../../Noctium/Verification/LedgerInstruction.lean) reads evaluated fields and imports no encoder. A [table](../../../Noctium/Verification/LedgerInstructionMeaning.lean) lists the ledger instructions that each operation means. It imports the operation type and no encoder. The table states event tags and sizes, claim slots, coin digest domains and the order of digest inputs itself, without the compiler's definitions. The curve, hash and expression semantics are shared with the compiler. Reviewers must check this table. [lowered_groups_mean](../../../Noctium/Verification/LedgerInstructionRoots.lean) proves for a successful `lowerLedger` that the groups and the listed instructions correspond one to one. Each group whose fields evaluate successfully reads as the evaluated instruction of the table and consumes exactly its own fields, whatever follows. The theorem has two premises: the evaluation modulus is the ledger field, and the contract has at most 256 state fields. Both plan validators and `checkOperands` refuse byte widths, native field lists and record atom counts of 2^32 or more, before they build the groups.

[instruction_exact](../../../Noctium/Verification/LedgerInstructionFields.lean) proves that the decoder accepts only the written form of the instruction it returns. The written form there is a Lean copy of the ledger's field encoding. The comparison test below checks the copy against the pinned code on its cases. A Compress atom holds a projection of the original value, so an executable operation cannot be rebuilt from the fields. The table keeps the same projection.

The [comparison test](../../../tests/LedgerInstructionChanges.lean) covers the instruction itself for 153 groups. The pinned ledger encoder writes 95 of them. Lean and the [replay decoder](../../../runtime/src/bin/noctium-replay/statement.rs) must give the same verdict on each changed, removed or inserted field. The replay decoder does not execute a group with a Compress atom. The test reads such a group again with each Compress tag as a Field tag, which has the same width, so the pinned code also judges every other field and the end of the group. Both refuse the ledger's Noop, optional alignment segments, filled trees and maps with values, which the compiler never writes. `pausedLog` checks the final group of the Paused event in [StandardEvents](../../../examples/StandardEvents.lean).

## Coverage in inventory order

The middle column quotes the [24 promises](../core-promises.txt). A text pin compares trimmed lines at fixed offsets from a unique declaration. Exact source hashes already reject every edit to a pinned file. The selections help readers locate the relevant lines. They establish no reachability, side effects, successful verification or behavior of compiled Rust.

| Function | Promise | Check and limit |
| --- | --- | --- |
| elaborateCompositePathWrite | Append a typed record write or reject a path outside a named record. | elaborateCompositePathWriteText selects record checks and term construction. |
| Op.fields | Encode the transcript fields of one operation in ledger order. | fieldsBody flattens the groups. Order depends on fieldGroups. |
| Op.fieldGroups | Return one transcript field group per native opcode in execution order. | checkpointGroup covers checkpoint 0xff. instructionOrder proves one group per scheduled opcode in order after successful lowerLedger. Only group heads are compared. |
| pathWriteCompositeOps | Produce a keyed record insertion or reject an empty path or a depth above fifteen. | pathWriteCompositeOpsText selects split, depth and insertion. |
| compositeWritePathOps | Return record write operations or reject a mismatched record type or field type sequence. | compositeWritePathOpsText selects type checks and the call. |
| appendEffect | Extend the plan for one effect or return a lowering error. | appendCheckpoint covers only checkpoint. |
| lowerWithEffectBoundaries | Return a checked plan with the exclusive operation end for each effect or reject the entry. | checkedNames excludes the reserved prefix. No check of effect ends or validation. |
| lower | Return the validated logical plan for an entry or its diagnostic. | lowerBody checks projection only. A separate theorem, lower_validated, proves validation. |
| nestPlan | Place logical operations in the contract root or report a layout error. | nestPlanBody copies the call and error location. guardsAligned proves an empty schedule or one slot per nested operation after successful ledger lowering. No guard identity claim. |
| bindPublicGuarded | Emit an impact row with the given guard expression and ordered input wires. | bindPublicGuardedBody copies guard lowering and ordered inputs. |
| lowerLedgerOperations | Reject an invalid operand or mismatched schedule, or bind each opcode group under its operation guard. | ledgerOperationsBody copies the schedule and operand checks and the group loop. Empty schedules and explicit absent guards mean true. |
| lowerEntrypointBody | Emit the entry constraints and ledger transcript followed by the public return row. | entrypointBodyStages copies the lowering stages. |
| lowerPrunedEntrypoint | Return the logical plan and checked ledger relation for a pruned entry or a diagnostic. | prunedEntrypointBody assumes a pruned entry and copies the pipeline through producer validation. |
| validateProduced | Return the original program only if the producer accepts the supplied expectation. | acceptedOriginal proves both directions of the success equivalence. |
| expectedEntrypoint | Derive the expected statement from the entry and its physical ledger plan or return a diagnostic. | expectedEntrypointBody copies expectation construction from the physical plan. |
| validate | Reject a missing input, activity group or assertion required by the supplied statement. | acceptedBounds covers resource limits only. Alone this misses the promise. acceptedSchedule counts raw inputs, input instructions and impact rows, and proves the assertion cursor reaches the required length with at least as many assert rows. Auxiliary assertions need not advance the cursor. No independent payload or guard equality proof. |
| operationJsonBare | Encode one unguarded operation with its operands in the plan format. | bareDup covers unguarded dup via nativeOperationJson. |
| nativeOperationsJson | Encode operations in plan order with the guard at each matching index. | nativeOperationsBody copies indexed guard selection. |
| nativePlanJsonChecked | Return the plan JSON only after checking constructor, state and return schemas. | nativePlanJsonCheckedText selects schema checks. |
| compileArtifacts | Reject an unsupported target before writing the selected artifacts. | compileArtifactsText selects the target check, source evaluation, resolution, first directory creation and first file write. |
| execute_next | Advance one plan operation or report a preparation error. | execute_nextText selects the index and two increments. The inactive branch return is absent. |
| finish | Reject a poisoned or incomplete cursor and return an execution only after the ledger query succeeds. | finishText selects poison, completion, query and return. Activity count, read count and sealed-state checks are absent. |
| advance | Resume pending ledger calls until the session yields a private result or an error. | advanceText selects pending, return, resume and failure cleanup. |
| verify_service_response | Return a size-bounded V4 proof only if the supplied key verifies the statement. | verify_service_responseText selects size, V4, verifier and verification call. |

Both sides import the same implementation. Body copies give the comparator no independent reference for shared helpers. The runner checks exact bytes before compilation, including the compiler import closure and three Rust files. Changing dup from 0x30 to 0x31 leaves fieldsBody true, fails the Impact source pin and breaks instructionOrder against the unchanged schedule. The checks cover neither the Rust dependency closure nor ledger behavior.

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
