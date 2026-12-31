# Add a ledger read

Start with a contract and write down the observable result. In [CounterCompare.lean](../tests/CounterCompare.lean),
`counterLessThan total against threshold as isBelow` reads the current Counter.
After an increment from 0 to 300, a limit of 301 gives true. A limit of 300 must give false.
The read leaves 300 in storage. A disabled read binds false and skips even a failing threshold expression.

Use the same two forms for a new read, first plain, then guarded under two keys.
Run `python3 -B scripts/check-unrun-lean.py tests/CounterCompare.lean` after building the compiler.
The Lean fixture checks 301, unchanged storage and two disclosure refusals. Its nested case stops at lowering.
Use the native comparison test in section 3 for equality and inactive execution.

## 1. Give the read a type and a meaning

Each row names declarations in one file. “Match” means the compiler reports an uncovered case.
“Lint” means the silent-default rule in [lean.py](../scripts/code_rules/lean.py) also bans a catch-all.
A fixture exercises a path.

| File | Declarations | Decision and check |
| --- | --- | --- |
| [Effect.lean](../Noctium/IR/Effect.lean) | `Effect`, `Effect.writeTarget` | Store state, destination, keys and a UInt 64 expression. Report no write target. Match and lint. |
| [EffectValidation.lean](../Noctium/IR/EffectValidation.lean) | `Entrypoint.validateEffectBindings` | Require map support, check keys, Counter and threshold, then expose a Boolean. Match. |
| [EntrypointValidation.lean](../Noctium/IR/EntrypointValidation.lean) | `Entrypoint.validateEffectGuard` | Admit a Boolean guard. The nested fixture catches refusal. |
| [Storage.lean](../Noctium/Semantics/Storage.lean) | `counterLessThanValue` | Compare against a canonical limit in the latest state. The Lean fixture checks the active result. |
| [EffectStep.lean](../Noctium/Semantics/EffectStep.lean) | `runEffectWithEnv`, `runGuardedEffectStep` | Run the comparison and bind its result. Bind false on skip. Match on active reads. |
| [Disclosure.lean](../Noctium/Disclosure.lean) | `describeEffect` | Mark activity, path and threshold public. CounterCompare rejects a hidden key and a hidden limit separately. |
| [Operations.lean](../Noctium/Frontend/Core/Operations.lean) | `elaborateCounterLessThan` | Check the path and limit, then bind a fresh Boolean name. CounterCompare parses both spellings. |
| [Effects.lean](../Noctium/Frontend/Core/Effects.lean) | `elaborateEffect` | Declare both syntax forms in the grammar file beside it, then send them to one function. |
| [PublicView.lean](../Noctium/PublicView.lean) | `readTarget`, `readDescription` | Name the state and the meaning of the public read in the report. Both have a default, so the compiler reports no gap. |

List both parser kinds in [SyntaxFormCoverage.lean](../tests/SyntaxFormCoverage.lean).
Exercise the guarded spelling in [SourceFormCoverage.lean](../tests/SourceFormCoverage.lean).
Map the syntax to the effect for the language reference in [language_coverage.py](../scripts/language_coverage.py).
[NumberedMembers.lean](../tests/NumberedMembers.lean) also uses a numbered set as the Counter.

## 2. Lower the read and print the plan

| File | Declarations | Decision and check |
| --- | --- | --- |
| [Impact.lean](../Noctium/Backend/Impact.lean) | `sourceNames` | Reserve the destination before generating names. Match and lint. |
| [Operations.lean](../Noctium/Backend/Operations.lean) | `Op` | Replace the state name with a slot and align keys. The next row constructs this variant. |
| [AppendEffect.lean](../Noctium/Backend/Impact/AppendEffect.lean) | `counterLessThanOp`, `appendEffect` | Append one operation and one Boolean read in the same order. CounterCompare lowers both paths. |
| [GuardedEffects.lean](../Noctium/Backend/Impact/GuardedEffects.lean) | `appendEffectWithActivity` | Protect keys and threshold, then attach activity to both read and operation. The native missing-path test catches a lost guard. |
| [RootNesting.lean](../Noctium/Backend/Impact/RootNesting.lean) | `Op.nestRoot` | Remap slot and path together under a nested root. Match. |
| [FieldGroups.lean](../Noctium/Backend/Impact/FieldGroups.lean) | `counterLessThanFieldGroups`, `Op.fieldGroups` | Duplicate, index, push limit, compare, bind result. Circuit replay checks the five groups. |
| [ImpactOpcodeSchedule.lean](../Noctium/Verification/ImpactOpcodeSchedule.lean) | `instructionOpcodes` | Keep an independent opcode sequence with path length in the index. Match. |
| [StoredSizes.lean](../Noctium/Backend/Impact/StoredSizes.lean) | `Op.cells`, `Op.records` | List the keys whose size the ledger limits. A comparison stores no record. Match. |
| [LedgerInstructionPlacement.lean](../Noctium/Verification/LedgerInstructionPlacement.lean) | `slots`, `heights` | Name the slot to bound. A Counter has no tree height. Match. |
| [LedgerInstructionMeaning.lean](../Noctium/Verification/LedgerInstructionMeaning.lean) | `meaning` | State the ledger instructions apart from the encoder: duplicate, look up, push, compare, bind. The next two rows need it. |
| [LedgerInstructionOperations.lean](../Noctium/Verification/LedgerInstructionOperations.lean) | `Placed`, `counters_decode`, `operation_decodes` | Require a small slot and fitting keys. Prove that each field group is one ledger instruction. |
| [LedgerInstructionMatches.lean](../Noctium/Verification/LedgerInstructionMatches.lean) | `operation_matches` | Prove that these are the instructions of the stated meaning. |
| [LedgerInstructionEffects.lean](../Noctium/Verification/LedgerInstructionEffects.lean) | `family` | Sort the source effect with the other cell operations. Match. |
| [OperationJson.lean](../Noctium/Backend/OperationJson.lean) | `operationJsonBare`, `effectJson` | Print slot in the plan and state name in metadata. Plan replay checks the former. Metadata content has no focused check. |
| [EvaluatedJson.lean](../Noctium/Backend/Impact/EvaluatedJson.lean) | `Op.toJson` | Refuse this operation on the generic evaluated route. Match. |
| [StateJson.lean](../Noctium/Backend/StateJson.lean) | `constructorStepJson` | Emit null for this unsupported constructor step. Match and lint. |

## 3. Read the same plan in Rust

| File | Declarations | Decision and check |
| --- | --- | --- |
| [plan.rs](../runtime/src/plan.rs) | `Instruction` | Decode the same tag, slot, keys, threshold and destination. Cursor records deserialize a direct plan. |
| [impact_widths.rs](../runtime/src/impact_widths.rs) | `impact_field_counts`, `impact_field_count` | Count groups as 1, path width, 5, 1, 4. Sum for the flat count. Match on the flat count, no dedicated group check. |
| [probe.rs](../runtime/src/preparation/probe.rs) | `probe_instruction`, `validate_guarded_shape` | Request keys before the limit. Admit guarded form. Match for probing, cursor records for guards. |
| [advance.rs](../runtime/src/preparation/cursor/advance.rs) | `dispatch` | Route the instruction to the Counter handler. Match. |
| [counters.rs](../runtime/src/preparation/cursor/counters.rs) | `counter_less_than` | Require UInt 64, compare strictly, bind the result and advance one read. Direct and active records. |
| [inactive.rs](../runtime/src/preparation/cursor/inactive.rs) | `skip` | Bind false without reading the Counter. Skip record and native missing-path test. |
| [records.rs](../runtime/src/preparation/cursor/records.rs) | `operations`, `reads`, `probe_order_and_impact_widths`, `generated_preparation_records` | Add a plan and its read binding. Compare direct, active, skipped, invalid and bad-guard traces with [records.txt](../runtime/src/preparation/cursor/records.txt). |
| [noctium-replay.rs](../runtime/src/bin/noctium-replay.rs) | `replay_limits`, `rows`, `operation_name` | List the operation as one that the offline replay runs. Otherwise the report names it as a limit. Give it the name that a failed replay prints. |
| [counter_compare.rs](../runtime/tests/counter_compare.rs) | `counter_comparison_checks_bounds_nested_guards_and_read_after_write` | With a missing nested path and limit 301, a disabled read returns false. An active read must fail. A stored 300 compared with 300 gives false. |

Cargo ignores this test by default. Point NOCTIUM_COUNTER_COMPARE_DIR at a directory with fresh
CounterCompare plans and circuits. Save the output of [counter-compare.mjs](../tests/compact/counter-compare.mjs)
as compact.json in the same directory. Run the counter_compare integration test with the ignored tests enabled.

## 4. Extend the independent whole-call check

Use [EffectCallLedger.lean](../contracts/EffectCallLedger.lean) as the replay case. Its spending entry
checks the comparison before changing the Counter. Keep the checker independent of the emitter.

| File | Declarations | Decision and check |
| --- | --- | --- |
| [EffectCallSource.lean](../proofs/EffectCallSource.lean) | `act_counterLessThan`, `pathOf`, `ran_counterLessThan` | Unfold the comparison in the local refusal tactic. Establish the source result, path and successful limit evaluation. The agreement proof uses these facts. |
| [EffectCallGate.lean](../proofs/EffectCallGate.lean) | `gateAll`, `gateAll_act`, `readType`, `operands` | Gate keys and limit, prove active behavior, list result and operands. Guard proof and typed walk. |
| [EffectCallCompile.lean](../proofs/EffectCallCompile.lean) | `loadLess`, `compileEffect` | Locate operands and require the expected comparison rows. Circuit replay rejects an unsupported effect. |
| [EffectCallEffects.lean](../proofs/EffectCallEffects.lean) | `less_run`, `loadLess_agrees` | Prove the comparison and Boolean binding. The next proof requires agreement. |
| [EffectCallAgree.lean](../proofs/EffectCallAgree.lean) | `counterLessThan_agrees`, `effect_agrees` | Connect source evaluation to the compiled piece. Lean checks the case split. |
| [EffectCallWalk.lean](../proofs/EffectCallWalk.lean) | `supported`, `compiled_supported`, `compiled_read`, `act_typed` | Account for support, read binding and result type. Lean checks the proofs. |
| [EffectCallWords.lean](../proofs/EffectCallWords.lean) | `statement` | Return the statement as a contract writes it. Lean checks the case split. |
| [EffectCallReason.lean](../proofs/EffectCallReason.lean) | `refusedEffect` | List it as known, or say what is missing. An unlisted effect gets the general reason. |
| [EffectCallPlanRead.lean](../proofs/EffectCallPlanRead.lean) | `readBare` | Decode the printed plan independently. Plan replay rejects an unknown tag. |

Run [replay-effect-calls.sh](../scripts/proofs/replay-effect-calls.sh) with Bash for circuit and plan replay.
Run `python3 -B tests/test_add_operation.py` to check this index. Neither check establishes ledger acceptance.
For independent checks at the host boundary, see [registration-boundaries.md](review/registration-boundaries.md).
