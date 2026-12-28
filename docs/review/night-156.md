# What a reviewer trusts for registerWithKey at 3554298ac

The ordinary Ledger 10.1.0.0-rc.2 and ZKIR 4.0.0-rc.2 route costs 75,607 implementation lines to screen. Night 82 measured 75,192 at 555a00788. The first cut below removes 710 imported lines from this budget without changing the default lowering rule. None of those 710 was shown to execute on registration.

The 24 declarations in docs/review/core-promises.txt still total 3,288 lines across nine files. They mark where to start. They cover 4.35% of the estimate. The unchanged sum hides edits, including execute_next shrinking from 1,857 to 1,856. Keep reviewability as a compiler review and 1.0 gate. The first developer trial and guide take priority.

## What each decision depends on

1. Compare examples/openzeppelin/ConfidentialToken.lean:568 with the elaborated entry, including the account key, both secrets, disclosure and coordinate order. Frontend/Core and Authoring select types and meanings before any theorem starts. IR, Helpers, Modules, Witness and Disclosure decide validity, calls and public sinks. Semantics defines the reference result.
2. Impact selects slots, keys, activity and nesting. Zkir binds the relation. NativeExpected:285 calls lowerLedger again, so NativeProducer:1489 checks agreement with an expectation sharing the same slot choice. Compiler:1530 selects files and profile. NativeMeaning:128,190,223 substitutes compiled equality, DAG statistics and bounds checks for reference definitions. Review those substitutions separately.
3. Rust artifacts and profile select the bundle. Control, witness_execution and host turn private replies into inputs. lib:8226,10043,10084 executes operations, adjusts insert depth and finishes the transcript. proof:2456,3171,3304 binds the preimage and checks the response. Assembly and client select the transaction and state. Verification alone says nothing about secret retention, intended keys or finality.
4. For a proof claim require scripts/proofs/TokenCallNative.lean:344 on both actual files. proofs/ConfidentialTokenNativeExact.lean:78 decodes and compares them. The equivalence in proofs/ConfidentialTokenRegisterNative.lean:33 also assumes field modulus, coordinates, hash and encoded state. No emitter discount here. Kernel checking leaves the meaning of Accepted, Called and the model’s correspondence to Midnight for humans.
5. Outside the count, trust the source and build pins, Lean elaborator, kernel and native toolchains, dependencies, Midnight VM, parameters, key origin, verifier, wallet, private storage and selected node. For SDK calls add the chosen bridge and sdk/typescript/src (physical lines, binding 342, index 238, transaction-host 384, transaction 528). Python matters for receipt claims. A local Rust call need not trust the SDK or a published receipt.

## Comparable module inventory

Run python3 -B scripts/review-surface.py --inventory with ast-grep. Sum column five by class and path. Below, paths omit Noctium/ and .lean or runtime/src/ and .rs. Parentheses give every nonzero change from Night 82. Counts include embedded blank lines.

```text
Compiler 40,579 (+303)
AddressRole 225 (+12) · ArtifactRole 29 · Authoring 4566 (-58) · Authoring/QuoteCircuit 36
Authoring/QuoteModule 58 · Backend/Impact 2488 · Backend/KeyGeneration 63 · Backend/LedgerReadBound 174
Backend/LedgerReadOptimization 136 · Backend/Migration 19 · Backend/Native 297 · Backend/NativeExpected 180
Backend/NativeMeaning 991 · Backend/NativeProducer 924 · Backend/RangeDedup 109 · Backend/Zkir 1595
CallContinuations 2 (+2) · Compiler 1714 (+23) · ComponentDisclosure 458 · Control 323
Core 58 · Crypto/Signatures 205 · Disclosure 456 · EntryPointHash 61
Evaluation 32 · ExpressionNames 65 · Field 17 · Foreign 278
Frontend/Core 9301 (+249) · GuardedExpression 179 · Helpers 3247 (+61) · Helpers/Iteration 718
Helpers/Specialization 997 · Helpers/Wire 247 (+6) · IR 2961 · Merkle 43
Midnight/ShieldedCoinInfo 27 · Midnight/ShieldedSendResult 30 · Migration 131 · Modules 1755
NativeExpression 308 (+3) · Passes 4 · PlanFields 8 · RustBinding 90
ScalarPolicy 116 · Semantics 2023 · ShieldedBurn 34 · StateLayout 3
Target 115 · TypeScriptBinding 122 · Types/Composite 530 · Types/Either 34
Types/Maybe 54 · Types/ValueExpressions 299 · Types/ValueSchema 141 · Types/ValueViews 118
Types/Values 322 · Verification/NativeRelation 97 · Verification/NativeRelationJson 303 · Wire 267 (+5)
Witness 223 · Witness/Ledger 173

Runtime 35,028 (+112)
abi_guard 26 · aggregates 2465 · artifacts 1507 · assembly 918
assembly/continuation 39 · assembly/prepared_callee 131 · browser_transport 37 · chain_parameters 8
circuit_keys 107 · client 1756 (+11) · client/composed_pair 182 · client/outcome 181
client/public_pair 128 · collection_ffi 81 · compiler_record 101 · composition_wire 90
constructor 1548 (+4) · control 7151 (+19) · control_ffi 155 · deployment_audit 57
foreign 307 · funding 360 · host 1009 · host/private_json 47
inner_proofs 197 · jubjub 69 · lib 8368 (+24) · lifecycle 391
localnet 1506 (+6) · localnet/shielded_call 8 · localnet_ffi 16 · localnet_store 362
merkle 94 · native_client 1096 · native_ffi 526 · native_ffi/typed_call 22 (+22)
profile 26 · proof 1496 (+2) · proof/composition 226 · proof/ir_maintenance 33
proof/layout_migration 481 · proof/maintenance_proposal 47 · proof/staged_calls 85 · replay 24 (+24)
root_layout 92 · scalars 352 · shielded 103 · state_layout 3
transaction_shape 35 · unshielded_caller 55 · unshielded_mint 83 · witness 405
witness_execution 436
```

Compiler imports rose from 63 to 64 including the import-only Frontend (0) and example (1,073 physical lines outside scanner roots). CallContinuations joined. Frontend/Core grew most, including nominal types and diagnostics. Rust production modules rose from 53 to 54, with 53 contributing spans and certified_pair at zero. replay is new. native_ffi/typed_call already existed and now contributes 22 lines.
Proof imports rose from 275 to 276, including all 64 compiler imports. Separately budget 10,361 replay model lines (unchanged) and 46,298 theorem, lemma and example lines (+11 CallContinuations, +14 Semantics). The scanner covers imports and Rust call names, not resolved execution. Common names pull in unrelated functions. Macros, callbacks, data layouts and syntax escape counting. Never subtract a file merely because someone moved or renamed a function.

## Where rules diverge

Impact:1367,882 and lib:10043 count logical versus physical insert levels. Rust separately computes list, map and tree depths at lib:9317,9444,9484,9564. Use distinct logical and physical depth types with one checked conversion per implementation. Keep independent boundary vectors for 15, 16 and a nested root.
Frontend/Core:3517,8840 infers sealing from the first token. Carry a sealed constructor from the parser. control:1403,1410 recognizes generated loop calls partly by site prefix before applying a depth discount. Require validated loop structure and provenance, never a caller-supplied tag alone.
Zkir:350 emits a fake instruction on refusal. Lines 18–30 now recover the message. Carry an error in the lowering result before JSON emission. This touches capacity proofs, so defer beyond the smaller cuts.
Field:7, Backend/Zkir:60, lib:50 and binding.ts:37 spell the same modulus. Rust scalars:93 and binding.ts:27 also parse decimal text. Share boundary vectors for zero, leading zeros, modulus minus one and modulus. Keep independent validation at ingress.
Target:95, profile:3, scripts/record-local-receipts.py:24 and scripts/replay-live-receipts.py:72 repeat target identity. transaction.ts:152 compares a supplied profile and index.ts:4,83 checks separate ABI and witness versions. Compare all against a pinned profile and protocol fixture. A matching name alone does not establish matching parameters.
Compiler:1530 combines selection, optional assumptions and serialization. Rust control owns parsing, native binding and execution (1608,3251,6853). Splitting files leaves those decisions intact. Keep the independent decoder and verifier.

## Five cuts ranked by review effort saved against risk

Sizes below distinguish removable declarations from affected spans. E means renew emission identities for affected imports and compare default artifact bytes. P means renew compiler proof identities and rerun dependent proofs. scripts/compiler_identity.py:129–144 hashes source inputs even when bytes agree. Renew keys and proof artifacts if circuit bytes change.

1. Remove optional ledger-read lowering from the release compiler. Compiler:4,1622–1652 and Cli:94. Removing the import edge drops LedgerReadBound 174, LedgerReadOptimization 136, NativeRelation 97 and NativeRelationJson 303 from the compiler closure, 710 total plus dispatch. Keep the research proofs separate. First pin the default rangeAndAssertions output and refuse the option at both CLI and command entry. E+P. Retire optimized read receipts from release claims. Recheck ordinary cell and record reads.
2. Delete the second active evaluator. Semantics:2139 duplicates 251 lines alongside 339 at 1553. Use runEffectWithEnv after the guard decision. First replace only the body using the all-effect singleton equality at 2393, preserving inactive and error behavior at 2404. E+P. Rerun guarded source proofs and reference traces. The theorem limits semantic risk. 34 Lean files mention the helper, so proof repair cost needs a pilot.
3. Derive flat fields from groups. Backend/Impact:529,654 contain 123 and 106 lines. Delete duplicate compound cases, roughly 100 lines, retaining singleton encodings. First move ordinary opcodes into explicit singleton groups, replacing the fallback at 759 before flattening to avoid recursion. Use Verification/ScalarLedgerPlanValidation:25 as the equality check against the old encoder. E+P. Recheck plan validation, activity positions, byte replay and transcript fixtures.
4. Share the five foreign quotation functions. Frontend/Core:1122–1179 and Authoring:3321–3378 match after renaming. Delete 58 lines from Authoring. First share curve quotation and compare elaborated terms for all three curves. E+P. Recheck foreign expression fixtures and source refusals. Keep the two distinct syntax entrypoints.
5. Build the native source input map once per path through one helper. control.rs:5961–5993 and 6216–6248 duplicate about 33 lines. First compare partial and completed maps on identical inputs and reject duplicate output names and compare leaf order against the binding. Share flattening, arity and native_leaf conversion. Preserve separate budget reservations and witness ordering checks. Neither Lean digest changes. Renew native build and guarded witness evidence.

## Delete outright after a compile check

Seven private names still have only their definitions across Lean sources, 53 lines total. In descending order, Backend/Zkir:1596 lowerComputedBytes32ByteAt 16, Compiler:198 alignedExpressionJson 13, Frontend/Core:3634 checkNominalBytes32Argument 7, :879 resolveNominalEnumType 6, :6939 readCompositeField 5, Authoring:611 expressionIdentifierName 4, Backend/NativeProducer:382 bytes32FromChunksTerm 2. Check reflective use before removal. E+P.
Drop the second modulus literal at Backend/Zkir:59 in favor of Field.modulus. Remove the optional comparison switch at Cli:90 and Compiler:1539,1843 from the release alongside cut 1. Keep default range and assertion checks. No savings credited for deleting RangeDedup. The old previousEffectStep copy is already gone. Keep paused hosts and the shared ABI.

## Limits

Static review only. I sampled the launch plan, prioritizing its final decisions, the compiler architecture report and both Compact comparisons. I did not read the experiment sources, every declaration, proof body, dependency, bridge, receipt or live refresh log. No build, byte comparison, key generation, proof, ledger or mutation run. Proposed savings are estimates except where explicitly counted.
