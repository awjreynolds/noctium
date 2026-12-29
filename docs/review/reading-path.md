# Follow one balance write

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Read the named branches first. The estimates count selected passages, including context. They overlap. This is a source trace for the ordinary Ledger 10.1.0.0-rc.2 and ZKIR 4.0.0-rc.2 path. No run or receipt accompanies this trace.

## 1. Write down the intended change, about 75 lines

Open examples/openzeppelin/ConfidentialToken.lean at 13–34 and 518–577. A new account must derive its public identifier and nonidentity public key from two private wallet values. Registration checks initialization and refuses an existing encryption key. Line 574 inserts (0, 1, 0, 1) under the disclosed account identifier in balances. Those are two identity points. The adjacent writes install the key and initialize pending. The caller receives the identifier. Supply should stay fixed.

Try an existing identifier with different secrets. Then ask whether a state with a balance but no registered key belongs to the contract invariant. The explicit absence check names encryptionKeys. Inferring independent absence checks for all three maps would change the claim.

## 2. Check the meaning of the source, about 100 lines

In Noctium/Frontend/Core/ read the insert branches in Effects.lean, then elaborateCompositePathWrite in Records.lean. Follow lowerTreePath in Paths.lean and elaborateLedgerFieldValues in Entry.lean. The result must select a named record and preserve the declared leaf order. The term is Effect.writeCompositePath. Compare the four values against SpendableCiphertext at the declaration, before looking at the generated program. Swapping two Native fields survives a type check.

Read Noctium/Backend/Impact.lean at lowerWithEffectBoundaries. Entry validation and disclosure precede the public input prefix and guarded effects. Inspect Noctium/Disclosure.lean at entrypoint. Try removing the explicit disclosure on a private-derived output. A theorem about the elaborated term starts after this translation.

## 3. Reconstruct the four operations, about 115 lines

In Noctium/Backend/Impact/GuardedEffects.lean start at appendEffectWithActivity. It calls appendEffect in Impact/AppendEffect.lean. At its writeCompositePath arm follow compositeWritePathOps, stateSlot and pathWriteCompositeOps. The balance map is declaration 1 counting from zero. One key leaves no parent keys. The logical plan indexes slot 1 with path retention, pushes the account key, pushes four fields for storage, then inserts at depth 2. The extra level replaces the map inside the root.

Read Plan.nestRoot in Impact/RootNesting.lean. Twelve declarations fit under the fifteen-field limit. The physical plan equals the logical plan here. Try slot 2 instead. The pending map has the same coordinate types, and both records start with equal values. Check for the presence of both keys after the operation.

## 4. Match the circuit to the plan, about 130 lines

In Noctium/Backend/Zkir.lean start at lowerPrunedEntrypoint. Keep two plans in view. The return value contains the logical plan. The circuit uses the nested one. In lowerEntrypointBody, ledger reads precede plan guards, operations and the public return row.

Read Op.fieldGroups and Op.fields in Impact/FieldGroups.lean. These four operations each take one group. Their first fields are 0x70, 0x10, 0x11 and 0x92. The last is 0x90 plus two. In Zkir.lowerLedgerOperations each group goes through bindPublicGuarded. The absent guard becomes true. lowerExpr and fieldImmediate give the last instruction exactly as JSON values, ignoring key order and whitespace.

    {"op":"impact","guard":"0x01","inputs":["0x92"]}

Compare operationJsonBare and nativeOperationsJson in Noctium/Backend/OperationJson.lean with nativePlanJsonChecked in Noctium/Backend/PlanJson.lean. The matching plan object is {"op":"insert","n":2}. The default range and assertion rewrites leave this impact row alone. Try dropping the storage flag or moving the insertion before the value.

## 5. Locate the independent check, about 180 lines

Read NativeExpected.lean at expectedEntrypoint and NativeProducer.lean at validate. Both producer paths use Impact lowering. Agreement alone leaves a common slot error open.

Next read proofs/ConfidentialTokenRegisterNative.lean, then ConfidentialTokenNativeExact.lean at hidden, agrees, publishes, check, Accepted and Called. Follow compileEntry in ConfidentialTokenNativeCheck.lean. The executable check decodes both files, compares plan items and reads, and ties impact rows to the published wires. Demand a true result for these exact bytes. Read native_to_source first to cover arbitrary accepted witnesses. The reverse direction also needs the field modulus and coordinate law. Inspect the hash interpretation and state encoding. The kernel checks the implication even when nobody supplied passing bytes.

## 6. Check the runtime and the observer, about 300 lines

Under runtime/src read witness_execution.rs at advance and prepare_proof. Trace the wallet replies through control/session/exchange.rs. Inspect execute_next in preparation/cursor/advance.rs, then index_path, push_fields and insert_value in preparation/cursor/stack.rs. The native depth is 2 + 1 − 1. Op::Ins uses n = 2 and cached = false. In preparation/cursor/finish.rs, context.query applies the program to the supplied ledger context. Compare the resulting balance record, pending record and untouched supply. A query result gives no finality evidence.

Read preparation.rs at check for the communication commitment and activity schedule. In proof/proving.rs follow checked_prove into verify_service_response. Swap the key or statement. Verification must fail. Separately inspect proof/service.rs at private_proof_wire_payload. Sending the preimage to a service reveals witness material even if every proof verifies. Inspect host requests, errors and logs before making any privacy claim.

For the measured boundary and the unresolved checks, read [the registration review](registration-review.md). The [backend contract](../../Noctium/Backend/README.md) gives the main entrypoints.
