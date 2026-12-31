# Ledger reads and writes

[Language reference and check labels](../language.md#whole-call-check)

Use member before reading a key which might be absent. A read binds a name for later statements. A record read introduces a name for each field, such as memo_amount. A map write replaces the old value. Sealed slots reject entry writes.

## Reads and tests

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`read total as count`](../../tests/LanguageExamples.lean#L69) | Read a cell, counter or path. Absent map entries fail. | Rule | <!-- nleffect nleffectRead_As_ -->
| [`readSelf as me`](../../tests/AddressTypeForms.lean#L20) | Bind the current contract address. The name must be fresh. | Context | <!-- nleffect nleffectReadSelfAs_ -->
| [`member members[x] as after`](../../tests/NumberedMembers.lean#L35) | Test membership. A stored zero counts. Key types must match. | Rule | <!-- nleffect nleffectMember_As_ -->
| [`member members[fields(amount)] as present`](../../tests/modules/ImportedModuleTypes.lean#L302) | Test a record key or set member. Its fields must match. | Rule | <!-- nleffect nleffectMember_[_]As_ -->
| [`member prices[owner][fields(active, amount)] as known`](../../contracts/EffectCallRecords.lean#L66) | Test a nested record key. Both path components must fit. | Rule | <!-- nleffect nleffectMember_[_][_]As_ -->
| [`read pairs[fields(true, disclose(a))] as found`](../../tests/AggregateState.lean#L38) | Read by record key. Missing entries fail. | Rule | <!-- nleffect nleffectRead_[_]As_ -->
| [`read prices[owner][fields(active, amount)] as before`](../../contracts/EffectCallRecords.lean#L68) | Read by outer and record keys. Missing entries fail. | Rule | <!-- nleffect nleffectRead_[_][_]As_ -->
| [`headOrDefault items as (headPresent, headValue)`](../../tests/GuardedConstructorListCounter.lean#L24) | Bind presence and head or default. Requires a list. | After | <!-- nleffect nleffectHeadOrDefault_As(_,_) -->
| [`when enabled headOrDefault queue as (present, value)`](../../tests/SourceFormCoverage.lean#L134) | If enabled, bind presence and head or default. Requires a list. | After | <!-- nleffect nleffectWhen_HeadOrDefault_As(_,_) -->
| [`size slots as n`](../../tests/ConstructorLoops.lean#L49) | Read size, isEmpty, length or head. The operation must fit the container. | Rule | <!-- nleffect nleffect__As_ -->
| [`isFull ordinary as first`](../../tests/ConstructorMerkle.lean#L23) | Test whether a Merkle tree is full. Other containers fail. The tree excludes the call, even under a guard. | No | <!-- nleffect nleffect__As_@isFull -->
| [`readCaller as (present, isContract, caller, user)`](../../tests/ContractRefAddress.lean#L106) | Read caller presence, kind, contract and user. Use distinct destinations. | No | <!-- nleffect nleffectReadCallerAs(_,_,_,_) -->
| [`when enabled readCaller as (present, fromContract, contractId, userId)`](../../tests/SourceFormCoverage.lean#L101) | If enabled, read caller presence, kind, contract and user. Use distinct destinations. | No | <!-- nleffect nleffectWhen_ReadCallerAs(_,_,_,_) -->
| [`assert known, "known must hold"`](../../contracts/EffectCallCases.lean#L48) | Require a Boolean. False stops the call. | Rule | <!-- nleffect nleffectAssert_,_ -->
| [`assert missing(votes[active]), "votes already contains this key"`](../../contracts/EffectCallLedger.lean#L49) | Require an absent key of a map. For a set, use `member` and `boolNot`. A stored zero counts as present. Test the refusal with `refuse s "duplicate" action` when the assertion says `"duplicate"`. | Rule | <!-- nleffect nleffectAssertMissing(_[_]),_ -->
| [`counterLessThan total against limit as isBelow`](../../contracts/EffectCallLedger.lean#L29) | Compare a counter with an exclusive limit. Requires a counter path. | Rule | <!-- nleffect nleffectCounterLessThan_Against_As_ -->

## Counters and defaults

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`increment total by 2`](../../tests/LanguageExamples.lean#L66) | Add to a counter. The adjustment must fit. | Rule | <!-- nleffect nleffectIncrement_By_ -->
| [`decrement total by 2`](../../tests/NativeCounter.lean#L41) | Subtract from a counter. Underflow fails. | Rule | <!-- nleffect nleffectDecrement_By_ -->
| [`raise total to limit`](../../tests/CounterRaise.lean#L13) | Use raise for a lower bound or lower for an upper bound. Requires a counter. | Rule | <!-- nleffect nleffect__To_ -->
| [`reset pot`](../../tests/CoinClaims.lean#L410) | Restore a default value or clear a collection. Sealed paths reject changes. | Rule | <!-- nleffect nleffectReset_ -->
| [`insertDefault groupKeys[owner]`](../../tests/SourceFormCoverage.lean#L271) | Insert the default map value. Requires an entry path. | After | <!-- nleffect nleffectInsertDefault_ -->
| [`insertDefault memos[fields(disclose(active), disclose(nonce))]`](../../tests/RecordMapDefaults.lean#L48) | Insert a default by record key. Its fields must match. | After | <!-- nleffect nleffectInsertDefault_[_] -->
| [`insertDefault memos[owner][fields(disclose(active), disclose(amount))]`](../../tests/NestedRecordMapDefaults.lean#L61) | Insert a nested default. The record key must match. | After | <!-- nleffect nleffectInsertDefault_[_][_] -->

## Writes and removals

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`write marker := 0`](../../tests/ContractCaller.lean#L49) | Replace a cell. The declared type must fit. | Rule | <!-- nleffect nleffectWrite_:=_ -->
| [`write route := fields(nextRoute, true)`](../../tests/TypedContractReference.lean#L434) | Replace a record cell. All fields must match. | Rule | <!-- nleffect nleffectWrite_:=__1 -->
| [`insert scores[owner] := item`](../../tests/SourceFormCoverage.lean#L266) | Set a map entry. The key and value must fit. | Rule | <!-- nleffect nleffectInsert_[_]:=_ -->
| [`insert groupScores[owner][fields(owner == owner, 1)] := item`](../../tests/SourceFormCoverage.lean#L275) | Write a scalar below a record key. Both keys must fit. | Rule | <!-- nleffect nleffectInsert_[_][_]:=_ -->
| [`insert profiles[owner][fields(tag, id)] := fields(label, digest)`](../../tests/NestedRecordKeyByteValues.lean#L33) | Write a record below a record key. Both records must match. | Rule | <!-- nleffect nleffectInsert_[_][_]:=__1 -->
| [`insert rootScores[fields(owner == owner, 1)] := item`](../../tests/SourceFormCoverage.lean#L273) | Write a scalar by record key. Key fields must match. | Rule | <!-- nleffect nleffectInsert_[_]:=__1 -->
| [`insert pairs[fields(true, disclose(a))] := fields(true, disclose(b))`](../../tests/AggregateState.lean#L30) | Write a record by record key. Both records must match. | Rule | <!-- nleffect nleffectInsert_[_]:=__2 -->
| [`when enabled insert rootNotes[fields(flag, amount)] := fields(flag, amount)`](../../tests/SourceFormCoverage.lean#L164) | If enabled, write a record by record key. Both records must match. | Rule | <!-- nleffect nleffectWhen_Insert_[_]:=_ -->
| [`insert memos[owner] := emptyMap`](../../tests/NestedRecordMapDefaults.lean#L40) | Create an empty inner map. Scalar destinations fail. | Rule | <!-- nleffect nleffectInsert_[_]:=EmptyMap -->
| [`insert nested[owner][owner] := count`](../../tests/StateLayoutCollections.lean#L82) | Insert a nested value. Both keys must fit. | Rule | <!-- nleffect nleffectInsert_[_][_]:=__2 -->
| [`write epochs[disclose(owner)][disclose(spender)] := cast(UInt 64, add(current, uint(1)))`](../../tests/Issue69NestedCounter.lean#L27) | Write a nested value. Both keys must fit. | Rule | <!-- nleffect nleffectWrite_[_][_]:=_ -->
| [`insert three[disclose(owner)][disclose(owner)][disclose(owner)] := coin`](../../tests/Coins.lean#L403) | Insert at three keys. Scalar storage requires an OpaqueString value. | No | <!-- nleffect nleffectInsert_[_][_][_]:=_ -->
| [`insert receipts[owner] := fields(found_owner, found_kept)`](../../contracts/EffectCallReads.lean#L68) | Insert a record at the selected path. Missing fields fail. | Rule | <!-- nleffect nleffectInsert_[_]:=__3 -->
| [`write pending[disclose(accountId)] := fields(0, 1, 0, 1)`](../../examples/openzeppelin/ConfidentialToken.lean#L633) | Write a record at the selected path. Missing fields fail. | Rule | <!-- nleffect nleffectWrite_[_]:=_ -->
| [`insert archive[owner][7] := fields(owner, active)`](../../contracts/EffectCallRecords.lean#L79) | Insert a record at the selected path. Missing fields fail. | Rule | <!-- nleffect nleffectInsert_[_][_]:=__3 -->
| [`write deepPositions[disclose(owner)][disclose(owner)] := fields(disclose(cast(Amount, raw)), disclose(count), true)`](../../tests/NominalUInt.lean#L359) | Write a record at the selected path. Missing fields fail. | Rule | <!-- nleffect nleffectWrite_[_][_]:=__1 -->
| [`pushFront queue := item`](../../tests/SourceFormCoverage.lean#L269) | Prepend one item. The list length must stay below 2^64. | Rule | <!-- nleffect nleffectPushFront_:=_ -->
| [`popFront queue`](../../tests/CoinClaims.lean#L385) | Drop the head if present. Requires a list. | Rule | <!-- nleffect nleffectPopFront_ -->
| [`remove bag[next]`](../../tests/CoinClaims.lean#L391) | Delete a key or member. A bare cell fails. | Rule | <!-- nleffect nleffectRemove_ -->
| [`remove receipts[fields(disclose(first), disclose(second))]`](../../tests/VectorMapRecordValues.lean#L50) | Remove a record key or member. Its fields must match. | Rule | <!-- nleffect nleffectRemove_[_] -->
| [`remove prices[owner][fields(active, disclose(amount))]`](../../contracts/EffectCallRecords.lean#L74) | Remove a nested record key or member. Both keys must fit. | Rule | <!-- nleffect nleffectRemove_[_][_] -->
| [`when enabled remove rootKeys[fields(owner == owner, 1)]`](../../tests/SourceFormCoverage.lean#L206) | If enabled, remove a record key or member. Its fields must match. | Rule | <!-- nleffect nleffectWhen_Remove_[_] -->
| [`when enabled remove groupKeys[owner][fields(owner == owner, 1)]`](../../tests/SourceFormCoverage.lean#L209) | If enabled, remove a nested record key or member. Both keys must fit. | Rule | <!-- nleffect nleffectWhen_Remove_[_][_] -->
| [`insert members[8] keepingNumber`](../../tests/NumberedMembers.lean#L17) | Assign the current number without advancing the counter. Fresh keys share this number. Duplicates keep their first assignment. Requires a numbered set. | No | <!-- nleffect nleffectInsert_KeepingNumber -->
| [`when enabled insert rounds[item] keepingNumber`](../../tests/SourceFormCoverage.lean#L179) | If enabled, assign the current number without advancing the counter. Fresh keys share this number. Duplicates keep their first assignment. Requires a numbered set. | No | <!-- nleffect nleffectWhen_Insert_KeepingNumber -->
| [`insert tags[owner]`](../../tests/SourceFormCoverage.lean#L267) | Add a set member. Its type must match. | Rule | <!-- nleffect nleffectInsert_ -->
| [`insert rootKeys[fields(owner == owner, 1)]`](../../tests/SourceFormCoverage.lean#L270) | Add a record member. The field order must match. | Rule | <!-- nleffect nleffectInsert_[_] -->
| [`insert groupKeys[owner][fields(owner == owner, 1)]`](../../tests/SourceFormCoverage.lean#L272) | Add a nested record member. The outer key must fit. | Rule | <!-- nleffect nleffectInsert_[_][_] -->
| [`insert four[disclose(owner)][disclose(owner)][disclose(owner)][disclose(owner)] := coin`](../../tests/Coins.lean#L408) | Insert a ledger value at a path. The final slot must fit. | After | <!-- nleffect nleffectInsert_:=__2 -->

## Deep record keys

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`read profiles[owner][group][fields(tag, id)] as profile`](../../tests/NestedTwoParentRecordKeyValues.lean#L41) | Read by outer and record keys. Missing entries fail. | Rule | <!-- nleffect nleffectRead_As__1 -->
| [`when enabled read deepScores[owner][group][fields(owner == owner, 1)] as value`](../../tests/SourceFormCoverage.lean#L95) | If enabled, read by outer and record keys. Missing entries fail. | Rule | <!-- nleffect nleffectWhen_Read_As__1 -->
| [`member memos[owner][group][fields(disclose(active), disclose(amount))] as after`](../../tests/TwoParentRecordMap.lean#L54) | Test a nested record key. Both path components must fit. | Rule | <!-- nleffect nleffectMember_As__1 -->
| [`when enabled member deepScores[owner][group][fields(owner == owner, 1)] as value`](../../tests/SourceFormCoverage.lean#L113) | If enabled, test a nested record key. Both path components must fit. | Rule | <!-- nleffect nleffectWhen_Member_As__1 -->
| [`insert deepScores[owner][group][fields(owner == owner, 1)] := item`](../../tests/SourceFormCoverage.lean#L279) | Write a scalar below a record key. Both keys must fit. | Rule | <!-- nleffect nleffectInsert_:=_ -->
| [`when enabled insert deepScores[owner][group][fields(flag, amount)] := item`](../../tests/SourceFormCoverage.lean#L173) | If enabled, write a scalar below a record key. Both keys must fit. | Rule | <!-- nleffect nleffectWhen_Insert_:=_ -->
| [`insert profiles[owner][group][fields(tag, id)] := fields(label, digest)`](../../tests/NestedTwoParentRecordKeyValues.lean#L37) | Write a record below a record key. Both records must match. | Rule | <!-- nleffect nleffectInsert_:=__1 -->
| [`when enabled insert deepNotes[owner][group][fields(flag, amount)] := fields(flag, amount)`](../../tests/SourceFormCoverage.lean#L176) | If enabled, write a record below a record key. Both records must match. | Rule | <!-- nleffect nleffectWhen_Insert_:=__1 -->
| [`remove profiles[owner][group][fields(tag, id)]`](../../tests/NestedTwoParentRecordKeyValues.lean#L47) | Remove a nested record key or member. Both keys must fit. | Rule | <!-- nleffect nleffectRemove__1 -->
| [`when enabled remove deepScores[owner][group][fields(owner == owner, 1)]`](../../tests/SourceFormCoverage.lean#L212) | If enabled, remove a nested record key or member. Both keys must fit. | Rule | <!-- nleffect nleffectWhen_Remove__1 -->
| [`insertDefault values[owner][group][item][fields(active, 1)]`](../../tests/LanguageExamples.lean#L58) | Insert a nested default. The record key must match. | After | <!-- nleffect nleffectInsertDefault__1 -->
| [`when enabled insertDefault deepScores[owner][group][fields(flag, amount)]`](../../tests/SourceFormCoverage.lean#L200) | If enabled, insert a nested default. The record key must match. | After | <!-- nleffect nleffectWhen_InsertDefault__1 -->

## Time

Time counts whole seconds since 1970. See [Test a deadline](../guide/testing.md#test-a-deadline) for equality and the test clock.

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`blockTimeBefore(cutoff) as beforeDeadline`](../../tests/NativeCheckpointPartial.lean#L15) | Test block time before the deadline. The deadline must fit. | Context | <!-- nleffect nleffectBlockTimeBefore(_)As_ -->
| [`blockTimeAfter(cutoff) as late`](../../tests/LanguageExamples.lean#L28) | Test block time after the deadline. The deadline must fit. | Context | <!-- nleffect nleffectBlockTimeAfter(_)As_ -->
| [`blockTimeAtOrAfter(cutoff) as reached`](../../tests/LanguageExamples.lean#L29) | Test block time at or after the deadline. The deadline must fit. | Context | <!-- nleffect nleffectBlockTimeAtOrAfter(_)As_ -->
| [`blockTimeAtOrBefore(cutoff) as timely`](../../tests/LanguageExamples.lean#L30) | Test block time at or before the deadline. The deadline must fit. | Context | <!-- nleffect nleffectBlockTimeAtOrBefore(_)As_ -->
| [`when enabled blockTimeBefore(later) as value`](../../tests/SourceFormCoverage.lean#L137) | If enabled, test block time before the deadline. The deadline must fit. | Context | <!-- nleffect nleffectWhen_BlockTimeBefore(_)As_ -->
| [`when enabled blockTimeAfter(past) as value`](../../tests/SourceFormCoverage.lean#L140) | If enabled, test block time after the deadline. The deadline must fit. | Context | <!-- nleffect nleffectWhen_BlockTimeAfter(_)As_ -->
| [`when enabled blockTimeAtOrAfter(later) as value`](../../tests/SourceFormCoverage.lean#L143) | If enabled, test block time at or after the deadline. The deadline must fit. | Context | <!-- nleffect nleffectWhen_BlockTimeAtOrAfter(_)As_ -->
| [`when enabled blockTimeAtOrBefore(past) as value`](../../tests/SourceFormCoverage.lean#L147) | If enabled, test block time at or before the deadline. The deadline must fit. | Context | <!-- nleffect nleffectWhen_BlockTimeAtOrBefore(_)As_ -->

## Merkle updates

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`checkRoot archives[disclose(owner)] against disclose(digest) as known`](../../tests/HistoricIndexedReset.lean#L60) | Test a Merkle root. Requires a tree path and root digest. | No | <!-- nleffect nleffectCheckRoot_Against_As_ -->
| [`when enabled checkRoot pastHashes against 0 as value`](../../tests/SourceFormCoverage.lean#L116) | If enabled, test a Merkle root. Requires a tree path and root digest. | No | <!-- nleffect nleffectWhen_CheckRoot_Against_As_ -->
| [`resetHistory archives[disclose(owner)][disclose(bucket)]`](../../tests/NestedMerkle.lean#L89) | Clear historical roots. Requires a historic tree. | No | <!-- nleffect nleffectResetHistory_ -->
| [`insertHash archives[owner] := key`](../../tests/StateLayoutCollections.lean#L74) | Append a precomputed leaf hash. Requires Bytes32. | No | <!-- nleffect nleffectInsertHash_:=_ -->
| [`insertField hashes := item`](../../tests/SourceFormCoverage.lean#L282) | Append a field leaf. Requires Native. | No | <!-- nleffect nleffectInsertField_:=_ -->
| [`when enabled resetHistory pastHashes`](../../tests/SourceFormCoverage.lean#L230) | If enabled, clear historical roots. Requires a historic tree. | No | <!-- nleffect nleffectWhen_ResetHistory_ -->
| [`when enabled insertHash hashes := account`](../../tests/SourceFormCoverage.lean#L233) | If enabled, append a precomputed leaf hash. Requires Bytes32. | No | <!-- nleffect nleffectWhen_InsertHash_:=_ -->
| [`when enabled insertField hashes := item`](../../tests/SourceFormCoverage.lean#L236) | If enabled, append a field leaf. Requires Native. | No | <!-- nleffect nleffectWhen_InsertField_:=_ -->
| [`insertHashIndex archives[disclose(owner)] at disclose(position) := disclose(leafHash)`](../../tests/HistoricIndexedReset.lean#L44) | Write a hash at a UInt 64 index. Requires Bytes32. | No | <!-- nleffect nleffectInsertHashIndex_At_:=_ -->
| [`insertFieldIndex ordinary[disclose(owner)] at disclose(position) := disclose(leaf)`](../../tests/OrdinaryIndexedReset.lean#L53) | Write a field at a UInt 64 index. Requires Native. | No | <!-- nleffect nleffectInsertFieldIndex_At_:=_ -->
| [`when enabled insertHashIndex hashes at position := account`](../../tests/SourceFormCoverage.lean#L239) | If enabled, write a hash at a UInt 64 index. Requires Bytes32. | No | <!-- nleffect nleffectWhen_InsertHashIndex_At_:=_ -->
| [`when enabled insertFieldIndex hashes at position := item`](../../tests/SourceFormCoverage.lean#L242) | If enabled, write a field at a UInt 64 index. Requires Native. | No | <!-- nleffect nleffectWhen_InsertFieldIndex_At_:=_ -->
| [`insertLeaf archives[disclose(owner)] := true`](../../tests/HistoricIndexedReset.lean#L40) | Append a typed leaf. Its layout must match the tree. | No | <!-- nleffect nleffectInsertLeaf_:=_ -->
| [`when enabled insertLeaf hashes := item`](../../tests/SourceFormCoverage.lean#L245) | If enabled, append a typed leaf. Its layout must match the tree. | No | <!-- nleffect nleffectWhen_InsertLeaf_:=_ -->
| [`insertLeafIndex archives[disclose(owner)] at disclose(position) := disclose(leaf)`](../../tests/HistoricIndexedReset.lean#L48) | Write a typed leaf at an index. Its layout must match the tree. | No | <!-- nleffect nleffectInsertLeafIndex_At_:=_ -->
| [`when enabled insertLeafIndex hashes at position := item`](../../tests/SourceFormCoverage.lean#L248) | If enabled, write a typed leaf at an index. Its layout must match the tree. | No | <!-- nleffect nleffectWhen_InsertLeafIndex_At_:=_ -->
| [`insertLeafDefault archives[disclose(owner)] at disclose(position)`](../../tests/HistoricIndexedReset.lean#L52) | Write the default leaf at an index. Requires a typed tree. | No | <!-- nleffect nleffectInsertLeafDefault_At_ -->
| [`when enabled insertLeafDefault hashes at position`](../../tests/SourceFormCoverage.lean#L251) | If enabled, write the default leaf at an index. Requires a typed tree. | No | <!-- nleffect nleffectWhen_InsertLeafDefault_At_ -->
