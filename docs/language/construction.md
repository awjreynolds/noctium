# Deployment

[Language reference and check labels](../language.md#whole-call-check)

A constructor runs once. Declare parameters in parentheses. Use initialize for a cell, insert for a map or set, and pushFront for a list. Deployment lies outside the whole-call theorem.

## Constructor and arguments

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`constructor() where end`](../../tests/LedgerLoops.lean#L12) | Define deployment actions. Only one constructor per contract. | No | <!-- nlstate nlstateConstructor(_)Where_End -->
| [`constructor() where end`](../../tests/LedgerLoops.lean#L12) | Reject `constructor() where`. The link shows the correction. | Refused | <!-- nlstate unclosedConstructor -->
| [`constructor from sharedSetup entry "setup"`](../../tests/InitializationScopes.lean#L92) | Use a helper entry for deployment. Its name must resolve. | No | <!-- nlstate nlstateConstructorFrom_Entry_ -->
| [`enabled : Bool`](../../tests/LanguageExamples.lean#L64) | Name a deployment argument. Each name must be fresh. | No | <!-- nlconstructorparam nlconstructorparam_:_ -->
| [`source : Bytes 3 as [firstByte, _, lastByte]`](../../tests/ConstructorBytePattern.lean#L12) | Unpack positions and skip underscores. Arity must match. | No | <!-- nlconstructorparam nlconstructorparam_:_As[__] -->
| [`seed : Payload seedWire as { position := {amount := seededAmount, enabled := seededEnabled, ignored := _}, extras := [seededCount, _] }`](../../tests/NamedCompositeConstructor.lean#L38) | Unpack a codec payload. Its pattern must match the schema. | No | <!-- nlconstructorparam nlconstructorparam_:Payload_As_ -->

## Initial state

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`readCaller as (present, isContract, contractId, userId)`](../../tests/ConstructorCaller.lean#L17) | Read caller presence, kind, contract and user. Use distinct destinations. | No | <!-- nlconstructorinit nlconstructorinitReadCallerAs(_,_,_,_) -->
| [`let chosen : SetupUnits := witness requiresUnits`](../../tests/InitializationScopes.lean#L182) | Bind a witness during deployment. The result type must agree. | No | <!-- nlconstructorinit nlconstructorinitLet_:_:=Witness_ -->
| [`initialize total := item`](../../tests/SourceFormCoverage.lean#L507) | Set a cell. A second initializer for the same cell fails. | No | <!-- nlconstructorinit nlconstructorinitInitialize_:=_ -->
| [`initialize version := "v1"`](../../tests/ConstructorMetadata.lean#L22) | Set opaque text metadata. Requires an OpaqueString cell. | No | <!-- nlconstructorinit nlconstructorinitInitialize_:=__1 -->
| [`initializeCounter after from total`](../../tests/OrderedConstructorCounterRead.lean#L22) | Snapshot a counter into a plain UInt 64 cell. Other widths fail. | No | <!-- nlconstructorinit nlconstructorinitInitializeCounter_From_ -->
| [`insert slots[7] := 4`](../../tests/ConstructorLoops.lean#L32) | Seed a map entry. Both key and value must fit. | No | <!-- nlconstructorinit nlconstructorinitInsert_[_]:=_ -->
| [`insert values[owner] := emptyMap`](../../tests/InitializationScopes.lean#L41) | Create an empty inner map. A scalar destination fails. | No | <!-- nlconstructorinit nlconstructorinitInsert_[_]:=EmptyMap -->
| [`insert values[owner][key] := value`](../../tests/InitializationScopes.lean#L42) | Seed a nested map. Both keys must fit. | No | <!-- nlconstructorinit nlconstructorinitInsert_[_][_]:=_ -->
| [`when enabled insert scores[item] := item`](../../tests/SourceFormCoverage.lean#L445) | Seed a map under a Boolean guard. The value must fit. | No | <!-- nlconstructorinit nlconstructorinitWhen_Insert_[_]:=_ -->
| [`when enabled insert tags[item]`](../../tests/SourceFormCoverage.lean#L446) | Seed a set under a Boolean guard. The key must fit. | No | <!-- nlconstructorinit nlconstructorinitWhen_Insert_[_] -->
| [`initializeMember present from seeded[key]`](../../tests/ConditionalConstructorActions.lean#L19) | Snapshot map membership. Requires a Bool cell. | No | <!-- nlconstructorinit nlconstructorinitInitializeMember_From_[_] -->
| [`insert members[delta]`](../../tests/ConstructorLoops.lean#L22) | Add an initial set member. The element must fit. | No | <!-- nlconstructorinit nlconstructorinitInsert_[_] -->
| [`increment total by 2`](../../tests/ConstructorLoops.lean#L17) | Increase an initial counter. The amount must fit. | No | <!-- nlconstructorinit nlconstructorinitIncrement_By_ -->
| [`when enabled increment visits by size`](../../tests/SourceFormCoverage.lean#L447) | Increase a counter under a Boolean guard. Wrong path kinds fail. | No | <!-- nlconstructorinit nlconstructorinitWhen_Increment_By_ -->
| [`pushFront routes := initial`](../../tests/TypedContractReference.lean#L417) | Prepend an initial list item. The element must fit. | No | <!-- nlconstructorinit nlconstructorinitPushFront_:=_ -->
| [`when enabled pushFront queue := item`](../../tests/SourceFormCoverage.lean#L448) | Prepend under a Boolean guard. The element must fit. | No | <!-- nlconstructorinit nlconstructorinitWhen_PushFront_:=_ -->
| [`initialize note := fields(eq(item, item), size)`](../../tests/SourceFormCoverage.lean#L508) | Set a record cell. Its fields must match. | No | <!-- nlconstructorinit nlconstructorinitInitialize_:=__2 -->
| [`insert positions[disclose(owner)] := fields(cast(RecordAmount, 0), disclose(count), false)`](../../tests/RecordConstructor.lean#L27) | Seed a record value. Its fields must match. | No | <!-- nlconstructorinit nlconstructorinitInsert_[_]:=__1 -->
| [`when enabled insert profiles[account] := fields(enabled, size)`](../../tests/SourceFormCoverage.lean#L451) | Seed a record value under a Boolean guard. Its fields must match. | No | <!-- nlconstructorinit nlconstructorinitWhen_Insert_[_]:=__1 -->
| [`insert scores[fields(true, 1)] := 2`](../../tests/LanguageExamples.lean#L53) | Seed a scalar under a record key. Key fields must match. | No | <!-- nlconstructorinit nlconstructorinitInsert_[_]:=__2 -->
| [`when enabled insert rootScores[fields(enabled, size)] := item`](../../tests/SourceFormCoverage.lean#L452) | Seed a scalar under a guarded record key. Key fields must match. | No | <!-- nlconstructorinit nlconstructorinitWhen_Insert_[_]:=__2 -->
| [`insert notes[fields(true, 1)] := fields(2)`](../../tests/LanguageExamples.lean#L54) | Seed a record under a record key. Both layouts must match. | No | <!-- nlconstructorinit nlconstructorinitInsert_[_]:=__3 -->
| [`when enabled insert rootNotes[fields(enabled, size)] := fields(enabled, size)`](../../tests/SourceFormCoverage.lean#L453) | Seed a record pair under a Boolean guard. Both layouts must match. | No | <!-- nlconstructorinit nlconstructorinitWhen_Insert_[_]:=__3 -->
| [`insert members[fields(seed)]`](../../tests/modules/ImportedModuleTypes.lean#L298) | Add an initial record member. Its fields must match. | No | <!-- nlconstructorinit nlconstructorinitInsert_[_]_1 -->
| [`when enabled insert rootKeys[fields(enabled, size)]`](../../tests/SourceFormCoverage.lean#L450) | Add a record member under a Boolean guard. Its fields must match. | No | <!-- nlconstructorinit nlconstructorinitWhen_Insert_[_]_1 -->
| [`pushFront history := fields(true, 2)`](../../tests/LanguageExamples.lean#L55) | Prepend an initial record. List fields must match. | No | <!-- nlconstructorinit nlconstructorinitPushFront_:=__1 -->
| [`when enabled pushFront notes := fields(enabled, size)`](../../tests/SourceFormCoverage.lean#L449) | Prepend a record under a Boolean guard. List fields must match. | No | <!-- nlconstructorinit nlconstructorinitWhen_PushFront_:=__1 -->

## Control and reads

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`read saved as delta`](../../tests/ConstructorLoops.lean#L16) | Read during deployment. Missing map entries fail. | No | <!-- nlconstructorinit nlconstructorinitRead_As_ -->
| [`member members[delta] as gone`](../../tests/ConstructorLoops.lean#L26) | Test membership during deployment. The key must fit. | No | <!-- nlconstructorinit nlconstructorinitMember_As_ -->
| [`assert found, "missing member"`](../../tests/ConstructorLoops.lean#L24) | Reject `assert(found, "missing member")`. The link shows the correction. | Refused | <!-- nlconstructorinit constructorCallWithMessage -->
| [`assert found, "missing member"`](../../tests/ConstructorLoops.lean#L24) | False rejects deployment. Use `refuseDeploy` in `noctium test` to check a rejected deployment. | No | <!-- nlconstructorinit nlconstructorinitAssert_,_ -->
| [`remove slots[7]`](../../tests/ConstructorLoops.lean#L35) | Remove an initial key. The key must fit. | No | <!-- nlconstructorinit nlconstructorinitRemove_ -->
| [`reset total`](../../tests/ConstructorLoops.lean#L21) | Reset a stored value during deployment. The slot must exist. | No | <!-- nlconstructorinit nlconstructorinitReset_ -->
| [`decrement total by 1`](../../tests/ConstructorLoops.lean#L18) | Subtract from a deployment counter. Underflow fails. | No | <!-- nlconstructorinit nlconstructorinitDecrement_By_ -->
| [`for i in 1 ..< 4 do let squared := mul(i, i) insert slots[i] := squared if enabled then { bump(delta) } else { increment total by 1 } end`](../../tests/ConstructorLoops.lean#L36) | Repeat deployment actions over a half-open range. Expansion is bounded. | No | <!-- nlconstructorinit nlconstructorinitFor_In_..<_Do_End -->
| [`let step := uint(1)`](../../tests/LanguageExamples.lean#L65) | Name a deployment value. Partial expressions fail. | No | <!-- nlconstructorinit nlconstructorinitLet_:=_ -->
| [`bump(delta)`](../../tests/ConstructorLoops.lean#L41) | Run a ledger function during deployment. Its signature must match. | No | <!-- nlconstructorinit nlconstructorinit_(_) -->
| [`if enabled then { increment total by step } else { increment total by 2 }`](../../tests/LanguageExamples.lean#L66) | Choose deployment actions. The guard must be Boolean. | No | <!-- nlconstructorinit nlconstructorinitIf_Then{_}Else{_} -->

## Merkle leaves

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`insertHash ordinary := bytes(32, "")`](../../tests/ConstructorMerkle.lean#L15) | Append a precomputed leaf hash. Requires Bytes32. | No | <!-- nlconstructorinit nlconstructorinitInsertHash_:=_ -->
| [`insertHashIndex history at 3 := bytes(32, "")`](../../tests/ConstructorMerkle.lean#L19) | Write a hash at a UInt 64 index. Requires Bytes32. | No | <!-- nlconstructorinit nlconstructorinitInsertHashIndex_At_:=_ -->
| [`insertField ordinary := 7`](../../tests/ConstructorMerkle.lean#L13) | Append a field leaf. Requires Native. | No | <!-- nlconstructorinit nlconstructorinitInsertField_:=_ -->
| [`insertFieldIndex ordinary at position := 19`](../../tests/ConstructorMerkle.lean#L14) | Write a field at a UInt 64 index. Requires Native. | No | <!-- nlconstructorinit nlconstructorinitInsertFieldIndex_At_:=_ -->
| [`insertLeaf history := 7`](../../tests/ConstructorMerkle.lean#L16) | Append a typed leaf. Its layout must match the tree. | No | <!-- nlconstructorinit nlconstructorinitInsertLeaf_:=_ -->
| [`insertLeafIndex history at position := 19`](../../tests/ConstructorMerkle.lean#L17) | Write a typed leaf at an index. Its layout must match the tree. | No | <!-- nlconstructorinit nlconstructorinitInsertLeafIndex_At_:=_ -->
| [`insertLeafDefault history at 1`](../../tests/ConstructorMerkle.lean#L18) | Write the default leaf at an index. Requires a typed tree. | No | <!-- nlconstructorinit nlconstructorinitInsertLeafDefault_At_ -->
