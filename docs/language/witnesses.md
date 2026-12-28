# Witnesses and private state

[Language reference and check labels](../language.md#whole-call-check)

A witness declaration fixes the callback signature. A witness circuit calls the host and constrains results. A private state declaration names wallet cells. A stage statement prepares an update. A Payload name refers to a Lean codec.

## Declarations

A witness circuit accepts three optional clauses before `where`. Keep this order.

1. `using` names the wire codecs for payloads. Separate names with commas. Duplicate codecs fail.
2. `with` brings helper libraries into scope. Ambiguous calls fail.
3. `expose checkedCircuit` quotes the checked circuit value. Other option names fail.

A source function accepts only `with` after the result type. For a [program entry](contracts.md#programs-and-modules), put `expose checkedCircuit` after the entry name.

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`noctium_witness_circuit empty where public enabled : Bool end`](../../tests/ScalarOutputGroup.lean#L30) | Define a witness circuit. Referenced libraries and schemas must resolve. | After | <!-- command noctiumAuthoredWitnessCircuitCommand -->
| [`noctium_witness_circuit discloseBytes expose checkedCircuit where public caseId : UInt 8 let payload := witness readPrivateBytes(caseId) output disclosedBytes : OpaqueBytes := disclose(payload) end`](../../contracts/OpaqueByteWitnessCell.lean#L9) | Quote the checked circuit. Only checkedCircuit follows expose. | After | <!-- command noctiumAuthoredWitnessCircuitCommand@expose -->
| [`noctium_witness_circuit fixedByteMerklePathInputs using pathWire with rootProgram where let proofPath := witness readPath() output root := disclose(merklePathRootTypedLeaf(proofPath)) end`](../../tests/FixedByteMerklePath.lean#L24) | Resolve the path codec and link the helper program. Both names must exist. | After | <!-- command noctiumAuthoredWitnessCircuitCommand@using-with -->
| [`noctium_function keep(x : Amount) : Amount where return x end`](../../tests/SourceFunctions.lean#L144) | Define a function with a typed result. The returned expression must fit. | After | <!-- command sourceFunctionCommand -->
| [`noctium_function reversed(x : UInt 8, y : UInt 16) : Bool with smaller where return boolNot(smaller(x, y)) end`](../../tests/SourceFunctions.lean#L177) | Bind smaller as a helper. An unresolved library fails. | After | <!-- command sourceFunctionCommand@with -->
| [`Bool`](../../tests/NamedProofUnit.lean#L19) | Accept a typed witness input. Unknown types fail. | After | <!-- noctium_witness_input_type noctium_witness_input_type_ -->
| [`Payload flags`](../../tests/TypedSumControls.lean#L39) | Use a named payload codec. The codec must resolve. | After | <!-- noctium_witness_input_type noctium_witness_input_typePayload_ -->
| [`cell last : Native`](../../tests/ReadableFiniteRange.lean#L6) | Declare a wallet cell. Its type or codec must resolve. | No | <!-- noctium_private_field noctium_private_fieldCell_:_ -->
| [`noctium_private_state Vault where cell active : Bool end`](../../tests/InterfaceEligibility.lean#L80) | Group private cells. Duplicate fields fail. | No | <!-- command noctiumPrivateStateCommand -->
| [`a : Bool`](../../tests/SequenceAssignment.lean#L59) | Declare a typed callback argument. Names must be distinct. | After | <!-- noctium_witness_parameter noctium_witness_parameter_:_ -->
| [`b : Payload wideTuple`](../../tests/SequenceAssignment.lean#L59) | Declare a payload argument. The codec must resolve. | After | <!-- noctium_witness_parameter noctium_witness_parameter_:Payload_ -->
| [`Payload bytePair`](../../tests/ReadableIteration.lean#L27) | Return an encoded payload. The codec must resolve. | After | <!-- noctium_witness_result noctium_witness_resultPayload_ -->
| [`Bool`](../../tests/ReadableIteration.lean#L8) | Specify a callback result. Use Unit for no value. | After | <!-- noctium_witness_result noctium_witness_result_ -->
| [`noctium_witness firstArg() : Bool`](../../tests/SequenceAssignment.lean#L56) | Declare a witness callback. Uses must match its signature. | No | <!-- command noctiumWitnessDeclarationCommand -->
| [`witness load(seed)`](../../tests/ReadableBindPatterns.lean#L36) | Invoke a callback for a result. A Unit result cannot supply a value. | No | <!-- nlexpr nlexprWitness_(_) -->

## Statements

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`public a : UInt 8`](../../tests/SourceFunctions.lean#L25) | Declare public data and optional pattern. The pattern must fit. | After | <!-- noctium_witness_statement noctium_witness_statementPublic_:_As_ -->
| [`private raw : UInt 9`](../../tests/NominalUInt.lean#L28) | Declare private data and optional pattern. The pattern must fit. | After | <!-- noctium_witness_statement noctium_witness_statementPrivate_:_As_ -->
| [`let checked := flag`](../../tests/SourceFunctions.lean#L15) | Bind a local with optional type. Any annotation must agree. | After | <!-- noctium_witness_statement noctium_witness_statementLet_:_:=_ -->
| [`let pair : Payload wideTuple := left`](../../tests/SequenceAssignment.lean#L44) | Bind a payload. Its codec must match. | After | <!-- noctium_witness_statement noctium_witness_statementLet_:Payload_:=_ -->
| [`let [first, _] := pair`](../../tests/ReadableBindPatterns.lean#L134) | Unpack a sequence. The pattern must have the right length. | After | <!-- noctium_witness_statement noctium_witness_statementLet[_]:=_ -->
| [`let {measures := [measured, _], reading := {count := amount}} := witness load(seed)`](../../tests/ReadableBindPatterns.lean#L36) | Unpack a record. Named fields must exist. | After | <!-- noctium_witness_statement noctium_witness_statementLet{_}:=_ -->
| [`read private Wallet.balance as balance`](../../tests/NominalUInt.lean#L40) | Read a wallet cell. The schema must declare the cell. | No | <!-- noctium_witness_statement noctium_witness_statementReadPrivate_As_ -->
| [`witness rangeObserve(skipped)`](../../tests/ReadableFiniteRange.lean#L111) | Run a callback without a value. Arguments must match. | No | <!-- noctium_witness_statement noctium_witness_statementWitness_(_) -->
| [`assert flag, "disabled"`](../../tests/SourceFunctions.lean#L19) | Check a condition with an optional name. False fails. | After | <!-- noctium_witness_statement noctium_witness_statementAssert_,_As_ -->
| [`stage Vault.active := false`](../../tests/InterfaceEligibility.lean#L87) | Stage a private cell update. Its type must match the schema. | No | <!-- noctium_witness_statement noctium_witness_statementStage_:=_ -->
| [`output mapped := bumped`](../../tests/ReadableIteration.lean#L211) | Publish a result. Private dependencies need a permitted release. | After | <!-- noctium_witness_statement noctium_witness_statementOutput_:_:=_ -->
| [`if eq(value, 7) then assert eq(i, 0), "i must be 0" end`](../../tests/EmptyLoopReturn.lean#L8) | Choose witness statements. The condition must be Boolean. | After | <!-- noctium_witness_statement noctium_witness_statementIf_Then_Else_End -->
| [`0`](../../tests/SourceFunctions.lean#L14) | Supply a literal range bound. Expansion is bounded. | After | <!-- noctium_range_bound noctium_range_bound_ -->
| [`(1)`](../../tests/LanguageExamples.lean#L87) | Supply a Lean range bound. The term must reduce to a natural number. | After | <!-- noctium_range_bound noctium_range_bound(_) -->
| [`for j in 0 ..< 1 do witness rangeObserve(add(i, j)) end`](../../tests/ReadableFiniteRange.lean#L106) | Repeat over a half-open range. Expansion is bounded. | After | <!-- noctium_witness_statement noctium_witness_statementFor_In_..<_Do_End -->
| [`for unused in items do assert false, "false must hold" end`](../../tests/ReadableContainerLoop.lean#L120) | Iterate a sequence. Any element annotation must agree. | After | <!-- noctium_witness_statement noctium_witness_statementFor_:_In_Do_End -->

## Callbacks and iteration

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`let alias := item`](../../tests/ReadableIteration.lean#L48) | Bind a callback local. Unknown names fail. | After | <!-- noctium_callback_step noctium_callback_stepLet_:=_ -->
| [`assert boolNot(eq(next, 85)), "check failed: boolNot(eq(next, 85))"`](../../tests/ReadableIteration.lean#L230) | Require a callback condition. False rejects the computation. | After | <!-- noctium_callback_step noctium_callback_stepAssert_,_ -->
| [`do let yesAlias := leftItem let noAlias := rightItem return if true then yesAlias else noAlias end`](../../tests/ReadableIteration.lean#L74) | Sequence callback steps. The result must match the expected type. | After | <!-- nlexpr nlexprDo_Return_End -->
| [`map([bytes], fun value => add(value, item))`](../../tests/ReadableContainerLoop.lean#L108) | Map a function over sequences. Lengths must agree. | After | <!-- nlexpr nlexprMap([_],Fun_=>_) -->
| [`fold(cast(Native, 0), [mapped], fun acc value => add(acc, value))`](../../tests/ReadableIteration.lean#L172) | Fold from an initial value. The accumulator type must stay fixed. | After | <!-- nlexpr nlexprFold(_,[_],Fun_=>_) -->
| [`keep(x)`](../../tests/SourceFunctions.lean#L150) | Call a named function. The function must be available in scope. | After | <!-- nlexpr nlexprAssertThenAssertUnit_(_) -->

## Payloads

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`cast(Payload statusWire, uintOrdinal)`](../../tests/CheckedEnumCasts.lean#L27) | Convert to a payload layout. Components must fit. | After | <!-- nlexpr nlexprCast(Payload_,_) -->
| [`encode(paymentWire, payment)`](../../examples/AggregateSerialization.lean#L25) | Encode with a named codec. The input shape must match. | After | <!-- nlexpr nlexprEncode(_,_) -->
| [`decode(bytePair, frame)`](../../tests/ReadableIteration.lean#L209) | Decode with a named codec. Invalid encodings fail. | After | <!-- nlexpr nlexprDecode(_,_) -->
| [`deserialize(Payload statusWire, wire)`](../../tests/DirectFieldlessEnumCodec.lean#L21) | Read a payload frame. The schema must match. | After | <!-- nlexpr nlexprDeserialize(Payload_,_) -->
| [`default(Payload statusWire)`](../../tests/CheckedEnumCasts.lean#L28) | Construct a payload default. The codec must resolve. | After | <!-- nlexpr nlexprDefault(Payload_) -->
| [`epoch := 0`](../../tests/ReadableRecordConstruction.lean#L194) | Set a named field. Unknown fields fail. | After | <!-- noctium_record_field noctium_record_field_:=_ -->
| [`..wrapped`](../../tests/ReadableRecordConstruction.lean#L195) | Spread a record. The layout must fit. | After | <!-- noctium_record_field noctium_record_field.._ -->
| [`record(Payload envelopeWire, {..wrapped, epoch := seed})`](../../tests/ReadableRecordConstruction.lean#L195) | Construct a record with a named codec. Required fields must be present. | After | <!-- nlexpr nlexprRecord(Payload_,{_}) -->

## Sequences and choices

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`7`](../../tests/ReadableRecordConstruction.lean#L227) | Supply one item. Its type must fit the position. | After | <!-- noctium_tuple_item noctium_tuple_item_ -->
| [`..item`](../../tests/NamedAddressValues.lean#L182) | Splice a sequence. A scalar is not a sequence. | After | <!-- noctium_tuple_item noctium_tuple_item.._ -->
| [`tuple(raw, amount)`](../../tests/SequenceAssignment.lean#L239) | Group values in order. A destination tuple must match. | After | <!-- nlexpr nlexprTuple(_) -->
| [`packBytes(..item)`](../../tests/NamedAddressValues.lean#L182) | Pack byte values. Elements must fit UInt 8. | After | <!-- nlexpr readablePackBytes -->
| [`vector(color, encoded)`](../../tests/NamedAddressValues.lean#L182) | Build a vector. Elements must share a type. | After | <!-- nlexpr readableVector -->
| [`vector(Payload wideVectorWire, [uint(5), ..values])`](../../tests/ReadableRecordConstruction.lean#L256) | Build a vector with a codec. Length and element type must match. | After | <!-- nlexpr nlexprVector(Payload_,[_]) -->
| [`some(memo)`](../../tests/MaybeBytesCurves.lean#L10) | Wrap a present value. Its type must fit the option. | After | <!-- nlexpr nlexprSome(_) -->
| [`none(Payload flags)`](../../tests/TypedSumControls.lean#L41) | Build an absent payload. The codec must resolve. | After | <!-- nlexpr nlexprNone(Payload_) -->
| [`none(Bytes 3)`](../../tests/MaybeBytesCurves.lean#L11) | Build an absent typed value. The element type must resolve. | After | <!-- nlexpr nlexprNone(_) -->
| [`none(Unit)`](../../tests/ReadableUnitBindings.lean#L17) | Supply Unit or a declared name for an absent value. Unknown names fail. | After | <!-- nlexpr nlexprNone(_)_1 -->
| [`either(tag, text, binary)`](../../tests/TypedSumControls.lean#L30) | Build a choice from a tag and two arms. Tag must be Boolean. | After | <!-- nlexpr nlexprEither(_,_,_) -->
| [`left(Payload eitherWire, value)`](../../tests/EitherBranchConstruction.lean#L33) | Build the left choice. The value must match the left arm. | After | <!-- nlexpr readableEitherLeft -->
| [`right(Payload eitherWire, value)`](../../tests/EitherBranchConstruction.lean#L38) | Build the right choice. The value must match the right arm. | After | <!-- nlexpr nlexprRight(Payload_,_) -->
| [`field(decoded, info)`](../../examples/AggregateSerialization.lean#L36) | Project a record field. The name must exist. | After | <!-- nlexpr nlexprField(_,_) -->
| [`elementAt(info, 0)`](../../examples/AggregateSerialization.lean#L55) | Index a sequence from zero. The index must fit. | After | <!-- nlexpr nlexprElementAt(_,_) -->
| [`slice(pair, 1, 2)`](../../tests/SequenceAssignment.lean#L240) | Take a half-open slice. Bounds must be ordered and in range. | After | <!-- nlexpr readableSequenceSlice -->
| [`enumTag(field(payment, side))`](../../examples/AggregateSerialization.lean#L47) | Read an enum ordinal. Requires an enum. | After | <!-- nlexpr nlexprEnumTag(_) -->
| [`enumMember(onlyWire, Only)`](../../tests/DirectFieldlessEnumCodec.lean#L63) | Select a declared alternative. Unknown members fail. | After | <!-- nlexpr nlexprEnumMember(_,_) -->
