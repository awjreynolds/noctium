# Types and bindings

[Language reference and check labels](../language.md#whole-call-check)

Write a type after a colon. UInt uses a bit width. UIntRange uses an exclusive bound. Both include zero. For example, UInt 8 and UIntRange 256 have the same range.

## Scalars and names

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`Age`](../../tests/NumberedMembers.lean#L67) | Use a declared type by name. Unknown names fail. | After | <!-- nltype nominalUIntTypeName -->
| [`UInt 64`](../../tests/LanguageExamples.lean#L21) | Reject `Uint 64`. The link shows the correction. | Refused | <!-- nltype unknownSizedType -->
| [`Native`](../../tests/LanguageExamples.lean#L11) | Field element. Literals must be below the field modulus. | Rule | <!-- nltype nltypeNative -->
| [`Bool`](../../tests/LanguageExamples.lean#L31) | Truth value. Numeric inputs need an explicit conversion. | Rule | <!-- nltype nltypeBool -->
| [`UInt 64`](../../tests/LanguageExamples.lean#L21) | Unsigned integer with this many bits. Maximum width 248. | Rule | <!-- nltype nltypeUInt_ -->
| [`UIntRange 7`](../../tests/BoundedFabHashCommit.lean#L18) | Unsigned integer below this bound. Use 1 through 2^248. | Rule | <!-- nltype nltypeUIntRange_ -->
| [`Bytes32`](../../tests/LanguageExamples.lean#L13) | Exactly 32 bytes. Other lengths fail. | Rule | <!-- nltype nltypeBytes32 -->
| [`ContractRef Desk`](../../tests/ContractRefAddress.lean#L9) | Address bound to a declared interface. Methods must match. | After | <!-- nltype nltypeContractRef_ -->
| [`Bytes 32`](../../tests/SourceFormCoverage.lean#L16) | Fixed byte count. Maximum 16,777,216. Operations have smaller limits. | After | <!-- nltype nltypeBytes_ -->
| [`OpaqueBytes`](../../tests/TypedSumControls.lean#L28) | Opaque byte sequence. Scalar casts fail. | No | <!-- nltype nltypeOpaqueBytes -->
| [`OpaqueString`](../../tests/OpaqueCells.lean#L18) | Text from 0 to 32,764 UTF-8 bytes. A final zero byte is refused. Entries read, write and return text from `cell note : OpaqueString` or `tree notes : Bytes32 => OpaqueString`. A constructor also sets text cells. Entries cannot read or write sealed text cells. | No | <!-- nltype nltypeOpaqueString -->
| [`noctium_enum ImportedPhase where draft live end`](../../tests/modules/ImportedModuleTypes.lean#L380) | Declare ordered alternatives. Repeated names fail. A contract gets a value from an input, a parameter or a cell. It cannot write an alternative by name. | After | <!-- command noctiumEnumTypeCommand -->
| [`noctium_uint_type Age := UInt 8`](../../tests/NumberedMembers.lean#L64) | Name an unsigned type. Widths above 248 fail. | After | <!-- command noctiumUIntTypeCommand -->
| [`noctium_field_type Count := Field`](../../tests/modules/ImportedModuleTypes.lean#L9) | Name a field type. Duplicate names fail. | After | <!-- command noctiumFieldTypeCommand -->

## Curve values

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`JubjubScalar`](../../tests/NativeInverse.lean#L8) | Scalar for Jubjub. Use an explicit conversion from Native. | After | <!-- nltype nltypeJubjubScalar -->
| [`JubjubPoint`](../../tests/MaybeBytesCurves.lean#L8) | Jubjub point. A scalar cannot stand for a point. | After | <!-- nltype nltypeJubjubPoint -->
| [`Secp256k1Base`](../../tests/ForeignOperations.lean#L10) | secp256k1 base field element. Mixing curves or roles fails. | No | <!-- nltype nltypeSecp256k1Base -->
| [`Secp256k1Scalar`](../../tests/SignatureChecks.lean#L10) | secp256k1 scalar. Mixing curves or roles fails. | No | <!-- nltype nltypeSecp256k1Scalar -->
| [`Secp256k1Point`](../../tests/ForeignPointLiterals.lean#L6) | secp256k1 point. Mixing curves or roles fails. | No | <!-- nltype nltypeSecp256k1Point -->
| [`Secp256r1Base`](../../tests/ForeignOperations.lean#L13) | secp256r1 base field element. Mixing curves or roles fails. | No | <!-- nltype nltypeSecp256r1Base -->
| [`Secp256r1Scalar`](../../tests/ForeignOperations.lean#L14) | secp256r1 scalar. Mixing curves or roles fails. | No | <!-- nltype nltypeSecp256r1Scalar -->
| [`Secp256r1Point`](../../tests/ForeignPointLiterals.lean#L12) | secp256r1 point. Mixing curves or roles fails. | No | <!-- nltype nltypeSecp256r1Point -->
| [`Curve25519Base`](../../tests/Curve25519.lean#L10) | Curve25519 base field element. Mixing curves or roles fails. | No | <!-- nltype nltypeCurve25519Base -->
| [`Curve25519Scalar`](../../tests/Curve25519.lean#L11) | Curve25519 scalar. Mixing curves or roles fails. | No | <!-- nltype nltypeCurve25519Scalar -->
| [`Curve25519Point`](../../tests/Curve25519.lean#L12) | Curve25519 point. Mixing curves or roles fails. | No | <!-- nltype nltypeCurve25519Point -->

## Products and choices

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`[UInt 8, Bool]`](../../tests/OrdinaryTupleInputs.lean#L9) | Tuple in field order. The binding pattern must match its arity. | After | <!-- nltype nltype[_] -->
| [`Vector(2, UInt 8)`](../../tests/AggregateState.lean#L13) | Fixed count of one element type. Mixed element types fail. | After | <!-- nltype nltypeVector(_,_) -->
| [`Maybe(UInt 8)`](../../tests/AggregateState.lean#L16) | Presence flag and payload. A present value needs the declared type. | After | <!-- nltype nltypeMaybe(_) -->
| [`Either(UInt 8, UInt 8)`](../../tests/AggregateState.lean#L15) | Tagged choice. A value in the wrong arm fails its type check. | After | <!-- nltype nltypeEither(_,_) -->

## Patterns

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`first`](../../tests/ReadableBindPatterns.lean#L134) | Bind one value. A duplicate binding fails. | After | <!-- noctium_bind_pattern noctium_bind_pattern_ -->
| [`_`](../../tests/ReadableBindPatterns.lean#L36) | Skip a value. No name becomes available. | After | <!-- noctium_bind_pattern noctium_bind_pattern__1 -->
| [`[selected]`](../../tests/SequenceAssignment.lean#L240) | Unpack by position. Wrong arity fails. | After | <!-- noctium_bind_pattern noctium_bind_pattern[_] -->
| [`{count := amount}`](../../tests/ReadableBindPatterns.lean#L36) | Unpack by field. Unknown fields fail. | After | <!-- noctium_bind_pattern noctium_bind_pattern{_} -->
| [`ignored := _`](../../tests/NamedCompositeConstructor.lean#L39) | Bind or rename a field. Repeated fields fail. | After | <!-- noctium_bind_field noctium_bind_field_:=_ -->
