# Bytes, hashes and signatures

[Language reference and check labels](../language.md#whole-call-check)

Byte indices start at zero. String lengths count UTF-8 bytes. A FAB operation takes a Lean environment and type declaration, then the leaves in layout order. Commitments also take an opening before the leaves.

## Bytes

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`reverseBytes32(value)`](../../tests/NativeByteReverse.lean#L43) | Reverse 32 bytes. Other lengths fail. | No | <!-- nlexpr nlexprReverseBytes32(_) -->
| [`bytes(0, "")`](../../tests/ForeignOperations.lean#L56) | Zero-pad UTF-8 text to the given length. Excess bytes fail. | No | <!-- nlexpr nlexprBytes(_,_) -->
| [`reverseBytes(packed)`](../../tests/ReadableRecordConstruction.lean#L234) | Reverse a byte sequence. Non-byte operands fail. | No | <!-- nlexpr nlexprReverseBytes(_) -->
| [`sliceBytes(me, 0, 31)`](../../tests/AddressTypeForms.lean#L48) | Take bytes from start up to but excluding stop. Bounds must fit. | No | <!-- nlexpr nlexprSliceBytes(_,_,_) -->
| [`concatBytes(key, color)`](../../tests/LanguageExamples.lean#L78) | Join byte strings in order. The result must fit the byte limit. | No | <!-- nlexpr nlexprConcatBytes(_,_) -->
| [`bytes32("")`](../../examples/openzeppelin/ConfidentialToken.lean#L58) | Zero-pad UTF-8 text to 32 bytes. Longer encodings fail. | Rule | <!-- nlexpr nlexprBytes32(_) -->
| [`toBytes32(field)`](../../tests/NativeByteReverse.lean#L15) | Encode Native or a Jubjub value in 32 bytes. Native uses little-endian order, so 513 starts with 01 02 followed by 30 zero bytes. Other types fail. The check requires a Native wire reference. | Rule | <!-- nlexpr nlexprToBytes32(_) -->
| [`fromBytes(Curve25519Base, baseBytes)`](../../tests/Curve25519.lean#L38) | Decode canonical bytes. Invalid encodings fail. | No | <!-- nlexpr nlexprFromBytes(_,_) -->
| [`reduceBytes(Secp256k1Base, raw)`](../../tests/ForeignOperations.lean#L54) | Reduce bytes into the destination field. Requires a reducing decoder. | No | <!-- nlexpr nlexprReduceBytes(_,_) -->
| [`serialize(me, 34)`](../../tests/AddressTypeForms.lean#L28) | Encode in a fixed frame. The frame must fit the type. | No | <!-- nlexpr nlexprSerialize(_,_) -->
| [`toBytes(owner, 32)`](../../tests/MigrationDeclaration.lean#L27) | Encode a number in the given byte count. Excess high bits fail. | No | <!-- nlexpr nlexprToBytes(_,_) -->
| [`deserialize(Native, frame)`](../../examples/AggregateSerialization.lean#L136) | Decode a frame. Invalid padding or values fail. | No | <!-- nlexpr nlexprDeserialize(_,_) -->
| [`byteAt(key, 0)`](../../tests/LanguageExamples.lean#L77) | Read a zero-based byte as UInt 8. The index must exist. | No | <!-- nlexpr nlexprByteAt(_,_) -->
| [`degradeToNative(digest)`](../../tests/HashDomainConversions.lean#L12) | Extract the ledger's second field limb. Requires 32 bytes. | Rule | <!-- nlexpr nlexprDegradeToNative(_) -->
| [`upgradeFromNative(field)`](../../tests/HashDomainConversions.lean#L13) | Embed a Native field in bytes. Non-field inputs fail. | No | <!-- nlexpr nlexprUpgradeFromNative(_) -->

## Hashes

Use `persistentHash(tuple(amount, bidder))` for separate values. For a tuple input or a named record, write `persistentHash(bid)`. A named record uses the `Payload` codec of a readable witness circuit. The same forms work with `persistentCommit(bid, opening)`. Each field keeps its declared width. [Ballot](../../examples/Ballot/Contract.lean) pads its one-byte choice to 32 bytes to match the opening.

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`poseidon2(17, credential, beneficiary)`](../../examples/EligibilityEscrowComposition.lean#L12) | Hash two Native values with a numeric domain. Byte operands fail. | Rule | <!-- nlexpr nlexprPoseidon2(_,_,_) -->
| [`persistentHash(bill)`](../../tests/LanguageExamples.lean#L132) | Hash a record, tuple or simple value to Bytes32 in declaration order. Opaque values and bare numbers fail. | No | <!-- nlexpr nlexprPersistentHash(_) -->
| [`persistentHash32(me)`](../../tests/AddressTypeForms.lean#L40) | Hash 32 bytes to 32 bytes. Other lengths fail. | Rule | <!-- nlexpr nlexprPersistentHash32(_) -->
| [`sha256(leafPreimage)`](../../examples/openzeppelin/ShieldedRoleGate.lean#L55) | SHA-256 digest of bytes. A field input fails. | No | <!-- nlexpr nlexprSha256(_) -->
| [`sha512(payload)`](../../tests/Sha512Fab.lean#L32) | SHA-512 digest of bytes. A field input fails. | No | <!-- nlexpr nlexprSha512(_) -->
| [`keccak256(payload)`](../../tests/Sha512Fab.lean#L33) | Keccak-256 digest of bytes, Native or a secp256k1 point. Other curves fail. | No | <!-- nlexpr nlexprKeccak256(_) -->
| [`persistentHashVector32([seed, bytes32("approve_debit")])`](../../examples/openzeppelin/ConfidentialToken.lean#L265) | Apply SHA-256 to the concatenation of 1 to 32 blocks in order. Each block needs 32 bytes. | Rule | <!-- nlexpr nlexprPersistentHashVector32([_]) -->
| [`persistentHashNative(cast(Native, epoch))`](../../examples/openzeppelin/ConfidentialToken.lean#L51) | Hash a Native field to 32 bytes. Byte operands fail. | Rule | <!-- nlexpr nlexprPersistentHashNative(_) -->
| [`persistentHashNativeVector([x, y])`](../../tests/LanguageExamples.lean#L14) | Hash Native fields to 32 bytes. Only pairs have a direct check rule. | Rule | <!-- nlexpr nlexprPersistentHashNativeVector([_]) -->
| [`persistentHashFab( boundedFabHashEnvironment, boundedFabHashPayloadType, [count])`](../../tests/BoundedFabHashCommit.lean#L21) | Hash to Bytes32. Leaves must match the named environment and type. | No | <!-- nlexpr nlexprPersistentHashFab(_,_,[_]) -->
| [`transientHashFab( boundedFabHashEnvironment, boundedFabHashPayloadType, [count])`](../../tests/BoundedFabHashCommit.lean#L25) | Hash to Native. Leaves must match the named environment and type. | No | <!-- nlexpr nlexprTransientHashFab(_,_,[_]) -->
| [`hashToCurveFab( zeroByteCurveEnvironment, zeroByteCurvePayloadType, [count, empty, flag])`](../../tests/ZeroByteFabHashToCurve.lean#L22) | Map to Jubjub. Leaves must match the named environment and type. | No | <!-- nlexpr nlexprHashToCurveFab(_,_,[_]) -->
| [`sha512Fab( sha512FabEnvironment, sha512FabPayloadType, [octets, flag, counterInput, anchor])`](../../tests/Sha512Fab.lean#L52) | Hash with SHA-512. Leaves must match the named environment and type. | No | <!-- nlexpr nlexprSha512Fab(_,_,[_]) -->
| [`keccak256Fab( sha512FabEnvironment, sha512FabPayloadType, [octets, flag, counterInput, anchor])`](../../tests/Sha512Fab.lean#L54) | Hash with Keccak-256. Leaves must match the named environment and type. | No | <!-- nlexpr nlexprKeccak256Fab(_,_,[_]) -->
| [`persistentCommit(bill, opening)`](../../tests/LanguageExamples.lean#L133) | Commit to a record, tuple or simple value with a Bytes32 opening. Opaque values and bare numbers fail. | No | <!-- nlexpr nlexprPersistentCommit(_,_) -->
| [`persistentCommitFab( scalarFabCommitEnvironment, flagType, flagOpening, [flag])`](../../tests/BoundedFabHashCommit.lean#L78) | Commit with a Bytes32 opening. Leaves must match the named environment and type. | No | <!-- nlexpr nlexprPersistentCommitFab(_,_,_,[_]) -->
| [`transientCommitFab( scalarFabCommitEnvironment, countType, transientOpening, [count])`](../../tests/BoundedFabHashCommit.lean#L76) | Commit with a Native opening. Leaves must match the named environment and type. | No | <!-- nlexpr nlexprTransientCommitFab(_,_,_,[_]) -->
| [`transientHashNativeVector([])`](../../tests/TransientHash.lean#L15) | Hash a list of fields to Native. Non-field values fail. | No | <!-- nlexpr nlexprTransientHashNativeVector([_]) -->
| [`transientHashValue(payload)`](../../tests/BoundedFabHashCommit.lean#L110) | Hash a scalar to Native. Byte inputs fail. | No | <!-- nlexpr nlexprTransientHashValue(_) -->
| [`persistentHashPoint(shared)`](../../examples/openzeppelin/ConfidentialToken.lean#L64) | Hash a Jubjub point's coordinates. Other curves fail. | After | <!-- nlexpr nlexprPersistentHashPoint(_) -->
| [`hashToCurve([])`](../../tests/HashToCurve.lean#L14) | Map fields to a Jubjub point. Byte elements fail. | No | <!-- nlexpr nlexprHashToCurve([_]) -->
| [`hashToCurveValue(payload)`](../../tests/MixedFabHashToCurve.lean#L36) | Map a value to a curve point. Requires a supported encoding. | No | <!-- nlexpr nlexprHashToCurveValue(_) -->

## Signatures and addresses

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`secp256k1EcdsaVerify(kDigest, kR, kS, kKey)`](../../tests/SignatureChecks.lean#L28) | Check a 32-byte digest, r, s and key. Use secp256k1 scalars and point. | No | <!-- nlexpr nlexprSecp256k1EcdsaVerify(_,_,_,_) -->
| [`secp256r1EcdsaVerify(pDigest, pR, pS, pKey)`](../../tests/SignatureChecks.lean#L29) | Check a 32-byte digest, r, s and key. Use secp256r1 scalars and point. | No | <!-- nlexpr nlexprSecp256r1EcdsaVerify(_,_,_,_) -->
| [`jubjubSchnorrVerify([jMessage0, jMessage1], jAnnouncement, jResponse, jKey)`](../../tests/SignatureChecks.lean#L30) | Check Native message fields, announcement, response and key. Use Jubjub points and scalar. | No | <!-- nlexpr nlexprJubjubSchnorrVerify([_],_,_,_) -->
| [`ed25519Verify(edEmpty, edR, edS, edKey)`](../../tests/SignatureChecks.lean#L31) | Check bytes, R, s and key. Use Curve25519 points and scalar. | No | <!-- nlexpr nlexprEd25519Verify(_,_,_,_) -->
| [`secp256k1EthereumAddress(ethKey)`](../../tests/SignatureChecks.lean#L33) | Derive 20 address bytes. Requires a secp256k1 point. | No | <!-- nlexpr nlexprSecp256k1EthereumAddress(_) -->

## Jubjub

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`reduceToJubjubScalar(right)`](../../tests/HashToCurve.lean#L17) | Reduce a Native field to a Jubjub scalar. Points fail. | Rule | <!-- nlexpr nlexprReduceToJubjubScalar(_) -->
| [`jubjubScalarToNative(memoR)`](../../examples/openzeppelin/ConfidentialToken.lean#L57) | Embed a Jubjub scalar in Native. Points fail. | Rule | <!-- nlexpr nlexprJubjubScalarToNative(_) -->
| [`jubjubMulGenerator(memoR)`](../../examples/openzeppelin/ConfidentialToken.lean#L62) | Multiply the Jubjub generator. Requires a Jubjub scalar. | Rule | <!-- nlexpr nlexprJubjubMulGenerator(_) -->
| [`jubjubMul(key, memoR)`](../../examples/openzeppelin/ConfidentialToken.lean#L63) | Scale a Jubjub point. Requires a Jubjub scalar. | Rule | <!-- nlexpr nlexprJubjubMul(_,_) -->
| [`jubjubAdd(balanceC1, pendingC1)`](../../examples/openzeppelin/ConfidentialToken.lean#L98) | Add two Jubjub points. Scalars fail. | Rule | <!-- nlexpr nlexprJubjubAdd(_,_) -->
| [`jubjubNeg(jubjubMulGenerator(debitR))`](../../examples/openzeppelin/ConfidentialToken.lean#L146) | Negate a Jubjub point. Scalars fail. | Rule | <!-- nlexpr nlexprJubjubNeg(_) -->
| [`jubjubX(nextC1)`](../../examples/openzeppelin/ConfidentialToken.lean#L68) | Read the x coordinate of a Jubjub point. Scalars fail. | Rule | <!-- nlexpr nlexprJubjubX(_) -->
| [`jubjubY(nextC1)`](../../examples/openzeppelin/ConfidentialToken.lean#L69) | Read the y coordinate of a Jubjub point. Scalars fail. | Rule | <!-- nlexpr nlexprJubjubY(_) -->
| [`jubjubFromCoordinates(0, 1)`](../../examples/openzeppelin/ConfidentialToken.lean#L24) | Build a Jubjub point. Coordinates must pass the point check. | Rule | <!-- nlexpr nlexprJubjubFromCoordinates(_,_) -->

## Foreign curves

| Syntax and example | Meaning and refusal | Check |
| --- | --- | --- |
| [`secp256k1Base(2)`](../../tests/ForeignOperations.lean#L22) | secp256k1 base literal. Use a canonical residue. | No | <!-- nlexpr nlexprSecp256k1Base(_) -->
| [`secp256k1Scalar(1)`](../../tests/ForeignOperations.lean#L23) | secp256k1 scalar literal. Use a canonical residue. | No | <!-- nlexpr nlexprSecp256k1Scalar(_) -->
| [`secp256k1Point(55066263022277343669578718895168534326250603453777594175500187360389116729240, 32670510020758816978083085130507043184471273380659243275938904335757337482424)`](../../tests/ForeignPointLiterals.lean#L7) | secp256k1 point literal. Coordinates must lie on the curve. | No | <!-- nlexpr nlexprSecp256k1Point(_,_) -->
| [`secp256k1Identity()`](../../tests/ForeignOperations.lean#L32) | secp256k1 identity point. No arguments. | No | <!-- nlexpr nlexprSecp256k1Identity() -->
| [`secp256r1Base(2)`](../../tests/ForeignOperations.lean#L25) | secp256r1 base literal. Use a canonical residue. | No | <!-- nlexpr nlexprSecp256r1Base(_) -->
| [`secp256r1Scalar(1)`](../../tests/ForeignOperations.lean#L26) | secp256r1 scalar literal. Use a canonical residue. | No | <!-- nlexpr nlexprSecp256r1Scalar(_) -->
| [`secp256r1Point(48439561293906451759052585252797914202762949526041747995844080717082404635286, 36134250956749795798585127919587881956611106672985015071877198253568414405109)`](../../tests/ForeignPointLiterals.lean#L13) | secp256r1 point literal. Coordinates must lie on the curve. | No | <!-- nlexpr nlexprSecp256r1Point(_,_) -->
| [`secp256r1Identity()`](../../tests/ForeignOperations.lean#L41) | secp256r1 identity point. No arguments. | No | <!-- nlexpr nlexprSecp256r1Identity() -->
| [`curve25519Base(2)`](../../tests/Curve25519.lean#L18) | Curve25519 base literal. Use a canonical residue. | No | <!-- nlexpr nlexprCurve25519Base(_) -->
| [`curve25519Scalar(1)`](../../tests/Curve25519.lean#L19) | Curve25519 scalar literal. Use a canonical residue. | No | <!-- nlexpr nlexprCurve25519Scalar(_) -->
| [`curve25519Point(15112221349535400772501151409588531511454012693041857206046113283949847762202, 46316835694926478169428394003475163141307993866256225615783033603165251855960)`](../../tests/ForeignPointLiterals.lean#L19) | Curve25519 point literal. Coordinates must lie on the curve. | No | <!-- nlexpr nlexprCurve25519Point(_,_) -->
| [`curve25519Identity()`](../../tests/Curve25519.lean#L24) | Curve25519 identity point. No arguments. | No | <!-- nlexpr nlexprCurve25519Identity() -->
| [`foreignAdd(scalar, scalar)`](../../tests/Curve25519.lean#L19) | Add foreign values. Curve and role must agree. | No | <!-- nlexpr nlexprForeignAdd(_,_) -->
| [`foreignSub(pointResult, curveMulGenerator(scalar))`](../../tests/Curve25519.lean#L32) | Subtract foreign values. Curve and role must agree. | No | <!-- nlexpr nlexprForeignSub(_,_) -->
| [`foreignMul(kScalar, foreignInv(kScalar))`](../../tests/ForeignOperations.lean#L30) | Multiply foreign field values. Fields must agree. | No | <!-- nlexpr nlexprForeignMul(_,_) -->
| [`foreignNeg(kBase)`](../../tests/ForeignOperations.lean#L28) | Negate a foreign field element or point. Native values fail. | No | <!-- nlexpr nlexprForeignNeg(_) -->
| [`foreignInv(base)`](../../tests/Curve25519.lean#L18) | Invert a foreign field value. Zero fails. | No | <!-- nlexpr nlexprForeignInv(_) -->
| [`curveMul(point, scalar)`](../../tests/Curve25519.lean#L20) | Scale a foreign point. Curve and scalar must agree. | No | <!-- nlexpr nlexprCurveMul(_,_) -->
| [`curveMulGenerator(scalar)`](../../tests/Curve25519.lean#L20) | Scale the generator of the scalar's curve. Base elements fail. | No | <!-- nlexpr nlexprCurveMulGenerator(_) -->
| [`curveX(point)`](../../tests/Curve25519.lean#L33) | Read a foreign point's x coordinate. Scalars fail. | No | <!-- nlexpr nlexprCurveX(_) -->
| [`curveY(point)`](../../tests/Curve25519.lean#L33) | Read a foreign point's y coordinate. Scalars fail. | No | <!-- nlexpr nlexprCurveY(_) -->
| [`curveFromCoordinates(curveX(point), curveY(point))`](../../tests/Curve25519.lean#L33) | Build a point from matching base elements. Invalid points fail. | No | <!-- nlexpr nlexprCurveFromCoordinates(_,_) -->
| [`foreignToBytes(base)`](../../tests/Curve25519.lean#L22) | Encode a foreign value. Native operands fail. | No | <!-- nlexpr nlexprForeignToBytes(_) -->
