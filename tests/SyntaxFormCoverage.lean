import Lean
import Noctium.Frontend
import Noctium.Authoring

open Lean Meta
open scoped Noctium

private def walkConstants (walk : Name) : MetaM (Array ConstantInfo) := do
  let environment ← getEnv
  let mut pending := #[walk, Compiler.mkUnsafeRecName walk]
  let mut seen : NameSet := {}
  let mut found := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name || !walk.isPrefixOf name then continue
    seen := seen.insert name
    let some info := environment.find? name | continue
    let some value := info.value? (allowOpaque := Bool.true) | continue
    found := found.push info
    pending := pending ++ value.getUsedConstants ++ #[Compiler.mkUnsafeRecName name]
  return found

private def namedForms (walk : Name) : MetaM NameSet := do
  let forms ← IO.mkRef ({} : NameSet)
  for info in ← walkConstants walk do
    let some value := info.value? (allowOpaque := Bool.true) | continue
    value.forEach fun term => do
      if term.isAppOfArity ``Syntax.isOfKind 2 then
        let some kind := term.appArg!.name? | throwError "unread syntax kind {term.appArg!}"
        forms.modify (·.insert kind)
  forms.get

private def parserForms (category : Name) : MetaM (Array Name) := do
  let some found := (Parser.parserExtension.getState (← getEnv)).categories.find? category
    | throwError "no syntax category {category}"
  return found.kinds.foldl (init := #[]) fun forms kind _ => forms.push kind

private def shortName (form : Name) : String :=
  (form.replacePrefix `Noctium .anonymous).toString (escape := Bool.false)

private def leftToDefault (category walk : Name) : MetaM (List String) := do
  let named ← namedForms walk
  let forms ← parserForms category
  unless forms.any named.contains do throwError "{walk} names no form of {category}"
  return ((forms.filter (!named.contains ·)).map shortName).toList.mergeSort

private def inFile (file walk : Name) : Name :=
  Name.num (`_private ++ file) 0 ++ `Noctium ++ walk

private inductive Handled where
  | allBut (left : List String)
  | only (named : List String)

private def expressionForms : List String := [
    "infixSubtraction", "nlexprAdd(_,_)", "nlexprAndThen(_,_)", "nlexprAssert(_,_)",
    "nlexprAssert(_,_,_)", "nlexprAssertThenAssertUnit_(_)", "nlexprAssumeFreshOpening(_)",
    "nlexprBoolAnd(_,_)", "nlexprBoolNot(_)", "nlexprBoolOr(_,_)", "nlexprBoolXor(_,_)",
    "nlexprByteAt(_,_)", "nlexprBytes(_,_)", "nlexprBytes32(_)",
    "nlexprCallCommitment(_,_,[_],[_])", "nlexprCallCommitment(_,_,_,[_],[_])",
    "nlexprCallCommitment(_,_,_,_,[_],[_])", "nlexprCast(Payload_,_)", "nlexprCast(_,_)",
    "nlexprConcatBytes(_,_)", "nlexprCopyValue(_)", "nlexprCurve25519Base(_)",
    "nlexprCurve25519Identity()", "nlexprCurve25519Point(_,_)", "nlexprCurve25519Scalar(_)",
    "nlexprCurveFromCoordinates(_,_)", "nlexprCurveMul(_,_)", "nlexprCurveMulGenerator(_)",
    "nlexprCurveX(_)", "nlexprCurveY(_)", "nlexprDecode(_,_)", "nlexprDefault(Payload_)",
    "nlexprDefault(_)", "nlexprDegradeToNative(_)", "nlexprDeserialize(Payload_,_)",
    "nlexprDeserialize(_,_)", "nlexprDisclose(_)", "nlexprDo_Return_End",
    "nlexprEd25519Verify(_,_,_,_)", "nlexprEither(_,_,_)", "nlexprElementAt(_,_)",
    "nlexprEncode(_,_)", "nlexprEnumMember(_,_)", "nlexprEnumTag(_)", "nlexprEq(_,_)",
    "nlexprFalse", "nlexprField(_,_)", "nlexprFold(_,[_],Fun_=>_)", "nlexprForeignAdd(_,_)",
    "nlexprForeignInv(_)", "nlexprForeignMul(_,_)", "nlexprForeignNeg(_)",
    "nlexprForeignSub(_,_)", "nlexprForeignToBytes(_)", "nlexprFromBytes(_,_)",
    "nlexprHashToCurve([_])", "nlexprHashToCurveFab(_,_,[_])", "nlexprHashToCurveValue(_)",
    "nlexprIf_Then_Else_", "nlexprInv(_)", "nlexprIte(_,_,_)", "nlexprJubjubAdd(_,_)",
    "nlexprJubjubFromCoordinates(_,_)", "nlexprJubjubMul(_,_)", "nlexprJubjubMulGenerator(_)",
    "nlexprJubjubNeg(_)", "nlexprJubjubScalarToNative(_)",
    "nlexprJubjubSchnorrVerify([_],_,_,_)", "nlexprJubjubX(_)", "nlexprJubjubY(_)",
    "nlexprKeccak256(_)", "nlexprKeccak256Fab(_,_,[_])", "nlexprLet_:=_In_",
    "nlexprMap([_],Fun_=>_)", "nlexprMul(_,_)", "nlexprNativeToken()", "nlexprNone(Payload_)",
    "nlexprNone(_)", "nlexprNone(_)_1", "nlexprOrElse(_,_)",
    "nlexprPersistentCommitFab(_,_,_,[_])", "nlexprPersistentHash32(_)",
    "nlexprPersistentHashFab(_,_,[_])", "nlexprPersistentHashNative(_)",
    "nlexprPersistentHashNativeVector([_])", "nlexprPersistentHashPoint(_)",
    "nlexprPersistentHashVector32([_])", "nlexprPoseidon2(_,_,_)",
    "nlexprPublicAddressContract(_)", "nlexprPublicAddressUser(_)",
    "nlexprRecord(Payload_,{_})", "nlexprReduceBytes(_,_)", "nlexprReduceToJubjubScalar(_)",
    "nlexprReverseBytes(_)", "nlexprReverseBytes32(_)", "nlexprRight(Payload_,_)",
    "nlexprSecp256k1Base(_)", "nlexprSecp256k1EcdsaVerify(_,_,_,_)",
    "nlexprSecp256k1EthereumAddress(_)", "nlexprSecp256k1Identity()",
    "nlexprSecp256k1Point(_,_)", "nlexprSecp256k1Scalar(_)", "nlexprSecp256r1Base(_)",
    "nlexprSecp256r1EcdsaVerify(_,_,_,_)", "nlexprSecp256r1Identity()",
    "nlexprSecp256r1Point(_,_)", "nlexprSecp256r1Scalar(_)", "nlexprSelect(_,_,_)",
    "nlexprSerialize(_,_)", "nlexprSha256(_)", "nlexprSha512(_)", "nlexprSha512Fab(_,_,[_])",
    "nlexprShieldedBurnKey()", "nlexprShieldedIndexedNonce(_,_)",
    "nlexprShieldedOutputNonce(_)", "nlexprSliceBytes(_,_,_)", "nlexprSome(_)",
    "nlexprSub(_,_)", "nlexprToBytes(_,_)", "nlexprToBytes32(_)", "nlexprTokenType(_,_)",
    "nlexprTransientCommitFab(_,_,_,[_])", "nlexprTransientHashFab(_,_,[_])",
    "nlexprTransientHashNativeVector([_])", "nlexprTransientHashValue(_)", "nlexprTrue",
    "nlexprTuple(_)", "nlexprUint(_)", "nlexprUpgradeFromNative(_)",
    "nlexprVector(Payload_,[_])", "nlexprWitness_(_)", "nlexpr_", "nlexpr__1", "nlexpr___",
    "ordinaryTupleProjectionSyntax", "readableEitherLeft", "readablePackBytes",
    "readableSequenceSlice", "readableVector", "solidityEquality"]

private def effectForms : List String := [
    "nleffectAssertMissing(_[_]),_", "nleffectAssert_,_", "nleffectBlockTimeAfter(_)As_",
    "nleffectBlockTimeAtOrAfter(_)As_", "nleffectBlockTimeAtOrBefore(_)As_",
    "nleffectBlockTimeBefore(_)As_", "nleffectCheckRoot_Against_As_",
    "nleffectCounterLessThan_Against_As_", "nleffectDecrement_By_",
    "nleffectHeadOrDefault_As(_,_)", "nleffectIncrement_By_", "nleffectInsertDefault_",
    "nleffectInsertDefault_[_]", "nleffectInsertDefault_[_][_]", "nleffectInsertDefault__1",
    "nleffectInsertFieldIndex_At_:=_", "nleffectInsertField_:=_",
    "nleffectInsertHashIndex_At_:=_", "nleffectInsertHash_:=_", "nleffectInsertLeafDefault_At_",
    "nleffectInsertLeafIndex_At_:=_", "nleffectInsertLeaf_:=_", "nleffectInsert_",
    "nleffectInsert_:=_", "nleffectInsert_:=__1", "nleffectInsert_:=__2",
    "nleffectInsert_KeepingNumber", "nleffectInsert_[_]", "nleffectInsert_[_]:=EmptyMap",
    "nleffectInsert_[_]:=_", "nleffectInsert_[_]:=__1", "nleffectInsert_[_]:=__2",
    "nleffectInsert_[_]:=__3", "nleffectInsert_[_][_]", "nleffectInsert_[_][_]:=_",
    "nleffectInsert_[_][_]:=__1", "nleffectInsert_[_][_]:=__2", "nleffectInsert_[_][_]:=__3",
    "nleffectInsert_[_][_][_]:=_", "nleffectKnownCoin(_)As_", "nleffectMember_As_",
    "nleffectMember_As__1", "nleffectMember_[_]As_", "nleffectMember_[_][_]As_",
    "nleffectMergeCoins(_,_)As_", "nleffectMintCoin(_,_,_)As_",
    "nleffectMintCoinTo(_,_,_,_)As_", "nleffectMintUnshieldedTo(_,_,_,_)As_",
    "nleffectPopFront_", "nleffectPushFront_:=_", "nleffectReadCallerAs(_,_,_,_)",
    "nleffectReadSelfAs_", "nleffectRead_As_", "nleffectRead_As__1", "nleffectRead_[_]As_",
    "nleffectRead_[_][_]As_", "nleffectReceiveCoin(_,_)As_", "nleffectRemove_",
    "nleffectRemove_[_]", "nleffectRemove_[_][_]", "nleffectRemove__1", "nleffectResetHistory_",
    "nleffectReset_", "nleffectSendCoin(_,_,_)As(_,_)", "nleffectTokenBalance(_,_)As_",
    "nleffectTokenBalanceGt(_,_,_)As_", "nleffectTokenBalanceLt(_,_,_)As_",
    "nleffectWhen_Assert_,_", "nleffectWhen_BlockTimeAfter(_)As_",
    "nleffectWhen_BlockTimeAtOrAfter(_)As_", "nleffectWhen_BlockTimeAtOrBefore(_)As_",
    "nleffectWhen_BlockTimeBefore(_)As_", "nleffectWhen_CheckRoot_Against_As_",
    "nleffectWhen_CounterLessThan_Against_As_", "nleffectWhen_Decrement_By_",
    "nleffectWhen_HeadOrDefault_As(_,_)", "nleffectWhen_Increment_By_",
    "nleffectWhen_InsertDefault_", "nleffectWhen_InsertDefault_[_]",
    "nleffectWhen_InsertDefault_[_][_]", "nleffectWhen_InsertDefault__1",
    "nleffectWhen_InsertFieldIndex_At_:=_", "nleffectWhen_InsertField_:=_",
    "nleffectWhen_InsertHashIndex_At_:=_", "nleffectWhen_InsertHash_:=_",
    "nleffectWhen_InsertLeafDefault_At_", "nleffectWhen_InsertLeafIndex_At_:=_",
    "nleffectWhen_InsertLeaf_:=_", "nleffectWhen_Insert_", "nleffectWhen_Insert_:=_",
    "nleffectWhen_Insert_:=__1", "nleffectWhen_Insert_KeepingNumber", "nleffectWhen_Insert_[_]",
    "nleffectWhen_Insert_[_]:=_", "nleffectWhen_Insert_[_]:=__1",
    "nleffectWhen_Insert_[_]:=__2", "nleffectWhen_Insert_[_][_]",
    "nleffectWhen_Insert_[_][_]:=_", "nleffectWhen_Insert_[_][_]:=__1",
    "nleffectWhen_Member_As_", "nleffectWhen_Member_As__1", "nleffectWhen_Member_[_]As_",
    "nleffectWhen_Member_[_][_]As_", "nleffectWhen_MintUnshieldedTo(_,_,_,_)As_",
    "nleffectWhen_PopFront_", "nleffectWhen_PushFront_:=_",
    "nleffectWhen_ReadCallerAs(_,_,_,_)", "nleffectWhen_ReadSelfAs_", "nleffectWhen_Read_As_",
    "nleffectWhen_Read_As__1", "nleffectWhen_Read_[_]As_", "nleffectWhen_Read_[_][_]As_",
    "nleffectWhen_Remove_", "nleffectWhen_Remove_[_]", "nleffectWhen_Remove_[_][_]",
    "nleffectWhen_Remove__1", "nleffectWhen_ResetHistory_", "nleffectWhen_Reset_",
    "nleffectWhen_TokenBalance(_,_)As_", "nleffectWhen_TokenBalanceGt(_,_,_)As_",
    "nleffectWhen_TokenBalanceLt(_,_,_)As_", "nleffectWhen_Write_:=_", "nleffectWhen__",
    "nleffectWhen___As_", "nleffectWhen___To_", "nleffectWrite_:=_", "nleffectWrite_:=__1",
    "nleffectWrite_[_]:=_", "nleffectWrite_[_][_]:=_", "nleffectWrite_[_][_]:=__1", "nleffect_",
    "nleffect__", "nleffect__As_", "nleffect__To_"]

private def coinStatements : List String := [
    "nleffectKnownCoin(_)As_", "nleffectMergeCoins(_,_)As_", "nleffectMintCoin(_,_,_)As_",
    "nleffectMintCoinTo(_,_,_,_)As_", "nleffectReceiveCoin(_,_)As_",
    "nleffectSendCoin(_,_,_)As(_,_)", "nleffect__"]

private structure Walk where
  category : Name
  file : Name
  function : Name
  default : String
  handled : Handled

private def walks : List Walk := [
  { category := `nlexpr, file := `Noctium.Frontend.Core, function := `expression
    default := "refused with a message"
    handled := .allBut [
      "infixSubtraction", "nlexprAssert(_,_)", "nlexprAssertThenAssertUnit_(_)",
      "nlexprAssumeFreshOpening(_)", "nlexprCallCommitment(_,_,[_],[_])",
      "nlexprCast(Payload_,_)", "nlexprDecode(_,_)", "nlexprDefault(Payload_)",
      "nlexprDeserialize(Payload_,_)", "nlexprDo_Return_End", "nlexprEither(_,_,_)",
      "nlexprElementAt(_,_)", "nlexprEncode(_,_)", "nlexprEnumMember(_,_)",
      "nlexprEnumTag(_)", "nlexprField(_,_)", "nlexprFold(_,[_],Fun_=>_)",
      "nlexprHashToCurveValue(_)", "nlexprIf_Then_Else_", "nlexprMap([_],Fun_=>_)",
      "nlexprNone(Payload_)", "nlexprNone(_)", "nlexprNone(_)_1",
      "nlexprPublicAddressContract(_)", "nlexprPublicAddressUser(_)",
      "nlexprRecord(Payload_,{_})", "nlexprRight(Payload_,_)", "nlexprSome(_)",
      "nlexprTuple(_)", "nlexprVector(Payload_,[_])", "nlexprWitness_(_)",
      "ordinaryTupleProjectionSyntax", "readableEitherLeft", "readablePackBytes",
      "readableSequenceSlice", "readableVector", "solidityEquality"] },
  { category := `nlexpr, file := `Noctium.Frontend.Core, function := `leafTrace
    default := "an undetermined leaf"
    handled := .allBut [
      "infixSubtraction", "nlexprAssertThenAssertUnit_(_)", "nlexprCast(Payload_,_)",
      "nlexprDecode(_,_)", "nlexprDefault(Payload_)", "nlexprDeserialize(Payload_,_)",
      "nlexprDo_Return_End", "nlexprEither(_,_,_)", "nlexprElementAt(_,_)",
      "nlexprEncode(_,_)", "nlexprEnumMember(_,_)", "nlexprEnumTag(_)", "nlexprField(_,_)",
      "nlexprFold(_,[_],Fun_=>_)", "nlexprHashToCurveValue(_)", "nlexprIf_Then_Else_",
      "nlexprMap([_],Fun_=>_)", "nlexprNone(Payload_)", "nlexprNone(_)", "nlexprNone(_)_1",
      "nlexprPublicAddressContract(_)", "nlexprPublicAddressUser(_)",
      "nlexprRecord(Payload_,{_})", "nlexprRight(Payload_,_)", "nlexprSome(_)",
      "nlexprTuple(_)", "nlexprVector(Payload_,[_])", "nlexprWitness_(_)",
      "readableEitherLeft", "readablePackBytes", "readableSequenceSlice", "readableVector",
      "solidityEquality"] },
  { category := `nlexpr, file := `Noctium.Frontend.Core, function := `hasPartialScalar
    default := "a total expression"
    handled := .allBut [
      "infixSubtraction", "nlexprAssert(_,_)", "nlexprAssertThenAssertUnit_(_)",
      "nlexprAssumeFreshOpening(_)", "nlexprBytes32(_)", "nlexprCallCommitment(_,_,[_],[_])",
      "nlexprCast(Payload_,_)", "nlexprCurve25519Base(_)", "nlexprCurve25519Identity()",
      "nlexprCurve25519Point(_,_)", "nlexprCurve25519Scalar(_)", "nlexprDecode(_,_)",
      "nlexprDefault(Payload_)", "nlexprDefault(_)", "nlexprDeserialize(Payload_,_)",
      "nlexprDo_Return_End", "nlexprEither(_,_,_)", "nlexprElementAt(_,_)",
      "nlexprEncode(_,_)", "nlexprEnumMember(_,_)", "nlexprEnumTag(_)", "nlexprFalse",
      "nlexprField(_,_)", "nlexprFold(_,[_],Fun_=>_)", "nlexprHashToCurveValue(_)",
      "nlexprIf_Then_Else_", "nlexprMap([_],Fun_=>_)", "nlexprNativeToken()",
      "nlexprNone(Payload_)", "nlexprNone(_)", "nlexprNone(_)_1",
      "nlexprPublicAddressContract(_)", "nlexprPublicAddressUser(_)",
      "nlexprRecord(Payload_,{_})", "nlexprRight(Payload_,_)", "nlexprSecp256k1Base(_)",
      "nlexprSecp256k1Identity()", "nlexprSecp256k1Point(_,_)", "nlexprSecp256k1Scalar(_)",
      "nlexprSecp256r1Base(_)", "nlexprSecp256r1Identity()", "nlexprSecp256r1Point(_,_)",
      "nlexprSecp256r1Scalar(_)", "nlexprShieldedBurnKey()", "nlexprSome(_)", "nlexprTrue",
      "nlexprTuple(_)", "nlexprUint(_)", "nlexprVector(Payload_,[_])", "nlexprWitness_(_)",
      "nlexpr_", "nlexpr__1", "ordinaryTupleProjectionSyntax", "readableEitherLeft",
      "readablePackBytes", "readableSequenceSlice", "readableVector", "solidityEquality"] },
  { category := `nlexpr, file := `Noctium.Authoring, function := `renderExpr
    default := "an unnamed form in a message"
    handled := .allBut [
      "infixSubtraction", "nlexprAssumeFreshOpening(_)", "nlexprCallCommitment(_,_,[_],[_])",
      "nlexprCallCommitment(_,_,_,[_],[_])", "nlexprCallCommitment(_,_,_,_,[_],[_])",
      "nlexprCopyValue(_)", "nlexprInv(_)", "nlexprPublicAddressContract(_)",
      "nlexprPublicAddressUser(_)", "nlexprShieldedBurnKey()",
      "nlexprShieldedIndexedNonce(_,_)", "nlexprShieldedOutputNonce(_)",
      "nlexprTransientHashFab(_,_,[_])", "ordinaryTupleProjectionSyntax", "solidityEquality"] },
  { category := `nlexpr, file := `Noctium.Authoring, function := `lowerExpr
    default := "refused with a message"
    handled := .allBut [
      "infixSubtraction", "nlexprAssumeFreshOpening(_)", "nlexprCallCommitment(_,_,[_],[_])",
      "nlexprCallCommitment(_,_,_,[_],[_])", "nlexprCallCommitment(_,_,_,_,[_],[_])",
      "nlexprCopyValue(_)", "nlexprHashToCurveFab(_,_,[_])", "nlexprInv(_)",
      "nlexprKeccak256Fab(_,_,[_])", "nlexprPersistentCommitFab(_,_,_,[_])",
      "nlexprPersistentHashFab(_,_,[_])", "nlexprPublicAddressContract(_)",
      "nlexprPublicAddressUser(_)", "nlexprSha512Fab(_,_,[_])", "nlexprShieldedBurnKey()",
      "nlexprShieldedIndexedNonce(_,_)", "nlexprShieldedOutputNonce(_)",
      "nlexprTransientCommitFab(_,_,_,[_])", "nlexprTransientHashFab(_,_,[_])",
      "ordinaryTupleProjectionSyntax", "solidityEquality"] },
  { category := `nlexpr, file := `Noctium.Frontend.Core, function := `circuitSourceExpression
    default := "handed to `expression`, or refused if it uses a nominal UInt"
    handled := .only [
      "nlexprAdd(_,_)", "nlexprAssert(_,_,_)", "nlexprCast(_,_)", "nlexprCopyValue(_)",
      "nlexprDefault(_)", "nlexprDeserialize(_,_)", "nlexprDisclose(_)", "nlexprEq(_,_)",
      "nlexprLet_:=_In_", "nlexprMul(_,_)", "nlexprSelect(_,_,_)", "nlexprSerialize(_,_)",
      "nlexprSub(_,_)", "nlexpr_", "nlexpr__1", "nlexpr___"] },
  { category := `nlexpr, file := `Noctium.Frontend.Core, function := `circuitFieldExpression
    default := "handed to `circuitSourceExpression`, or refused if it uses a nominal Field"
    handled := .only [
      "nlexprAdd(_,_)", "nlexprCast(_,_)", "nlexprCopyValue(_)", "nlexprDeserialize(_,_)",
      "nlexprDisclose(_)", "nlexprEq(_,_)", "nlexprLet_:=_In_", "nlexprMul(_,_)",
      "nlexprSelect(_,_,_)", "nlexprSerialize(_,_)", "nlexprSub(_,_)", "nlexpr_", "nlexpr__1"] },
  { category := `nleffect, file := `Noctium.Frontend.Core, function := `elaborateEntryEffect
    default := "handed to `elaborateEffect`"
    handled := .only coinStatements },
  { category := `nleffect, file := `Noctium.Frontend.Core, function := `elaborateEffect
    default := "refused with a message"
    handled := .allBut coinStatements },
  { category := `nleffect, file := `Noctium.Frontend.Core, function := `keepsCoinType
    default := "a statement that a Coin state refuses"
    handled := .only [
      "nleffectMember_As_", "nleffectMember_As__1", "nleffectMember_[_]As_",
      "nleffectMember_[_][_]As_", "nleffectPopFront_", "nleffectRemove_", "nleffectRemove_[_]",
      "nleffectRemove_[_][_]", "nleffectRemove__1", "nleffectReset_", "nleffectWhen_Member_As_",
      "nleffectWhen_Member_As__1", "nleffectWhen_Member_[_]As_",
      "nleffectWhen_Member_[_][_]As_", "nleffectWhen_PopFront_", "nleffectWhen_Remove_",
      "nleffectWhen_Remove_[_]", "nleffectWhen_Remove_[_][_]", "nleffectWhen_Remove__1",
      "nleffectWhen_Reset_", "nleffectWhen___As_", "nleffect__As_"] },
  { category := `nleffect, file := `Noctium.Frontend.Core
    function := `hasOnlyCheckedNominalFieldPosition
    default := "a statement that does not check a nominal Field"
    handled := .only [
      "nleffectAssertMissing(_[_]),_", "nleffectInsertDefault_", "nleffectInsert_",
      "nleffectInsert_:=__1", "nleffectInsert_[_]", "nleffectInsert_[_]:=EmptyMap",
      "nleffectInsert_[_]:=_", "nleffectInsert_[_]:=__1", "nleffectInsert_[_]:=__2",
      "nleffectInsert_[_]:=__3", "nleffectInsert_[_][_]", "nleffectInsert_[_][_]:=__1",
      "nleffectInsert_[_][_]:=__2", "nleffectInsert_[_][_]:=__3", "nleffectMember_As_",
      "nleffectMember_[_]As_", "nleffectMember_[_][_]As_", "nleffectPushFront_:=_",
      "nleffectRead_As_", "nleffectRead_[_]As_", "nleffectRemove_", "nleffectRemove_[_]",
      "nleffectRemove_[_][_]", "nleffectWhen_InsertDefault_", "nleffectWhen_Insert_",
      "nleffectWhen_Insert_:=__1", "nleffectWhen_Insert_[_]", "nleffectWhen_Insert_[_]:=_",
      "nleffectWhen_Insert_[_]:=__1", "nleffectWhen_Insert_[_]:=__2",
      "nleffectWhen_Insert_[_][_]", "nleffectWhen_Insert_[_][_]:=__1",
      "nleffectWhen_Member_As_", "nleffectWhen_Member_[_]As_", "nleffectWhen_Member_[_][_]As_",
      "nleffectWhen_PushFront_:=_", "nleffectWhen_Read_As_", "nleffectWhen_Read_[_]As_",
      "nleffectWhen_Remove_", "nleffectWhen_Remove_[_]", "nleffectWhen_Remove_[_][_]",
      "nleffectWhen_Write_:=_", "nleffectWrite_:=_", "nleffectWrite_:=__1",
      "nleffectWrite_[_]:=_", "nleffectWrite_[_][_]:=_", "nleffectWrite_[_][_]:=__1"] }]

private def knownForms (category : Name) : List String :=
  if category == `nlexpr then expressionForms else effectForms

private def Walk.left (walk : Walk) : List String :=
  match walk.handled with
  | .allBut left => left
  | .only named => (knownForms walk.category).filter (!named.contains ·)

private def Walk.check (walk : Walk) (added : List String) : MetaM Unit := do
  let expected := (walk.left ++ added).mergeSort
  let found ← leftToDefault walk.category (inFile walk.file walk.function)
  unless found == expected do
    throwError "{walk.function} answers a form that it does not name with: {walk.default}. \
      Name these forms or list them: {found.filter (!expected.contains ·)}. \
      Take these off the list: {expected.filter (!found.contains ·)}."

private def checkKnown (category : Name) (added : List String) : MetaM Unit := do
  let found := (← parserForms category).map shortName
  let expected := knownForms category ++ added
  unless found.toList.mergeSort == expected.mergeSort do
    throwError "the parser knows other forms of {category}. \
      Decide for every walk what it does with these: {found.filter (!expected.contains ·)}. \
      Take these off the list: {expected.filter (!found.contains ·)}."

private def delegates (outer inner : Name) : MetaM Unit := do
  let core := inFile `Noctium.Frontend.Core
  let used := (← getConstInfo (core outer)).value!.getUsedConstants
  unless used.contains (core inner) do throwError "{outer} does not hand its other forms to {inner}"

run_meta do
  checkKnown `nlexpr []
  checkKnown `nleffect []
  walks.forM (·.check [])
  delegates `elaborateEntryEffect `elaborateCoinState
  delegates `elaborateCoinState `elaborateEffect

syntax "unhandledExpression(" nlexpr ")" : nlexpr
syntax "unhandledEffect(" nlexpr ")" : nleffect

private def unhandled (category : Name) : String :=
  if category == `nlexpr then "nlexprUnhandledExpression(_)" else "nleffectUnhandledEffect(_)"

run_meta do
  for category in [`nlexpr, `nleffect] do checkKnown category [unhandled category]
  walks.forM fun walk => walk.check [unhandled walk.category]
