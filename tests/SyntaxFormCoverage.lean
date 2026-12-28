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

private def leftToDefault (category walk : Name) : MetaM (List String) := do
  let named ← namedForms walk
  let forms ← parserForms category
  unless forms.any named.contains do throwError "{walk} names no form of {category}"
  return ((forms.filter (!named.contains ·)).map fun form =>
    (form.replacePrefix `Noctium .anonymous).toString (escape := Bool.false)).toList.mergeSort

private def inFile (file walk : Name) : Name :=
  Name.num (`_private ++ file) 0 ++ `Noctium ++ walk

structure Walk where
  category : Name
  file : Name
  function : Name
  default : String
  left : List String

private def walks : List Walk := [
  { category := `nlexpr, file := `Noctium.Frontend.Core, function := `expression
    default := "refused with a message"
    left := [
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
    left := [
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
    left := [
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
    left := [
      "infixSubtraction", "nlexprAssumeFreshOpening(_)", "nlexprCallCommitment(_,_,[_],[_])",
      "nlexprCallCommitment(_,_,_,[_],[_])", "nlexprCallCommitment(_,_,_,_,[_],[_])",
      "nlexprCopyValue(_)", "nlexprInv(_)", "nlexprPublicAddressContract(_)",
      "nlexprPublicAddressUser(_)", "nlexprShieldedBurnKey()",
      "nlexprShieldedIndexedNonce(_,_)", "nlexprShieldedOutputNonce(_)",
      "nlexprTransientHashFab(_,_,[_])", "ordinaryTupleProjectionSyntax", "solidityEquality"] },
  { category := `nlexpr, file := `Noctium.Authoring, function := `lowerExpr
    default := "refused with a message"
    left := [
      "infixSubtraction", "nlexprAssumeFreshOpening(_)", "nlexprCallCommitment(_,_,[_],[_])",
      "nlexprCallCommitment(_,_,_,[_],[_])", "nlexprCallCommitment(_,_,_,_,[_],[_])",
      "nlexprCopyValue(_)", "nlexprHashToCurveFab(_,_,[_])", "nlexprInv(_)",
      "nlexprKeccak256Fab(_,_,[_])", "nlexprPersistentCommitFab(_,_,_,[_])",
      "nlexprPersistentHashFab(_,_,[_])", "nlexprPublicAddressContract(_)",
      "nlexprPublicAddressUser(_)", "nlexprSha512Fab(_,_,[_])", "nlexprShieldedBurnKey()",
      "nlexprShieldedIndexedNonce(_,_)", "nlexprShieldedOutputNonce(_)",
      "nlexprTransientCommitFab(_,_,_,[_])", "nlexprTransientHashFab(_,_,[_])",
      "ordinaryTupleProjectionSyntax", "solidityEquality"] },
  { category := `nleffect, file := `Noctium.Frontend.Core, function := `elaborateEffect
    default := "refused with a message"
    left := [
      "nleffectKnownCoin(_)As_", "nleffectMergeCoins(_,_)As_", "nleffectMintCoin(_,_,_)As_",
      "nleffectMintCoinTo(_,_,_,_)As_", "nleffectReceiveCoin(_,_)As_",
      "nleffectSendCoin(_,_,_)As(_,_)", "nleffect__"] }]

private def Walk.check (walk : Walk) (added : List String) : MetaM Unit := do
  let expected := (walk.left ++ added).mergeSort
  let found ← leftToDefault walk.category (inFile walk.file walk.function)
  unless found == expected do
    throwError "{walk.function} answers a form that it does not name with: {walk.default}. \
      Name these forms or list them: {found.filter (!expected.contains ·)}. \
      Take these off the list: {expected.filter (!found.contains ·)}."

run_meta walks.forM (·.check [])

syntax "unhandledExpression(" nlexpr ")" : nlexpr
syntax "unhandledEffect(" nlexpr ")" : nleffect

run_meta walks.forM fun walk =>
  walk.check [if walk.category == `nlexpr then "nlexprUnhandledExpression(_)"
    else "nleffectUnhandledEffect(_)"]
