import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_uint_type Score := UInt 8
noctium_uint_type Level := UInt 8

noctium_witness_circuit releases where
  private value : Native
  private points : UInt 8
  assert eq(disclose(cast(Score, points)), cast(Score, 7)), "check failed: eq(disclose(cast(Score, points)), cast(Score, 7))"
  assert eq(disclose(cast(Level, points)), cast(Level, 7)), "check failed: eq(disclose(cast(Level, points)), cast(Level, 7))"
  output short : Bytes 34 := disclose(serialize(value, 34))
  output long : Bytes 36 := disclose(serialize(value, 36))
end

#guard releases.__observation.explicitReleases ==
  ["cast(Score, points)", "cast(Level, points)", "serialize(value, 34)", "serialize(value, 36)"]
#guard releases.__observation.authoredProves ==
  ["eq(disclose(cast(Score, points)), cast(Score, 7))",
    "eq(disclose(cast(Level, points)), cast(Level, 7))"]

noctium_witness_circuit decodes where
  private short : Bytes 34
  private first : Bytes 36
  private second : Bytes 36
  assert eq(deserialize(Native, short), 1), "check failed: eq(deserialize(Native, short), 1)"
  assert eq(deserialize(Native, first), 1), "check failed: eq(deserialize(Native, first), 1)"
  output one : Native := disclose(deserialize(Native, first))
  output two : Native := disclose(deserialize(Native, second))
  output sum : Native := disclose(add(deserialize(Native, second), 1))
  output field : Curve25519Base := disclose(deserialize(Curve25519Base, first))
  output scalar : Curve25519Scalar := disclose(deserialize(Curve25519Scalar, first))
end

#guard decodes.__observation.explicitReleases ==
  ["deserialize(Native, first)", "deserialize(Native, second)",
    "add(deserialize(Native, second), 1)", "deserialize(Curve25519Base, first)",
    "deserialize(Curve25519Scalar, first)"]
#guard decodes.__observation.authoredProves ==
  ["eq(deserialize(Native, short), 1)", "eq(deserialize(Native, first), 1)"]

noctium_witness_circuit nestedReports where
  private enabled : Bool
  private value : Native
  assert assert(disclose(enabled), "enabled", eq(disclose(value), disclose(value))), "value"
  output result : Native := disclose(add(disclose(value), 1))
end

#guard nestedReports.__observation.explicitReleases ==
  ["enabled", "value", "add(disclose(value), 1)"]
#guard nestedReports.__observation.authoredProves ==
  ["assert(disclose(enabled), eq(disclose(value), disclose(value)))", "disclose(enabled)"]

open Lean Elab Command

def unnamed_forms_are_refused : _root_.Bool :=
  disclosureReportError? ["value", "add(<unsupported-expression>, 1)"] ==
    some "the disclosure report has no name for a form in 'add(<unsupported-expression>, 1)'" &&
  disclosureReportError? ["value", "add(value, 1)"] == none

#guard unnamed_forms_are_refused

elab "#unknown_form " expr:nlexpr : command => do
  let report := collectExpressionMetadata {entryName := "unknown"} expr
  unless report.explicitReleases == ["first", "second", "third"] &&
      report.authoredProves == ["assert(disclose(second), ok)", "disclose(second)",
        "assert(disclose(third), disclose(hidden))", "disclose(third)"] do
    throwError "unexpected nested report: {report.toJson}"

#unknown_form copyValue(do
    let temp := disclose(first)
    assert assert(disclose(second), "second", ok), "check second"
    assert assert(disclose(third), "disclose(hidden)"), "check third"
    return cast(Native, disclose(first)) end)

namespace every_witness_form_has_a_report_name

elab "#report_form " expr:nlexpr : command => do
  let wrapped ← `(nlexpr| disclose($expr))
  let report := collectExpressionMetadata {entryName := "form"} wrapped
  let some name := report.explicitReleases.head? | throwError "missing release"
  if let some message := disclosureReportError? (report.explicitReleases ++ report.authoredProves) then
    throwError "{message}"
  let some source := expr.raw.reprint | throwError "missing report test source"
  if source.contains "disclose(flag)" then
    unless name.contains "disclose(flag)" && report.explicitReleases.contains "flag" &&
        report.authoredProves.contains "disclose(flag)" do
      throwError "missing nested release or assertion in {name}"

#report_form item
#report_form 1
#report_form true
#report_form false
#report_form left(Payload item, assert(disclose(flag), "flag", x))
#report_form right(Payload item, assert(disclose(flag), "flag", x))
#report_form either(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form some(assert(disclose(flag), "flag", x))
#report_form none(Native)
#report_form none(item)
#report_form none(Payload item)
#report_form default(Payload item)
#report_form default(Native)
#report_form record(Payload item, { item := assert(disclose(flag), "flag", x) })
#report_form tuple(assert(disclose(flag), "flag", x))
#report_form packBytes(assert(disclose(flag), "flag", x))
#report_form vector(assert(disclose(flag), "flag", x))
#report_form vector(Payload item, [assert(disclose(flag), "flag", x)])
#report_form uint(1)
#report_form map([assert(disclose(flag), "flag", x)], fun arg => assert(disclose(flag), "flag", x))
#report_form fold(assert(disclose(flag), "flag", x), [assert(disclose(flag), "flag", x)], fun arg => assert(disclose(flag), "flag", x))
#report_form let item := assert(disclose(flag), "flag", x) in assert(disclose(flag), "flag", x)
#report_form do let temp := assert(disclose(flag), "flag", x) assert flag, "flag" return assert(disclose(flag), "flag", x) end
#report_form assert(assert(disclose(flag), "flag", x), "message", assert(disclose(flag), "flag", x))
#report_form assert(assert(disclose(flag), "flag", x), "message")
#report_form cast(Payload item, assert(disclose(flag), "flag", x))
#report_form cast(Native, assert(disclose(flag), "flag", x))
#report_form disclose(assert(disclose(flag), "flag", x))
#report_form add(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form sub(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form mul(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form assert(disclose(flag), "flag", x) < assert(disclose(flag), "flag", x)
#report_form eq(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form boolAnd(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form boolOr(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form andThen(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form orElse(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form boolXor(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form boolNot(assert(disclose(flag), "flag", x))
#report_form ite(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form if assert(disclose(flag), "flag", x) then assert(disclose(flag), "flag", x) else assert(disclose(flag), "flag", x)
#report_form select(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form poseidon2(1, assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form secp256k1Base(1)
#report_form secp256k1Scalar(1)
#report_form secp256k1Point(1, 1)
#report_form secp256k1Identity()
#report_form secp256r1Base(1)
#report_form secp256r1Scalar(1)
#report_form secp256r1Point(1, 1)
#report_form secp256r1Identity()
#report_form curve25519Base(1)
#report_form curve25519Scalar(1)
#report_form curve25519Point(1, 1)
#report_form curve25519Identity()
#report_form nativeToken()
#report_form tokenType(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form bytes32("message")
#report_form bytes(1, "message")
#report_form byteAt(assert(disclose(flag), "flag", x), 1)
#report_form persistentHash32(assert(disclose(flag), "flag", x))
#report_form persistentHashVector32([assert(disclose(flag), "flag", x)])
#report_form persistentHashNative(assert(disclose(flag), "flag", x))
#report_form persistentHashNativeVector([assert(disclose(flag), "flag", x)])
#report_form transientHashNativeVector([assert(disclose(flag), "flag", x)])
#report_form transientHashValue(assert(disclose(flag), "flag", x))
#report_form hashToCurveValue(assert(disclose(flag), "flag", x))
#report_form persistentHashPoint(assert(disclose(flag), "flag", x))
#report_form sha256(assert(disclose(flag), "flag", x))
#report_form sha512(assert(disclose(flag), "flag", x))
#report_form keccak256(assert(disclose(flag), "flag", x))
#report_form reverseBytes32(assert(disclose(flag), "flag", x))
#report_form reverseBytes(assert(disclose(flag), "flag", x))
#report_form sliceBytes(assert(disclose(flag), "flag", x), 1, 1)
#report_form slice(assert(disclose(flag), "flag", x), 1, 1)
#report_form concatBytes(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form degradeToNative(assert(disclose(flag), "flag", x))
#report_form upgradeFromNative(assert(disclose(flag), "flag", x))
#report_form toBytes32(assert(disclose(flag), "flag", x))
#report_form serialize(assert(disclose(flag), "flag", x), 1)
#report_form toBytes(assert(disclose(flag), "flag", x), 1)
#report_form deserialize(Native, assert(disclose(flag), "flag", x))
#report_form deserialize(Payload item, assert(disclose(flag), "flag", x))
#report_form fromBytes(Native, assert(disclose(flag), "flag", x))
#report_form reduceBytes(Native, assert(disclose(flag), "flag", x))
#report_form encode(item, assert(disclose(flag), "flag", x))
#report_form decode(item, assert(disclose(flag), "flag", x))
#report_form field(assert(disclose(flag), "flag", x), item)
#report_form elementAt(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form enumTag(assert(disclose(flag), "flag", x))
#report_form enumMember(item, item)
#report_form reduceToJubjubScalar(assert(disclose(flag), "flag", x))
#report_form jubjubScalarToNative(assert(disclose(flag), "flag", x))
#report_form jubjubMulGenerator(assert(disclose(flag), "flag", x))
#report_form jubjubMul(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form jubjubAdd(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form jubjubNeg(assert(disclose(flag), "flag", x))
#report_form jubjubX(assert(disclose(flag), "flag", x))
#report_form jubjubY(assert(disclose(flag), "flag", x))
#report_form jubjubFromCoordinates(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form hashToCurve([assert(disclose(flag), "flag", x)])
#report_form foreignNeg(assert(disclose(flag), "flag", x))
#report_form foreignInv(assert(disclose(flag), "flag", x))
#report_form curveMulGenerator(assert(disclose(flag), "flag", x))
#report_form curveX(assert(disclose(flag), "flag", x))
#report_form curveY(assert(disclose(flag), "flag", x))
#report_form secp256k1EthereumAddress(assert(disclose(flag), "flag", x))
#report_form secp256k1EcdsaVerify(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form secp256r1EcdsaVerify(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form jubjubSchnorrVerify([assert(disclose(flag), "flag", x)], assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form ed25519Verify(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form foreignAdd(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form foreignSub(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form foreignMul(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form curveMul(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form curveFromCoordinates(assert(disclose(flag), "flag", x), assert(disclose(flag), "flag", x))
#report_form foreignToBytes(assert(disclose(flag), "flag", x))
#report_form item(assert(disclose(flag), "flag", x))
#report_form invoke(item, [assert(disclose(flag), "flag", x)])
#report_form witness item(assert(disclose(flag), "flag", x))
end every_witness_form_has_a_report_name
