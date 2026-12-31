import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def definition(file, name):
    source = (ROOT / file).read_text()
    body = source.split("def " + name + " ", 1)[1]
    return re.split(r"\n(?=\S)", body, maxsplit=1)[0]


def branches(body):
    return set(re.findall(r"\| \.(\w+)", body))


LOCATE = definition("proofs/ConfidentialTokenNativeLocate.lean", "locate")
EXPRESSIONS = set(re.findall(r"^    \| \w+, \.(\w+)", LOCATE, re.M))
EFFECTS = branches(definition("proofs/EffectCallCompile.lean", "compileEffect"))
SUPPORTED = branches(definition("proofs/EffectCallWalk.lean", "supported"))
if SUPPORTED != EFFECTS:
    raise ValueError(f"Review compileEffect and supported: {SUPPORTED ^ EFFECTS}")
EFFECTS |= branches(definition("proofs/EffectCallGather.lean", "compileGather"))
CONTEXT = branches(definition("proofs/EffectCallCompile.lean", "contextual"))
SHAPES = definition("proofs/EffectCallValues.lean", "shapeOf")
ENCODINGS = definition("proofs/EffectCallValues.lean", "encodeValue")
PAYLOAD = definition("proofs/EffectCallPieces.lean", "locatePayload")
HASHES = "Noctium/Frontend/Surface/Hashes.lean"
READ_HASHES = definition(HASHES, "readHashes")
LOWER_HASH = definition("Noctium/Frontend/Core/Expression/Hashes.lean", "lowerHash")

LOWERED = set("""
groupedExpression Do_Return_End Map([_],Fun_=>_) Fold(_,[_],Fun_=>_) AssertThenAssertUnit_(_) Cast(Payload_,_)
Encode(_,_) Decode(_,_) Deserialize(Payload_,_) Default(Payload_) Record(Payload_,{_}) Tuple(_)
readablePackBytes readableVector Vector(Payload_,[_]) Some(_) None(Payload_) None(_) None(_)_1
Either(_,_,_) readableEitherLeft Right(Payload_,_) Field(_,_) ElementAt(_,_) readableSequenceSlice
EnumTag(_) EnumMember(_,_) ordinaryTupleProjectionSyntax Default(_) AndThen(_,_) OrElse(_,_)
Ite(_,_,_) If_Then_Else_ Assert(_,_) PersistentHashPoint(_)
""".split())
EXPRESSION_NAMES = {
    "_": "ref", "__1": "native", "True": "bool", "False": "bool", "Bytes32": "bytes32Literal",
    "Let_:=_In_": "letE", "infixSubtraction": "usub", "infixEquality": "eq",
    "infixInequality": "eq", "Assert": "assertE", "DegradeToNative": "bytesField",
    "ReduceToJubjubScalar": "jubjubScalarFromNative", "JubjubX": "jubjubCoordinate",
    "JubjubY": "jubjubCoordinate",
}
EFFECT_NAMES = {
    "ReadSelf": "readContractAddress", "BlockTime": "blockTimeCompare", "Read": "readCell readMap readPath counterRead readRecordMap readRecordMapComposite readCompositePath",
    "Member": "memberPath readMember memberRecordMap memberRecordSet", "CounterLessThan": "counterLessThan", "Assert": "require",
    "Increment": "counterAdjust", "Decrement": "counterAdjust", "Reset": "counterReset listReset",
    "Write": "writeCell writePath writeMap writeCompositePath", "PushFront": "listPushFront", "PopFront": "listPopFront",
    "Remove": "removePath removeRecordMap removeRecordSet", "__To_": "counterBound", "__As_": "mapSize mapIsEmpty listLength listHead",
    "Insert_[_]:=EmptyMap": "emptyMapPath", "Insert": "insertPath setInsert setInsertRecord writeRecordMap writeRecordMapComposite",
}
OUTSIDE = set("""
commandNoctium_require_source_api_ commandNoctium_require_target_ migrationCommand interfaceCommand
implementsCommand noctiumPrivateStateCommand noctiumWitnessDeclarationCommand nlstatementLet_:=Call_(_)
nlstatementLet_:=Call_({_}) nlstatement__(_) nlstatement__({_})
noctium_witness_statementReadPrivate_As_ noctium_witness_statementWitness_(_)
noctium_witness_statementStage_:=_ nlstateTree_:_=>_=>_=>__1
""".split())


def require(condition, reason):
    if not condition:
        raise ValueError(f"Review whole-call coverage for {reason}")


def check_mapping(supported, contextual):
    effects = {name for names in EFFECT_NAMES.values() for name in names.split()} | {"emitEvent"}
    require(effects == supported, effects ^ supported)
    require(contextual == {"blockTimeCompare", "readContractAddress"}, "call context")


check_mapping(EFFECTS, CONTEXT)


def event_status(width):
    require("emitEvent" in EFFECTS and "n = 32 then locateCell" in PAYLOAD
            and "n = 0 ∧ emptyLiteral" in PAYLOAD and "else none" in PAYLOAD, "events")
    return "Rule" if width in (0, 32) else "No"


def expression_status(form):
    if form in ("NativeToken()", "TokenType(_,_)"):
        native = form == "NativeToken()"
        name = "nativeToken" if native else "tokenType"
        syntax = "nativeToken()" if native else "tokenType($domain, $address)"
        parsed = ".nativeToken" if native else "(.tokenType (read domain) (read address))"
        args = "" if native else " domain address"
        sources = "" if native else " domain.source address.source"
        expansion = 'bytes32("")' if native else 'persistentHashVector32([bytes32("midnight:derive_token"), $domain, $address])'
        rule = "bytes32Literal" if native else "persistentHashVector32"
        parsed_rows = [line for line in READ_HASHES.splitlines() if f"nlexpr| {name}(" in line]
        lowered_rows = [line for line in LOWER_HASH.splitlines() if line.startswith(f"    | .{name} ")]
        require(parsed_rows == [f"  | `(nlexpr| {syntax}) => some {parsed}"], form)
        require(lowered_rows == [f"    | .{name}{args} => do raw <$> lower (readTree (← {name}Source{sources}))"], form)
        body = definition(HASHES, name + "Source").partition(":=")[2].strip()
        require(body == f"`(nlexpr| {expansion})" and rule in EXPRESSIONS, form)
        return "After"
    if form in LOWERED:
        return "After"
    name = form.split("(")[0]
    constructor = EXPRESSION_NAMES.get(name, name[:1].lower() + name[1:])
    if form == "Add(_,_)":
        require({"add", "uadd"} <= EXPRESSIONS, form)
    return "Rule" if constructor in EXPRESSIONS else "No"


def effect_status(form):
    form = form.removeprefix("When_")
    if form.endswith("@isFull"):
        require(".merkleTree .. => none" in SHAPES and "merkleTreeIsFull" not in EFFECTS, form)
        return "No"
    if form.startswith(("InsertDefault", "HeadOrDefault")) or form in ("_", "Insert_:=__2"):
        return "After"
    if "KeepingNumber" in form or form == "Insert_[_][_][_]:=_" or form.startswith(
            ("InsertHash", "InsertField", "InsertLeaf", "ResetHistory", "ReadCaller")):
        return "No"
    if form == "AssertMissing(_[_]),_":
        absent = definition("proofs/EffectCallWalk.lean", "compileNext")
        return "Rule" if "(.requireAbsent name _ key, none) => compileAbsent" in absent else "No"
    for prefix, constructors in EFFECT_NAMES.items():
        if form.startswith(prefix):
            mapped = set(constructors.split())
            require(mapped <= EFFECTS, form)
            return "Context" if mapped <= CONTEXT else "Rule"
    return "No"


def classify(category, kind):
    if category == "nlorder" or kind == "nlexpr___":
        require({"ult", "eq", "bool"} <= EXPRESSIONS, kind)
        return "Rule" if kind in {"nlorder<", "nlorder>"} else "After"
    if kind == "nlexprBoolNot(_)":
        require({"boolXor", "bool"} <= EXPRESSIONS, kind)
        return "After"
    if kind.startswith("nlstateConstructor") or kind in OUTSIDE:
        return "No"
    if category.startswith(("nlconstructor", "nlinterface", "nlmerkle")) or category in {
            "nlmigrationcell", "nlcallvalue", "nlcoinrecipient", "noctium_private_field"}:
        return "No"
    if category == "nlexpr":
        return expression_status(kind.removeprefix(category))
    if category == "nleffect":
        return effect_status(kind.removeprefix(category))
    if category == "nlupdate":
        if "EmitEvent" in kind:
            return event_status(32 if "," in kind else 0)
        return "No"
    if category == "nltype":
        ty = kind.removeprefix(category)
        if ty in {"Native", "Bool", "UInt_", "UIntRange_", "Bytes32"}:
            constructor = {"UInt_": "uint", "UIntRange_": "uint", "Bytes32": "bytes 32"}.get(ty, ty.lower())
            return "Rule" if f"| .{constructor}," in ENCODINGS or f"| .{constructor} " in ENCODINGS else "No"
        if ty.startswith(("Opaque", "Secp", "Curve25519")):
            return "No"
    if category == "nlstate" and ("MerkleTree" in kind or "NumberedSet" in kind):
        require(".numberedSet .. | .merkleTree .. => none" in SHAPES, kind)
        return "No"
    if kind == "nlcstmtAssert_,_":
        return "Rule" if "assertE" in EXPRESSIONS else "No"
    return "After"
