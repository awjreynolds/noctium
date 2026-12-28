"""Faults for each part of the ZKIR lowering, read by lean-mutations.py."""

OPERATIONS = [
    ("State", [
        ("(\"a\", toJson a), (\"b\", toJson b)", "(\"a\", toJson b), (\"b\", toJson a)", "emit op [«HERE», (\"output\", toJson output)]"),
        ("(op, [a, b]", "(\"\", [a, b]"),
        ("[a, b]", "[a]"),
    ]),
    ("Scalars", [
        ("toJson yes", "toJson no", "emit \"cond_select\" [(\"bit\", toJson bit), (\"a\", «HERE»),"),
        ("\"cond_select\"", "\"select\"", "emit «HERE» [(\"bit\", toJson bit), (\"a\", toJson yes),"),
    ]),
    ("Expression", [
        ("domain, a, b", "domain, b, a", "emit \"transient_hash\" [(\"inputs\", toJson [fieldImmediate «HERE»]),"),
        ("fieldImmediate domain, ", "", "let key : ExpressionKey := (\"transient_hash\", [«HERE»a, b], none)"),
        (", a, b]", ", a]", "let key : ExpressionKey := (\"transient_hash\", [fieldImmediate domain«HERE», none)"),
        ("fieldImmediate n", "fieldImmediate (n % 128)", "| .uint _ n => pure («HERE»)"),
        ("fieldImmediate domain, ", "", "emit \"transient_hash\" [(\"inputs\", toJson [«HERE»a, b]),"),
    ]),
    ("Circuit", [
        ("toJson value", "toJson (\"0x01\" : String)", "emit \"assert\" [(\"cond\", «HERE»)]"),
        ("toJson values", "toJson values.reverse", "emit \"impact\" [(\"guard\", toJson (← lowerExpr guard)), (\"inputs\", «HERE»)]"),
    ]),
    ("Ledger", [
        ("activityJson", "Json.null", "(\"guard\", «HERE»),\n            (\"type\", nativeType), (\"output\", toJson output)]\n          constrainType ty output"),
        ("values.reverse", "values", "(scalarRead.name, {values := «HERE», packed := true}) :: state.byteAliases}"),
    ]),
]
BYTES = [
    ("State", [
        ("% 256", "% 255"),
        ("/ 256", "/ 255"),
        ("byte / 16", "byte % 16"),
    ]),
    ("Expression", [
        (".reverse", "", "pure value.values«HERE»[index]!"),
        ("length - 1 - index", "length - 1"),
        ("* 31", "* 30", "packBytes ((value.values.drop ((Noctium.bytesChunkCount length - 1 - index) «HERE»)).take 31)"),
        ("≥", ">", "if index «HERE» Noctium.bytesChunkCount length then"),
        ("!=", "<", "if value.values.length «HERE» Noctium.bytesChunkCount length then"),
        ("index ≥", "index + 1 ≥", "if «HERE» Noctium.bytesChunkCount length then"),
    ]),
]
