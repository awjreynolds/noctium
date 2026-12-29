"""Faults for each part of the ZKIR lowering, read by lean-mutations.py."""

OPERATIONS = [
    ("Backend/Zkir/State", [
        ("a b", "b a", "emit (op.row «HERE» output)"),
        ("(op.name, [a, b]", "(\"\", [a, b]"),
        ("[a, b]", "[a]"),
    ]),
    ("Backend/Zkir/Scalars", [
        ("yes", "no", "emit (.select bit «HERE» no output)"),
    ]),
    ("Zkir/Row/Print", [
        ("\"cond_select\"", "\"select\""),
    ]),
    ("Backend/Zkir/Expression", [
        ("domain, a, b", "domain, b, a", "emit (.transientHash [fieldImmediate «HERE»] output)"),
        ("fieldImmediate domain, ", "", "let key : ExpressionKey := (\"transient_hash\", [«HERE»a, b], none)"),
        (", a, b]", ", a]", "let key : ExpressionKey := (\"transient_hash\", [fieldImmediate domain«HERE», none)"),
        ("fieldImmediate n", "fieldImmediate (n % 128)", "| .uint _ n => pure («HERE»)"),
        ("fieldImmediate domain, ", "", "emit (.transientHash [«HERE»a, b] output)"),
    ]),
    ("Backend/Zkir/Circuit", [
        ("value", "\"0x01\"", "emit (.assert «HERE»)"),
        ("values", "values.reverse", "emit (.impact (← lowerExpr guard) «HERE»)"),
    ]),
    ("Backend/Zkir/Ledger", [
        ("activity", "none", "emit (.input .publicLane «HERE» \"Scalar<BLS12-381>\" output)\n          constrainType ty output"),
        ("values.reverse", "values", "(scalarRead.name, {values := «HERE», packed := true}) :: state.byteAliases}"),
    ]),
]
BYTES = [
    ("Backend/Zkir/State", [
        ("% 256", "% 255"),
        ("/ 256", "/ 255"),
        ("byte / 16", "byte % 16"),
    ]),
    ("Backend/Zkir/Expression", [
        (".reverse", "", "pure value.values«HERE»[index]!"),
        ("length - 1 - index", "length - 1"),
        ("* 31", "* 30", "packBytes ((value.values.drop ((Noctium.bytesChunkCount length - 1 - index) «HERE»)).take 31)"),
        ("≥", ">", "if index «HERE» Noctium.bytesChunkCount length then"),
        ("!=", "<", "if value.values.length «HERE» Noctium.bytesChunkCount length then"),
        ("index ≥", "index + 1 ≥", "if «HERE» Noctium.bytesChunkCount length then"),
    ]),
]
