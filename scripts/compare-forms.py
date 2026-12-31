#!/usr/bin/env python3
"""Compare every expression form with right and wrong operands, in both front ends.

The forms come from the grammar in the Lean sources. Each case is compared by its messages with
their positions, its address traces and its output files. Run after lake build noctium.

python3 scripts/compare-forms.py
python3 scripts/compare-forms.py --record build/before.json
python3 scripts/compare-forms.py --against build/before.json
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / "tests/compiler-core/forms.json"
PRELUDE = Path("tests/compiler-core/FormCases.lean")
WORK = Path("build/experiments/forms")
FRONTENDS = ("core", "authored")
GENERATOR = {
    "secp256k1Point(": (
        "55066263022277343669578718895168534326250603453777594175500187360389116729240, "
        "32670510020758816978083085130507043184471273380659243275938904335757337482424"
    ),
    "secp256r1Point(": (
        "48439561293906451759052585252797914202762949526041747995844080717082404635286, "
        "36134250956749795798585127919587881956611106672985015071877198253568414405109"
    ),
    "curve25519Point(": (
        "15112221349535400772501151409588531511454012693041857206046113283949847762202, "
        "46316835694926478169428394003475163141307993866256225615783033603165251855960"
    ),
}
TYPES = {
    "flag": "Bool", "number": "Native", "small": "UInt 8", "wide": "UInt 64",
    "digest": "Bytes32", "short": "Bytes 4", "two": "Bytes 2", "blob": "OpaqueBytes",
    "text": "OpaqueString", "js": "JubjubScalar", "jp": "JubjubPoint",
    "kb": "Secp256k1Base", "ks": "Secp256k1Scalar", "kp": "Secp256k1Point",
    "rb": "Secp256r1Base", "rs": "Secp256r1Scalar", "rp": "Secp256r1Point",
    "eb": "Curve25519Base", "es": "Curve25519Scalar", "ep": "Curve25519Point",
    "score": "FormCases.Score", "level": "FormCases.Level", "amount": "FormCases.Amount",
}
TWINS = {
    "jn": "JubjubPoint", "kt": "Secp256k1Scalar", "rt": "Secp256r1Scalar", "en": "Curve25519Point",
}
ONLY = {
    "core": {"phase": "FormCases.Phase", "trio": "[Native, Bool, UInt 8]"},
    "authored": {
        "pair": "Payload pairWire", "status": "Payload statusWire", "other": "Payload otherWire",
        "flags": "Payload flagsWire", "either": "Payload eitherWire",
    },
}
CASTS = [
    "cast(UInt 8, score)", "cast(FormCases.Score, small)", "cast(FormCases.Score, 1)",
    "cast(UInt 8, cast(FormCases.Score, small))", "cast(Native, amount)",
    "cast(FormCases.Amount, number)", "cast(Native, cast(FormCases.Amount, number))",
    "cast(Native, score)", "serialize(score, 3)",
]
VALUES = {
    "core": [*TYPES, "phase", "1", "shieldedBurnKey()", "missing", 'assert(flag, "held", small)',
             'assert(flag, "held", digest)', 'assert(flag, "held", flag)', "small - small",
             "byteAt(shieldedBurnKey(), 0)", "serialize(shieldedBurnKey(), 34)",
             "toBytes32(byteAt(shieldedBurnKey(), 0))",
             "deserialize(Curve25519Base, serialize(shieldedBurnKey(), 34))", *CASTS],
    "authored": [*TYPES, *ONLY["authored"], "1", "missing", "witness FormCases.lookup(number)",
                 "tuple(small, flag)", "tuple(wide, flag)", "default(Unit)", "tuple(score, flag)",
                 "vector(small, small)", "some(small)", "some(score)", "tuple(pair, status)",
                 "elementAt(flags, small)", "default(Payload pairWire)"],
}
BESIDE = ("number", "small", "1")
SPREADS = ["..flags, flag", "flag, ..flags", "..tuple(small, flag), digest", "..two, small", "..digest",
           "..pair", "..small", "small, ..short, small", "..tuple(score, flag), score", "..default(Unit)",
           "small, ..vector(small, wide)", "..some(small)", "1, number", "number, 1", "small, 1, number",
           "some(1), some(number)", "some(number), some(1)"]
NEAR = [("cast(UInt 8, score)", "small"), ("cast(FormCases.Score, small)", "score"),
        ("cast(FormCases.Score, small)", "level"), ("cast(Native, amount)", "number"),
        ("cast(FormCases.Amount, number)", "amount"), ("cast(FormCases.Amount, number)", "score"),
        ("cast(UInt 8, score)", "score"), ("cast(Native, amount)", "amount"), ("score", "amount"),
        ("cast(FormCases.Score, small)", "cast(FormCases.Amount, number)"),
        ("shieldedBurnKey()", "digest"), ('assert(flag, "held", digest)', "digest"),
        ('assert(flag, "held", flag)', "flag"), ("small", "wide"), ("score", "level"), ("score", "small"), ("amount", "number"),
        ("digest", "short"), ("kp", "rp"), ("ks", "es"), ("jp", "js"), ("phase", "score"),
        ("status", "other"), ("pair", "status"), ("tuple(small, flag)", "tuple(wide, flag)"),
        ("tuple(small, flag)", "tuple(1, flag)"), ("tuple(small, 1)", "tuple(number, flag)"),
        ("tuple(small, small)", "vector(small, small)"), ("flags", "tuple(flag, flag)")]
ALIKE_ONLY = {"rb", "rs", "rp", "eb", "es", "ep"}
OPERANDS = {
    "core": ["number", "small", "flag", "digest", "short", "1", "score", "amount",
             'assert(flag, "held", digest)', "shieldedBurnKey()", "byteAt(shieldedBurnKey(), 0)",
             "serialize(shieldedBurnKey(), 34)"],
    "authored": ["number", "small", "flag", "digest", "short", "1", "score", "amount", "status"],
}
OPTIONS = {
    "num": ["0", "1", "4", "20", "34"], "str": ['"abcd"', '"' + "x" * 40 + '"'],
    "nlorder": ["<", "<=", ">", ">="], "ident": ["pairWire", "statusWire", "flagsWire", "eitherWire", "missing"],
    "nltype": [*dict.fromkeys(TYPES.values()), "UInt 128", "UIntRange 200", "Bytes 36", "Missing",
               "ContractRef PeerCall", "[Native, Bool]", "Vector(2, Native)", "Maybe(Native)",
               "Either(Native, Bool)"],
    "nlcallvalue*": ["", "small", "flag", "small, small", "small, flag", "stored := fields(small)"],
    "noctium_callback_step*": ["", "let held := small", 'assert flag, "held"',
                               'let held := small assert flag, "held"'],
    "noctium_record_field*": ["", "count := small, ready := flag", "..pair", "..pair, count := small",
                              "count := flag, ready := flag", "ready := flag", "absent := flag",
                              "count := small, count := small"],
    "ident*": ["", "item", "total item", "item item"],
}
FAB = ["composites", "nativePairType", "number, number"]
RIGHT = {
    **{head: [point.split(", ")] for head, point in GENERATOR.items()},
    'secp256k1EcdsaVerify(': [["digest", "ks", "kt", "kp"]],
    'secp256r1EcdsaVerify(': [["digest", "rs", "rt", "rp"]],
    'jubjubSchnorrVerify(': [["number", "jp", "js", "jn"]],
    'ed25519Verify(': [["short", "ep", "es", "en"]],
    'tupleAt(': [["trio", "0"], ["trio", "2"], ["number", "0"]],
    '<ident>': [[name] for name in [*TYPES, *TWINS, *ONLY["core"], *ONLY["authored"]]],
    'curveMul(': [["kp", "ks"], ["rp", "rs"], ["ep", "es"], ["kp", "rs"]],
    'jubjubMul(': [["jp", "js"]],
    'let': [["held", "small", "held"], ["held", "digest", "held"], ["small", "flag", "small"]],
    'record(': [["pairWire", "count := small, ready := flag"], ["statusWire", ""],
                ["pairWire", "..record(Payload pairWire, {count := small, ready := flag}), count := small"]],
    'enumMember(': [["statusWire", "Done"], ["statusWire", "Absent"], ["pairWire", "count"]],
    'enumTag(': [["status"]],
    'field(': [["either", "is_left"], ["either", "right"], ["some(small)", "value"],
               ["some(score)", "value"], ["tuple(small, flag)", "count"], ["pair", "count"], ["pair", "absent"], ["small", "count"]],
    'elementAt(': [["flags", "1"], ["flags", "2"], ["flags", "cast(UInt 8, witness FormCases.lookup(number))"],
                   ["tuple(score, flag)", "0"], ["vector(small, small)", "small"], ["pair", "0"], ["tuple(small, flag)", "1"]],
    'encode(': [["pairWire", "pair"], ["statusWire", "status"],
                ["statusWire", "cast(Payload statusWire, witness FormCases.lookup(number))"]],
    'decode(': [["pairWire", "two"], ["statusWire", "two"]],
    'slice(': [["flags", "0", "1"], ["flags", "1", "1"], ["flags", "1", "3"], ["digest", "0", "20"],
               ["tuple(small, flag)", "1", "2"], ["tuple(score, flag)", "0", "1"], ["pair", "0", "1"],
               ["default(Unit)", "0", "0"]],
    'left(': [["eitherWire", "default(Payload pairWire)"], ["eitherWire", "pair"], ["pairWire", "pair"]],
    'right(': [["eitherWire", "flags"], ["pairWire", "pair"]],
    'witness': [["FormCases.lookup", "number"], ["missing", "number"], ["FormCases.level", "score"],
                ["FormCases.ready", "flags, pair"], ["FormCases.accept", "tuple()"]],
    'map(': [["flags", "item", "item"], ["flags", "item", "boolNot(item)"],
             ["tuple(small, small)", "item", "add(item, 1)"], ["flags, flags", "item other", "item"]],
    'fold(': [["small", "flags", "total item", "total"], ["flag", "flags", "total item", "item"]],
    'do': [["let held := small", "held"], ['let held := flag assert held, "m"', "held"]],
    'vector(': [["flagsWire", "flag, flag"]],
    'persistentHashFab(': [FAB], 'transientHashFab(': [FAB], 'hashToCurveFab(': [FAB],
    'sha512Fab(': [FAB], 'keccak256Fab(': [FAB],
    'persistentCommitFab(': [[*FAB[:2], "digest", FAB[2]]],
    'transientCommitFab(': [[*FAB[:2], "number", FAB[2]]],
    'callCommitment(': [["Peer", '"update"', "number", "small", "small"],
                        ["Peer", '"join"', "number", "small, flag", "small, flag"],
                        ["Peer", '"join"', "number", "small, small - small", "small, flag"],
                        ['"update"', "number", "small", "small"],
                        ["Peer", "PeerCall", '"update"', "number", "small", "small"]],
    'default(': [["statusWire"], ["pairWire"], ["eitherWire"]],
    'cast(': [["statusWire", "small"], ["statusWire", "other"], ["pairWire", "small"]],
    'deserialize(': [["pairWire", "short"], ["statusWire", "short"]],
    'none(': [["Unit"], ["FormCases.Amount"], ["FormCases.Score"], ["pairWire"]],
    'call': [["helper", "small"], ["missing", "small"], ["helper", ""]],
}
NOMINAL_BYTES = [
    "sliceBytes(sha512(tuple(score)), 0, 32)", "slice(sha512(tuple(score)), 0, 32)",
    "keccak256(tuple(score))", "reverseBytes32(keccak256(tuple(score)))",
    "reverseBytes(keccak256(tuple(score)))", "sha256(keccak256(tuple(score)))",
    "disclose(keccak256(tuple(score)))", "toBytes32(transientHashValue(tuple(score)))",
    "concatBytes(sliceBytes(sha512(tuple(score)), 0, 4), sliceBytes(sha512(tuple(score)), 4, 32))",
    "deserialize(Bytes32, serialize(keccak256(tuple(score)), 34))",
]
NONE = "map([tuple()], fun item => item)"
SHADOWED = {
    "let": [
        ["small", "flag", "let small := digest in small"], ["small", "digest", "do let small := flag return small end"],
        ["small", "flags", "map([small], fun small => boolNot(small))"],
        ["small", "flags", "fold(flag, [small], fun flag small => boolAnd(flag, small))"],
        ["held", "vector(1, small)", "let small := held in elementAt(small, 0)"],
        ["held", "some(score)", "let other := tuple(held) in field(elementAt(other, 0), value) == score"],
        ["held", "some(score)", "let other := tuple(held) in field(elementAt(other, 0), value) == small"],
        ["held", "some(score)", "tuple(held)"],
        ["held", NONE, "held == tuple()"], ["held", NONE, "tuple() == held"], ["held", NONE, "held"],
        ["held", NONE, "flag"], ["held", NONE, "let held := flag in held == flag"],
        ["held", NONE, "let other := held in other == tuple()"],
        ["held", NONE, "let other := held in let held := flag in other == tuple()"],
        ["held", NONE, "map([flags], fun held => held == flag)"],
        ["held", NONE, "map([flags], fun item => held == tuple())"],
        ["held", NONE, "fold(flag, [flags], fun held item => held == item)"],
        ["held", NONE, "fold(held == tuple(), [flags], fun total item => item)"],
        ["held", NONE, "do let held := flag return held == flag end"],
        ["held", NONE, "do let other := held assert other == tuple(), \"m\" return flag end"],
        ["held", NONE, "witness FormCases.accept(held)"],
        ["held", NONE, "let other := held in witness FormCases.accept(other)"],
        ["held", NONE, "let held := flags in witness FormCases.accept(held)"],
        ["held", NONE, "let held := default(Payload noneWire) in witness FormCases.accept(held)"],
        ["held", NONE, "do let other := held return witness FormCases.accept(other) end"],
        ["held", NONE, "map([flags], fun item => witness FormCases.accept(held))"],
        ["held", NONE, "map([flags], fun held => witness FormCases.accept(held))"],
        ["held", NONE, "fold(number, [flags], fun total item => witness FormCases.accept(held))"],
        ["held", NONE, "tuple(witness FormCases.accept(held), held == tuple())"],
        ["held", f"ite(flag, {NONE}, {NONE})", "witness FormCases.accept(held)"],
        ["held", f"let other := {NONE} in other", "witness FormCases.accept(held)"],
        ["held", f"do let other := {NONE} return other end", "held == tuple()"],
    ],
    "do": [
        ["let small := flag let small := digest", "small"],
        ['let small := flag assert small, "m" let small := digest', "small"],
        ['let small := flag let held := small let small := digest assert held, "m"', "tuple(small, held)"],
        ['assert small, "m"', "small"], ['assert assert(flag, "n", flag), "m"', "small"],
        ["let small := map([flags], fun small => small)", "small"],
        [f"let held := {NONE}", "witness FormCases.accept(held)"], [f"let held := {NONE}", "held"],
    ],
    "map(": [
        ["flags", "small", "small"], ["flags", "item", "let item := digest in item"],
        ["flags", "item", "map([flags], fun item => item)"], ["flags, digest", "item other", "other"],
        ["flags", "item", "do let small := item let item := small return item end"],
        ["flags", "item", "fold(item, [flags], fun item other => boolAnd(item, other))"],
        ["tuple()", "item", "item"], ["tuple()", "item", "flag"], ["tuple()", "item", "add(item, 1)"],
        ["tuple()", "item", "ite(flag, item, digest)"], ["tuple()", "item", "ite(flag, digest, item)"],
        ["tuple()", "item", "ite(flag, item, item)"], ["tuple()", "item", "let other := item in ite(flag, other, digest)"],
        ["tuple()", "item", "do let other := item return ite(flag, other, digest) end"],
        ["tuple()", "item", "do let other := item return ite(flag, digest, other) end"],
        ["tuple()", "item", "do let other := item return if flag then other else small end"],
        ["tuple()", "item", "do let other := item let digest := small return ite(flag, other, digest) end"],
        ["tuple()", "item", "do let item := small return ite(flag, item, digest) end"],
        ["tuple()", "item", "tuple(ite(flag, item, digest), ite(flag, item, small))"],
        ["tuple()", "item", 'do assert item, "m" return digest end'],
        ["tuple()", "item", "witness FormCases.lookup(item)"], ["tuple()", "item", "witness FormCases.level(item)"],
        ["tuple()", "item", "witness FormCases.accept(map([tuple()], fun other => item))"],
        ["tuple()", "item", "witness FormCases.accept(map([flags], fun other => item))"],
        ["tuple(), tuple()", "item other", "ite(flag, item, other)"], ["tuple(), flags", "item other", "item"],
    ],
    "fold(": [
        ["small", "flags", "small flag", "small"], ["small", "flags", "flag small", "flag"],
        ["small", "flags", "total total", "total"], ["small", "flags", "item", "item"],
        ["small", "tuple()", "total item", "total"], ["small", "tuple()", "total item", "item"],
        ["small", "tuple()", "total item", "let total := item in total"],
        ["small", "tuple(small, wide)", "total item", "total"],
        ["small", "flags, two", "total left right", "total"],
        ["small", "flags, two", "total left right", "left"],
        ["flag", "flags, two", "total left right", "left"],
        ["number", "tuple(small, flag), tuple(flag, small)", "total left right", "total"],
        ["small", "flags", "total item", "do let total := total return total end"],
        ["score", "flags", "total item", "total"], ["amount", "flags", "total item", "total"],
    ],
    "witness": [
        ["FormCases.level", "small"], ["FormCases.level", "level"], ["FormCases.level", "score - score"],
        ["FormCases.level", ""], ["FormCases.level", "score, score"], ["FormCases.lookup", "amount"],
        ["FormCases.lookup", "score"], ["FormCases.lookup", "flag"], ["FormCases.lookup", "pair"],
        ["FormCases.ready", "flags, flags"], ["FormCases.ready", "tuple(flag, flag), pair"],
        ["FormCases.ready", "tuple(small, flag), pair"], ["FormCases.ready", "map([flags], fun item => item), pair"],
        ["FormCases.accept", NONE], ["FormCases.accept", "flags"],
        ["FormCases.accept", "map([flags], fun item => item)"],
        ["FormCases.accept", "map([flags, tuple()], fun left right => left)"],
        ["FormCases.ready", "map([tuple(flag, small, flag)], fun item => item), pair"],
        ["FormCases.ready", "map([digest], fun item => item), pair"],
    ],
    "call": [["helper", "score"], ["helper", "number"], ["helper", "pair"], ["helper", "small, small"],
             ["helper", "witness FormCases.lookup(number)"], ["FormCases.helper", "small"]],
}
FIELD_SCOPE = [
    "default(FormCases.Score)", "add(score, score)", "select(flag, score, score)", "score == score",
    "select(flag, score, small)", "add(cast(UInt 8, score), small)", "add(amount, amount)",
    "serialize(score, 3) == serialize(score, 3)", "let held := score in add(held, held)",
    "let held := add(score, score) in select(small == small, held, held)",
    "let score := small in add(score, score)",
    "select(flag, let held := score in add(held, held), score)",
]
WITHIN_ADDITION = [
    "let held := add(score, score) in cast(UInt 8, held)", "let held := score in cast(UInt 8, held)",
    "select(serialize(score, 3) == serialize(score, 3), small, small)",
    "let kept := amount in let held := score in add(held, held)",
]
UNMEASURED = "foreignToBytes(secp256k1Base(0))"
ONCE = {
    **SHADOWED,
    "let": [*SHADOWED["let"], *(["kept", "amount", body] for body in FIELD_SCOPE)],
    "add(": [[value, "small"] for value in WITHIN_ADDITION],
    "sliceBytes(": [[f"concatBytes({UNMEASURED}, shieldedBurnKey())", "32", "64"],
                    ["concatBytes(digest, shieldedBurnKey())", "32", "64"]],
    "ite(": [["flag", value, 'bytes32("")'] for value in NOMINAL_BYTES],
    "if": [["flag", 'bytes32("")', value] for value in NOMINAL_BYTES],
    "==": [[value, 'bytes32("")'] for value in NOMINAL_BYTES],
}
DECLARATION = re.compile(
    r"^scoped syntax(?::\d+)?\s*(?:\(name := \w+\)\s*)?(.*?):\s*nlexpr\s*$", re.M | re.S)
TOKEN = re.compile(r'"(?P<text>[^"]*)"|(?P<hole>[a-z_0-9A-Z]+)(?::\d+)?(?P<many>,?\*)?')


REFUSED = {
    "core": ["<ident> (", "assert( <nlexpr> , <str> )",
             "assumeFreshOpening(", "callCommitment( <str>", "cast( Payload", "decode(",
             "default( Payload", "deserialize( Payload", "do ", "either(", "elementAt(", "encode(",
             "enumMember(", "enumTag(", "field(", "fold(", "hashToCurveValue(", "if ", "left(",
             "map(", "none(", "packBytes(", "publicAddress", "record(", "right(", "slice(",
             "some(", "tuple(", "vector(", "witness "],
    "authored": ["assumeFreshOpening(", "callCommitment(",
                 "copyValue(", "hashToCurveFab(", "inv(", "keccak256Fab(", "persistentCommitFab(",
                 "persistentHashFab(", "publicAddress", "sha512Fab(", "shielded",
                 "transientCommitFab(", "transientHashFab(", "tupleAt("],
}


def grammar(sources):
    """Return each expression form as a list of texts and holes, sorted by its spelling."""
    forms = {}
    for source in sources:
        for chunk in re.split(r"\n(?=\S)", source):
            found = DECLARATION.match(chunk)
            if not found:
                continue
            items = re.sub(r"notFollowedBy\([^)]*\)", "", found[1])
            parts = []
            for token in TOKEN.finditer(items):
                if token["hole"]:
                    parts.append((token["hole"] + ("*" if token["many"] else ""), None))
                else:
                    parts.append((None, token["text"]))
            name = form_name(parts)
            if name in forms:
                raise SystemExit(f"FAIL two forms read as {name}")
            forms[name] = parts
    return dict(sorted(forms.items()))


def choices(hole, values):
    """Return the texts for one hole."""
    if hole == "nlexpr":
        return values
    if hole in ("nlexpr*", "noctium_tuple_item*"):
        spread = SPREADS if hole == "noctium_tuple_item*" else []
        long = [", ".join([value] * count) for value in ("number", "digest") for count in (32, 33, 1024, 1025)]
        return ["", *values, "small, small", "digest, digest", *long, *spread]
    return OPTIONS[hole]


def assignments(parts, frontend):
    """Return the lists of texts for the holes of one form.

    The operands are alike, or one of them is a number. A form with other holes takes each of
    their texts with a few operands. A form in RIGHT also starts from its right operands and
    changes one hole at a time.
    """
    holes = [hole for hole, _ in parts if hole]
    values = VALUES[frontend]
    options = [choices(hole, values) for hole in holes]
    first = [choice[0] for choice in options]
    operands = [index for index, hole in enumerate(holes) if hole == "nlexpr"]
    head = next((text for hole, text in parts if text), f"<{holes[0]}>" if holes else "")
    if [part[0] or part[1] for part in parts[:2]] == ["ident", "("]:
        head = "call"
    varied = [value for value in values if value not in ALIKE_ONLY]
    right = [base for base in RIGHT.get(head, []) if len(base) == len(holes)]
    if holes == ["nltype", "nlexpr"]:
        right.append(["Native", "small"])
    found = [*right, first, *ONCE.get(head, [])]
    for value in values if operands else []:
        alike = [value if hole == "nlexpr" else text for hole, text in zip(holes, first)]
        found.append(alike)
        if len(operands) == 3:
            found.append(replaced(alike, operands[0], "flag"))
    if 2 <= len(operands) <= 3:
        start = replaced(first, operands[0], "flag")
        pairs = [(value, beside) for value in varied for beside in BESIDE]
        for pair in [*pairs, *NEAR]:
            for left, last in (pair, reversed(pair)):
                found.append(replaced(replaced(start, operands[-2], left), operands[-1], last))
    others = [choice[:4] if hole.endswith("*") else choice
              for hole, choice in zip(holes, options) if hole != "nlexpr"]
    if others and len(holes) <= 3:
        for value, texts in itertools.product(OPERANDS[frontend] if operands else [""], itertools.product(*others)):
            rest = iter(texts)
            found.append([value if hole == "nlexpr" else next(rest) for hole in holes])
    for base in right or [first]:
        for index, choice in enumerate(options):
            found.extend(replaced(base, index, value) for value in choice if value not in ALIKE_ONLY)
    return list(dict.fromkeys(map(tuple, found)))


def replaced(texts, index, text):
    return [*texts[:index], text, *texts[index + 1:]]


def spelled(parts, texts):
    """Return the source text of one form with these texts in its holes."""
    if form_name(parts) == "<nlexpr> - <nlexpr>" and " - " in texts[1]:
        texts = (texts[0], f"({texts[1]})")
    rest = iter(texts)
    return " ".join(text if hole is None else next(rest) for hole, text in parts)


def refused(frontend, name):
    return name.startswith(tuple(REFUSED[frontend]))


BARE = re.compile(r"none\( (Unit|Missing|pairWire|FormCases\.\w+) \)")


def readings(name, value):
    """Return the endings that choose a reading. Lean reads the bare name in none(Name) as a name
    and as a type, so one row keeps both and one row chooses each."""
    if name == "none( <ident> )":
        return ["", " read_as ident"]
    if name == "none( <nltype> )" and BARE.fullmatch(value):
        return [" read_as nltype"]
    return [""]


def form_name(parts):
    return " ".join(text or f"<{hole}>" for hole, text in parts)


def case_lines(parts, frontend):
    """Return one command for each case of a form."""
    types = TYPES | TWINS | ONLY[frontend]
    lines = []
    for texts in assignments(parts, frontend):
        value = spelled(parts, texts)
        words = re.findall(r"\w+", re.sub(r'"[^"]*"', "", " ".join(texts)))
        inputs = ", ".join(f"{name} : {kind}" for name, kind in types.items() if name in words)
        for ending in readings(form_name(parts), value):
            lines.append(f"{frontend}_form case{len(lines)} ({inputs}) := {value}{ending}")
        if frontend == "authored" and ("assert" in value or inputs == "flag : Bool"):
            lines.append(f"asserted_form case{len(lines)} ({inputs}) := {value}")
    return lines


def digest(value):
    return hashlib.sha256(value).hexdigest()


def run(command, label):
    result = subprocess.run(command, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(f"FAIL {label}\n{result.stdout}{result.stderr}")


def native_library():
    """Return the compiled library. Refuse a stale one, because Lean would run its old code."""
    run(["lake", "build", "--no-build", "noctium"], "the build of noctium is not current")
    found = [path for path in Path(".lake/build/lib").glob("libnoctium_Noctium.*")
             if path.suffix in (".dylib", ".so")]
    if len(found) != 1:
        raise SystemExit(f"FAIL expected one compiled library, found {found}")
    return found[0]


def inventory(directory):
    """Return the digest of each file by its path below a directory."""
    return {path.relative_to(directory).as_posix(): digest(path.read_bytes())
            for path in sorted(directory.rglob("*")) if path.is_file()}


def run_cases(path, body, label, options=()):
    """Elaborate a file of cases. Return the record of each case in the order of the file."""
    path.write_text(f"import FormCases\nopen scoped Noctium\nopen FormCases\n{body}\n")
    run(["lean", *options, path], label)
    found = []
    for line in Path(f"{path}.messages").read_text().splitlines():
        record = json.loads(line)
        files = inventory(Path(f"{path}.out") / record["case"])
        found.append((record["case"], {"records": record["records"], "files": files}))
    return found


def run_form(library, frontend, name, parts):
    """Elaborate and compile the cases of one form. Return the record of each case."""
    lines = case_lines(parts, frontend)
    path = WORK / f"{frontend}_{digest(name.encode())[:12]}.lean"
    found = run_cases(path, "\n".join(lines), f"{frontend} {name}", [f"--load-dynlib={library}"])
    if [case for case, _ in found] != [line.split()[1] for line in lines]:
        raise SystemExit(f"FAIL {frontend} {name}: a case has no record")
    return {f"{line.split()[0]} {line.split(' := ', 1)[1]}": record
            for line, (_, record) in zip(lines, found)}


def prepare(work):
    """Compile the common declarations of the cases into a new directory."""
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    os.environ.update(LEAN_PATH=f"{work}{os.pathsep}{search}", LEAN_NUM_THREADS="1")
    run(["lean", "-o", work / "FormCases.olean", PRELUDE], PRELUDE.name)


def planted_records(work, body):
    """Return the records of a file of cases outside the grammar. The tests plant messages."""
    os.chdir(ROOT)
    prepare(work)
    return [record for _, record in run_cases(work / "planted.lean", body, "planted")]


def attempt(library, task):
    try:
        return run_form(library, *task), None
    except SystemExit as error:
        return {}, str(error)[:2000]


def run_all(jobs, only):
    """Return the records of every form in both front ends."""
    os.chdir(ROOT)
    if WORK.exists():
        raise SystemExit(f"FAIL {WORK} exists. Another run uses it, or one was stopped.")
    library = native_library()
    WORK.mkdir(parents=True)
    try:
        prepare(WORK)
        forms = grammar(path.read_text() for path in sorted(Path("Noctium").rglob("*.lean")))
        tasks = [(frontend, name, parts) for name, parts in forms.items()
                 for frontend in FRONTENDS if re.search(only, name)]
        with ThreadPoolExecutor(jobs) as pool:
            results = list(pool.map(lambda task: attempt(library, task), tasks))
    finally:
        shutil.rmtree(WORK)
    if failures := [failure for _, failure in results if failure]:
        raise SystemExit("\n".join(failures))
    return {f"{task[0]} {task[1]}": cases for task, (cases, _) in zip(tasks, results)}


def summary(records):
    """Return for each form its number of cases, how many were accepted, and one digest."""
    return {
        form: [len(cases), sum(bool(case["files"]) for case in cases.values()),
               digest(json.dumps(cases, sort_keys=True).encode())]
        for form, cases in records.items()
    }


def wrongly_refused(pinned):
    """Name each form that no case accepts although REFUSED does not list it, and the reverse."""
    found = []
    for form, (_, accepted, _) in pinned.items():
        frontend, name = form.split(" ", 1)
        listed = refused(frontend, name)
        if listed == bool(accepted):
            found.append(f"{form}: {accepted} cases accepted, listed as refused: {listed}")
    return found


def selected(rows, only):
    """Return the expected rows whose form, without its front end, matches the pattern."""
    return {name: row for name, row in rows.items() if re.search(only, name.split(" ", 1)[1])}


def unusable_operands(records):
    """Name each declared operand that its front end does not accept as a value of its own."""
    found = []
    for frontend in FRONTENDS:
        cases = records.get(f"{frontend} <ident>")
        if cases is None:
            continue
        for name in {**TYPES, **TWINS, **ONLY[frontend]}:
            if name != "trio" and not cases[f"{frontend}_form {name}"]["files"]:
                found.append(f"{frontend} {name}: no case with this operand can be accepted")
    return found


def differences(expected, actual):
    """Name each form or case that is missing, new or different."""
    found = []
    for name in sorted(expected.keys() | actual.keys()):
        if name not in actual:
            found.append(f"missing {name}")
        elif name not in expected:
            found.append(f"extra {name}")
        elif expected[name] != actual[name]:
            found.append(f"changed {name}\n  was {json.dumps(expected[name])[:600]}\n"
                         f"  now {json.dumps(actual[name])[:600]}")
    return found


def all_cases(records):
    return {f"{form}: {case}": record for form, cases in records.items()
            for case, record in cases.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--record", type=Path, help="write the full record of every case")
    mode.add_argument("--against", type=Path, help="compare case by case with a full record")
    mode.add_argument("--update", action="store_true", help="write the pinned digests")
    parser.add_argument("--only", default="", help="a pattern for the names of the forms")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.only and args.update:
        raise SystemExit("--update needs every form")
    against = json.loads(args.against.read_text()) if args.against else None
    record = args.record.resolve() if args.record else None
    actual = run_all(args.jobs, args.only)
    if not actual and (record or args.update):
        raise SystemExit(f"FAIL no form matches {args.only!r}, nothing recorded")
    pinned = summary(actual)
    wrong = [*wrongly_refused(pinned), *unusable_operands(actual)]
    if wrong and (record or args.update):
        raise SystemExit("\n".join([*wrong, "FAIL nothing recorded"]))
    if record:
        record.write_text(json.dumps(actual, indent=1, sort_keys=True) + "\n")
        return
    if args.update:
        rows = ",\n".join(f"{json.dumps(form)}: {json.dumps(row)}" for form, row in pinned.items())
        BASELINE.write_text(f"{{\n{rows}\n}}\n")
        return
    if against is not None:
        expected, rows = all_cases(selected(against, args.only)), all_cases(actual)
    else:
        expected, rows = selected(json.loads(BASELINE.read_text()), args.only), pinned
    if not expected and not rows:
        raise SystemExit(f"FAIL no form matches {args.only!r}")
    found = differences(expected, rows)
    found = [*wrong, *found]
    if found:
        raise SystemExit("\n".join([*found[:40], f"FAIL {len(found)} differences"]))
    print(f"PASS {len(actual)} forms, {sum(row[0] for row in pinned.values())} cases, "
          f"{sum(row[1] for row in pinned.values())} accepted")


if __name__ == "__main__":
    main()
