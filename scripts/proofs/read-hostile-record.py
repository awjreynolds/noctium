#!/usr/bin/env python3
"""Read the stop's hostile-assignment summary independently of its producer."""
import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RECORD = "docs/development/either-key-hostile.json"
DIGEST = "7a2d931e9de573c64bdc3362810933fc3baa8334b49feab2a2e64163624e96d2"
KINDS = {
    "add": {"Linear combination"}, "mul": {"Linear combination"},
    "not": {"Linear combination"}, "constrain_bits": {"range checks"},
    "constrain_to_boolean": {"Assign big"}, "assert": {"assign with shifted inverse"},
    "persistent_hash": {"range checks", "Assign fixed"},
    "bytes_into_natives": {"Linear combination"},
    "test_eq": {"is_equal (i)", "add and double mul"},
    "cond_select": {"add and double mul"}, "or": {"add and double mul"},
}
# These are possible aliases inferred from the row operations, not observed
# physical cell identities. Neither the circuit nor the aggregate records
# contains the prover's cell allocation.
ALIASES = {
    ("%v63", 136): "row 137 converts row 136's hash bytes into native limbs",
    ("%v75", 148): "row 149 encodes row 148's Boolean into a native value",
    ("%v76", 136): "row 161 selects a literal; row 136 reports a fixed assignment; shared constant cell is possible but cannot be determined",
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, val in pairs:
        need(key not in result, f"duplicate JSON key: {key}")
        result[key] = val
    return result


def load_record(root=ROOT):
    path = root / RECORD
    need(path.is_file(), f"missing {RECORD}")
    return json.loads(path.read_text(), object_pairs_hook=unique)


def read_circuit(root=ROOT):
    parts = {}
    for suffix in ("Front", "Back"):
        text = (root / f"proofs/EitherKeyBytes{suffix}.lean").read_text()
        for number, numbers in re.findall(r"def part(\d+)\s*[^=]*:=\s*\[([^]]*)\]", text):
            i = int(number)
            need(i not in parts, "duplicate circuit part")
            parts[i] = bytes(map(int, re.findall(r"\d+", numbers)))
    need(sorted(parts) == list(range(len(parts))), "missing circuit part")
    wire = b"".join(parts[i] for i in sorted(parts))
    need(len(wire) == 13698 and hashlib.sha256(wire).hexdigest() == DIGEST,
         "wrong circuit digest or byte length")
    return json.loads(wire, object_pairs_hook=unique)["instructions"]


def keys(obj, expected, label):
    need(isinstance(obj, dict), f"{label} not object")
    expected = set(expected.split()) if isinstance(expected, str) else set(expected)
    need(set(obj) == expected, f"{label}: missing {expected-set(obj)}, extra {set(obj)-expected}")


def count(value, label, floor=0):
    need(type(value) is int and value >= floor, f"{label}: not integer >= {floor}")
    return value


def hexstr(value, length, label):
    need(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{%d}" % length, value) is not None,
         f"{label}: not {length} lowercase hex digits")
    return value


def refs(value):
    if isinstance(value, str):
        return {value} if value.startswith("%") else set()
    if isinstance(value, list):
        return set().union(*(refs(v) for v in value))
    if isinstance(value, dict):
        return set().union(*(refs(v) for v in value.values()))
    return set()


def output(row):
    return refs(row.get("output", row.get("outputs", [])))


def index(rows):
    producers = {}
    for i, row in enumerate(rows):
        for name in output(row):
            need(name not in producers, f"circuit duplicate producer {name}")
            producers[name] = (i, row["op"])
    reach = {}
    for name in producers:
        seen, affected = {name}, set()
        for i, row in enumerate(rows):
            outs = output(row)
            ins = refs({k: v for k, v in row.items() if k not in ("output", "outputs")})
            if seen.intersection(ins | outs):
                affected.add(i)
                seen.update(outs)
        reach[name] = affected
    return producers, reach


def constraint(label, rows):
    need(isinstance(label, str), "invalid constraint label")
    m = re.fullmatch(r"row (\d+) ([a-z_]+), (.+)", label)
    need(m is not None, f"bad constraint {label}")
    i, op, kind = int(m[1]), m[2], m[3]
    need(i < len(rows) and rows[i]["op"] == op, f"constraint row/op mismatch: {label}")
    need(kind in KINDS.get(op, set()), f"constraint kind incompatible: {label}")
    return i


def fingerprint(code):
    # 32-byte FAB value split into high one byte and low 31 little-endian bytes.
    digest = hashlib.sha256(bytes.fromhex(code)).digest()
    return (format(digest[-1], "x"), format(int.from_bytes(digest[:-1], "little"), "x"))


def check_situations(situations, producers):
    names = ("code A", "code B", "wrong code", "stopped, code B", "equal fingerprints")
    keys(situations, names, "situations")
    publics = {n for n, (_, role) in producers.items() if role == "public_input"}
    codes = {}
    for name in names:
        row = situations[name]
        keys(row, "publicTestCode accepted publicInputs", name)
        codes[name] = hexstr(row["publicTestCode"], 64, name + " public test code")
        keys(row["publicInputs"], publics, name + " public inputs")
        need(type(row["accepted"]) is bool, f"{name}: accepted is not Boolean")
    a, b, wrong = (codes[n] for n in names[:3])
    fa, fb, fw = map(fingerprint, (a, b, wrong))
    need(len({fa, fb, fw}) == 3, "not three distinct fingerprints")
    need(codes[names[3]] == b == codes[names[4]], "B code differs between situations")
    for name in names:
        equal = name == names[4]
        stopped = name == names[3]
        x = fb if equal else fa
        expected = {"%input__noctium_bytes_a_0": x[0], "%input__noctium_bytes_a_1": x[1],
                    "%input__noctium_bytes_b_0": fb[0], "%input__noctium_bytes_b_1": fb[1],
                    "%input_already": str(int(stopped))}
        row = situations[name]
        need(row["publicInputs"] == expected, f"{name}: public fingerprint/state differs")
        allowed = not stopped and fingerprint(codes[name]) in (x, fb)
        need(row["accepted"] == allowed, f"{name}: baseline result differs")


def check_record(record, rows, indexed=None):
    producers, reach = indexed if indexed is not None else index(rows)
    keys(record, "commit contract circuitSha256 testFiles situations wires named statementCases "
                 "casesWithControlContract controlContract differences changedCases", "record")
    need(record["contract"] == "EitherKey", "contract differs")
    need(record["circuitSha256"] == DIGEST, "record circuit digest differs")
    hexstr(record["commit"], 40, "record commit")
    need(isinstance(record["testFiles"], dict) and record["testFiles"], "no testFiles")
    for path, digest in record["testFiles"].items():
        need(path and path.endswith((".lean", ".rs")), "bad test file path")
        hexstr(digest, 64, "test file digest")
    check_situations(record["situations"], producers)
    wires = record["wires"]
    need(isinstance(wires, dict) and set(wires) == set(producers), "wire inventory differs")
    outside = []
    accepted = []
    case_total, refusal_total, accepted_total, unique_values = 0, 0, 0, 0
    for name, (producer_row, role) in producers.items():
        wire = wires[name]
        keys(wire, "row role values cases accepted refusedBy", name)
        need(type(wire["row"]) is int and wire["row"] == producer_row and wire["role"] == role,
             f"{name}: wrong producer row or role")
        values = count(wire["values"], name + " values", 1)
        cases = count(wire["cases"], name + " cases", 1)
        good = count(wire["accepted"], name + " accepted")
        need(values <= cases,
             f"{name}: more distinct values than cases")
        need(isinstance(wire["refusedBy"], dict), f"{name}: refusedBy not object")
        refused = 0
        for label, n in wire["refusedBy"].items():
            i = constraint(label, rows)
            refused += count(n, name + " refusals", 1)
            if i not in reach[name]:
                if i == 75 and not record["situations"]["stopped, code B"]["accepted"]:
                    why = "already-refused stopped situation (row 75 asserts NOT stopped); case-level situation not recorded"
                elif (name, i) in ALIASES:
                    why = ALIASES[name, i]
                # Row 75 is the only independent baseline-refusal row observed.
                else:
                    raise ValueError(f"{name}: unreachable constraint {label}")
                outside.append((name, producer_row, i, n, why))
        need(cases == good + refused, f"{name}: cases != accepted + refused")
        if good:
            need(role == "public_input", f"{name}: changed non-public value accepted")
            if name == "%input_already":
                why = "changed public stopped bit; state must agree with ledger read at row 159"
            else:
                why = "changed public fingerprint limb; ledger read at row 153 or 156 must match"
            accepted.append((name, good, why))
        unique_values += values
        case_total += cases
        accepted_total += good
        refusal_total += refused
    named = record["named"]
    need(isinstance(named, list) and named, "missing named cases")
    seen = set()
    for case in named:
        keys(case, "situation case changed refusedBy", "named case")
        need(isinstance(case["case"], str) and case["case"], "missing case description")
        need(case["situation"] in record["situations"], "unknown named situation")
        identity = (case["situation"], case["case"])
        need(identity not in seen, "duplicate named case")
        seen.add(identity)
        changed = case["changed"]
        need(isinstance(changed, list) and changed and all(n in producers for n in changed)
             and len(set(changed)) == len(changed), "named changed wire unknown or duplicate")
        i = constraint(case["refusedBy"], rows)
        need(any(i in reach[n] or (n, i) in ALIASES for n in changed),
             f"named case refusal cannot be reached: {identity}")
    need(case_total + len(named) == count(record["changedCases"], "changedCases"),
         "changedCases != wire cases + named cases")
    need(record["changedCases"] == 5329, "record total differs from claim")
    need(accepted_total == 41, "record accepted count differs from ticket")
    need(count(record["differences"], "differences") == 0, "record reports disagreements")
    count(record["statementCases"], "statementCases", 1)
    control = record["controlContract"]
    keys(control, "circuitSha256 cases", "controlContract")
    hexstr(control["circuitSha256"], 64, "control circuit digest")
    need(control["circuitSha256"] != DIGEST, "control circuit is stop circuit")
    combined = count(record["casesWithControlContract"], "comparison total", 1)
    gap = combined - record["changedCases"] - count(control["cases"], "control cases", 1)
    need(combined == 13479 and gap == len(record["situations"]),
         "comparison total differs even allowing baseline situations")
    return {"wires": len(wires), "values": unique_values, "wireCases": case_total,
            "namedCases": len(named), "accepted": accepted_total, "refused": refusal_total + len(named),
            "outside": outside, "acceptedPublic": accepted,
            "comparisonGap": gap,
            "acceptedCases": [{"wire": name, "reportedOrdinal": n,
                               "verdict": why + "; later refusal not shown"}
                              for name, good, why in accepted
                              for n in range(1, good + 1)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    try:
        result = check_record(load_record(args.root), read_circuit(args.root))
    except (OSError, ValueError, TypeError, KeyError) as exc:
        parser.exit(1, f"refused: {exc}\n")
    print(json.dumps(result, indent=2))
    print("Structurally consistent; no native checker or proof run. Unresolved cell aliases are not proven.")
    print("Comparison count includes five extra cases, compatible with the five baselines; record does not say so.")


if __name__ == "__main__":
    main()
