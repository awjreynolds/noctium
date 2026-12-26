#!/usr/bin/env python3
"""Check the composition inventory against the compiler, or regenerate it.

tests/CompositionInventory.lean derives every row, diagnostic and theorem citation. The owner of
each diagnostic, and of each family of rows without a proof in both directions, is curated in the
inventory itself and survives regeneration. The library modules that the producer imports are
built first, because Lean loads an old one without a message.

The rows that cite the whole-call theorems about state effects and compiled helpers come from a
second producer, which needs the modules in proofs/. scripts/proofs/replay-effect-calls.sh runs it
and passes its output as --effect-calls. Without that option, those citations are carried over
unchecked.
"""

import argparse
from collections import Counter
from fnmatch import fnmatchcase
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
INVENTORY = ROOT / "docs/compatibility/zkir-compositions.json"
PAGE = ROOT / "docs/compatibility/compositions.md"
PRODUCER = "tests/CompositionInventory.lean"
# Claims of the second producer.
WHOLE_CALL = ("effect-call", "effect-call-context", "helper-call")
KEY = ("surface", "op", "context", "combination")
TYPE = re.compile(
    r"\b(?:Native|Bool|UInt\d+|Bytes\d+|OpaqueBytes|OpaqueString|JubjubScalar|JubjubPoint"
    r"|(?:Secp256k1|Secp256r1|Curve25519)(?:Base|Scalar|Point))\b"
)
COIN_COUNTS = (
    "{} admitted rows are about a container of coins",
    "{} rows about stored coins have a proved effect call",
    "{} rows with the fields of a coin as a Map key have one too",
    "{} rows of `require` and `emitEvent` have a proved effect call",
)
KINDS = {
    "rule": "The program breaks a typing, schema or bound rule. Nothing is missing.",
    "disclosure": "The program releases private data without disclose(...).",
    "target": "The target lacks the operation.",
    "gap": "The compiler does not support the composition.",
    "leak": "An internal invariant reports a composition that has no capability diagnostic.",
}
# A state declaration runs nothing, so it has no relation to prove.
DECLARED = "state"
UNOWNED = {"kind": "", "issue": None, "reason": ""}


def fold(combination):
    """Split one combination into a pattern and the type it varies."""
    types = [name for name in TYPE.findall(combination) if name != "Native"]
    if not types:
        return combination, None
    return re.sub(rf"\b{types[-1]}\b", "{T}", combination), types[-1]


def proof(cited, claims):
    status = {"reverse": "unproved", "forward": "unproved"}
    for claim_id in cited:
        claim = claims[claim_id]
        level = "conditional" if claim["openPremises"] else "proved"
        directions = status if claim["direction"] == "both" else [claim["direction"]]
        for direction in list(directions):
            if status[direction] != "proved":
                status[direction] = level
    return status


def is_open(outcome):
    """Whether an admitted outcome lacks a proof in either direction."""
    return set(outcome.get("proof", {}).values()) - {"proved"} != set()


def owning_families(families, row_id):
    return [
        family
        for family in families
        if any(fnmatchcase(row_id, pattern) for pattern in family["rows"])
    ]


def outcome_key(row):
    return row["diagnostic"], tuple(row["claims"]), row["shippedUnchanged"]


def build(claim_list, rows, owners, open_proofs=()):
    """Group flat rows by operation, then by outcome, then by the contexts that share it."""
    claims = {claim["id"]: claim for claim in claim_list}
    triggers = {}
    grouped = {}
    for row in rows:
        operation = grouped.setdefault((row["surface"], row["op"]), {})
        shared = operation.setdefault(outcome_key(row), {})
        shared.setdefault(row["combination"], []).append(row["context"])
        if row["diagnostic"] is not None:
            triggers.setdefault(row["diagnostic"], {name: row[name] for name in KEY})

    entries = []
    for (surface, op), outcomes in grouped.items():
        entry = {"id": f"{surface}.{op}".replace(" ", "-"), "surface": surface, "op": op}
        entry["outcomes"] = []
        for (diagnostic, cited, unchanged), combinations in outcomes.items():
            by_context = {}
            for combination, contexts in combinations.items():
                pattern, varied = fold(combination)
                patterns = by_context.setdefault(tuple(contexts), {})
                patterns.setdefault(pattern, [])
                if varied:
                    patterns[pattern].append(varied)
            for contexts, patterns in by_context.items():
                outcome = {"contexts": list(contexts)}
                if diagnostic is None:
                    outcome["verdict"] = "admitted"
                    outcome["claims"] = list(cited)
                    if surface != DECLARED:
                        outcome["proof"] = proof(cited, claims)
                    outcome["shippedUnchanged"] = unchanged
                else:
                    outcome["verdict"] = "refused"
                    outcome["diagnostic"] = diagnostic
                outcome["combinations"] = patterns
                entry["outcomes"].append(outcome)
        entries.append(entry)

    return {
        "schemaVersion": 1,
        "producer": PRODUCER,
        "launchAdmitted": "undecided",
        "summary": summarize(claims, rows),
        "diagnosticKinds": KINDS,
        "claims": claim_list,
        "diagnostics": [
            {"message": message, **owners.get(message, UNOWNED), "trigger": trigger}
            for message, trigger in sorted(triggers.items())
        ],
        "openProofs": list(open_proofs),
        "rows": sorted(entries, key=lambda entry: entry["id"]),
    }


def summarize(claims, rows):
    counts = {}
    for row in rows:
        surface = counts.setdefault(row["surface"], Counter())
        if row["diagnostic"] is not None:
            surface["refused"] += 1
            continue
        surface["admitted"] += 1
        if row["surface"] == DECLARED:
            continue
        status = proof(row["claims"], claims)
        proved = [
            direction for direction in ("reverse", "forward") if status[direction] == "proved"
        ]
        if len(proved) == 2:
            surface["provedBoth"] += 1
        elif proved:
            surface[f"proved{proved[0].title()}Only"] += 1
        elif "conditional" in status.values():
            surface["conditionalOnly"] += 1
        else:
            surface["unproved"] += 1
    return {surface: dict(sorted(count.items())) for surface, count in sorted(counts.items())}


def expand(document):
    """Recover the flat rows. A repeated combination stays repeated."""
    for entry in document["rows"]:
        for outcome in entry["outcomes"]:
            for pattern, types in outcome["combinations"].items():
                for combination in [pattern.replace("{T}", name) for name in types] or [pattern]:
                    for context in outcome["contexts"]:
                        yield {
                            "surface": entry["surface"],
                            "op": entry["op"],
                            "context": context,
                            "combination": combination,
                            "diagnostic": outcome.get("diagnostic"),
                            "claims": outcome.get("claims", []),
                            "shippedUnchanged": outcome.get("shippedUnchanged", True),
                        }


def index(rows, origin, problems):
    found = {}
    for row in rows:
        key = tuple(row[name] for name in KEY)
        if key in found:
            problems.append(f"duplicate {origin} row: {' | '.join(key)}")
        found[key] = outcome_key(row)
    return found


def compare(recorded, derived, problems):
    for key in derived.keys() - recorded.keys():
        problems.append(f"missing row: {' | '.join(key)}")
    for key in recorded.keys() - derived.keys():
        problems.append(f"row is no longer derived: {' | '.join(key)}")
    for key in recorded.keys() & derived.keys():
        old, new = recorded[key], derived[key]
        if old[0] != new[0]:
            problems.append(f"stale diagnostic: {' | '.join(key)}: {old[0]!r} is now {new[0]!r}")
        elif old != new:
            problems.append(f"stale proof scope: {' | '.join(key)}: {old[1:]} is now {new[1:]}")


def check_diagnostics(document, recorded, problems):
    refused = {outcome[0] for outcome in recorded.values()} - {None}
    messages = [item["message"] for item in document["diagnostics"]]
    for message in refused - set(messages):
        problems.append(f"diagnostic has no owner entry: {message}")
    for message, count in Counter(messages).items():
        if count > 1:
            problems.append(f"duplicate diagnostic: {message}")
        if message not in refused:
            problems.append(f"stale diagnostic: no row reports {message!r}")
    for item in document["diagnostics"]:
        message, issue = item["message"], item["issue"]
        if item["kind"] not in KINDS:
            problems.append(f"diagnostic has no kind: {message}")
        if issue is not None and (type(issue) is not int or issue < 1):
            problems.append(f"invalid owner issue {issue!r}: {message}")
        if issue is None and not item["reason"]:
            problems.append(f"diagnostic needs an owning issue or a reason: {message}")
        trigger = tuple(item["trigger"][name] for name in KEY)
        if recorded.get(trigger, (None,))[0] != message:
            problems.append(f"trigger does not report the diagnostic: {message}")


def check_open_proofs(document, problems):
    """Every row without a proof in both directions needs one owner and a stated reason."""
    families = document["openProofs"]
    unproved = [entry["id"] for entry in document["rows"] if any(map(is_open, entry["outcomes"]))]
    for row_id in unproved:
        owners = [family["id"] for family in owning_families(families, row_id)]
        if len(owners) != 1:
            problems.append(f"unproved operation needs one owner: {row_id}: {owners}")
    for name, count in Counter(family["id"] for family in families).items():
        if count > 1:
            problems.append(f"duplicate proof family: {name}")
    for family in families:
        if type(family["issue"]) is not int or family["issue"] < 1 or not family["reason"]:
            problems.append(f"proof family needs an issue and a reason: {family['id']}")
        for pattern in family["rows"]:
            if not any(fnmatchcase(row_id, pattern) for row_id in unproved):
                problems.append(f"stale proof family: {family['id']}: {pattern}")


def check_document(document):
    """Check what the inventory alone can show, without running Lean."""
    problems = []
    claims = [claim["id"] for claim in document["claims"]]
    for claim_id, count in Counter(claims).items():
        if count > 1:
            problems.append(f"duplicate claim: {claim_id}")
    ids = Counter(entry["id"] for entry in document["rows"])
    problems += [f"duplicate operation: {name}" for name, count in ids.items() if count > 1]
    rows = list(expand(document))
    unknown = {name for row in rows for name in row["claims"]} - set(claims)
    problems += [f"unknown claim: {name}" for name in sorted(unknown)]
    recorded = index(rows, "recorded", problems)
    check_diagnostics(document, recorded, problems)
    check_open_proofs(document, problems)
    if not problems and document["summary"] != summarize(
        {claim["id"]: claim for claim in document["claims"]}, rows
    ):
        problems.append("summary differs from the rows")
    return problems, recorded


def check(document, claim_list, rows):
    problems, recorded = check_document(document)
    known = {theorem["name"] for claim in claim_list for theorem in claim["theorems"]}
    for claim in document["claims"]:
        for theorem in claim["theorems"]:
            if theorem["name"] not in known:
                problems.append(f"unknown declaration: {theorem['name']}")
    if document["claims"] != claim_list:
        problems.append("claims or theorem premises differ from the Lean statements")
    compare(recorded, index(rows, "derived", problems), problems)
    if not problems and document != build(
        claim_list, rows, curated(document), document["openProofs"]
    ):
        problems.append("the inventory is not in generated form; run with --emit")
    return problems


def coin_sentences(rows):
    """The counts of the coin rows, as the page must state them."""
    admitted = [row for row in rows if row["surface"] == "effect" and row["diagnostic"] is None]
    proved = [row for row in admitted if "effect-call" in row["claims"]]
    coins = [row for row in admitted if re.search(r"\bcoin\b", row["combination"])]
    proved_coins = [row for row in coins if "effect-call" in row["claims"]]
    keys = sum("recordMapKey coin" in row["combination"] for row in proved_coins)
    others = sum(row["op"] in ("require", "emitEvent") for row in proved)
    counts = (len(coins), len(proved_coins) - keys, keys, others)
    return [text.format(f"{count:,}") for text, count in zip(COIN_COUNTS, counts, strict=True)]


def check_page(page, rows):
    problems = []
    for text, expected in zip(COIN_COUNTS, coin_sentences(rows), strict=True):
        found = re.findall(re.escape(text).replace(r"\{\}", r"[\d,]+"), page)
        if found != [expected]:
            problems.append(f"{PAGE.name} must say {expected!r}, found {found}")
    return problems


def curated(document):
    return {
        item["message"]: {name: item[name] for name in UNOWNED} for item in document["diagnostics"]
    }


def build_library(environment):
    modules = re.findall(r"^import (Noctium\.\S+)$", (ROOT / PRODUCER).read_text(), re.MULTILINE)
    built = subprocess.run(
        ["lake", "build", *modules], cwd=ROOT, env=environment, stdout=sys.stderr, check=False
    )
    if built.returncode:
        raise ValueError(f"the library modules that {PRODUCER} imports do not build")


def derive():
    environment = {**os.environ}
    environment.setdefault("LEAN_NUM_THREADS", os.environ.get("NOCTIUM_PROOF_JOBS", "3"))
    build_library(environment)
    result = subprocess.run(
        ["lake", "env", "lean", "--run", PRODUCER],
        cwd=ROOT,
        env=environment,
        text=True,
        stdout=subprocess.PIPE,
        check=False,
    )
    if result.returncode:
        raise ValueError(f"{PRODUCER} failed:\n{result.stdout[-4000:]}")
    return result.stdout


def parse(output):
    lines = output.splitlines()
    return json.loads(lines[0])["claims"], [json.loads(line) for line in lines[1:]]


def recorded_effect_calls(document):
    """The recorded whole-call theorems and citations, in producer form."""
    if document is None:
        return [], []
    claims = [claim for claim in document["claims"] if claim["id"] in WHOLE_CALL]
    cited = ((row, whole_call(row["claims"])) for row in expand(document))
    return claims, [{**row, "claims": found} for row, found in cited if found]


def whole_call(cited):
    return [name for name in cited if name in WHOLE_CALL]


def add_effect_calls(claims, rows, effect_calls):
    """Cite a whole-call theorem on each row that its producer reports."""
    extra, covered = effect_calls
    found = {tuple(row[name] for name in KEY): whole_call(row["claims"]) for row in covered}
    merged = []
    for row in rows:
        key = tuple(row[name] for name in KEY)
        if key in found and row["diagnostic"] is None:
            row = {**row, "claims": [*row["claims"], *found.pop(key)]}
        merged.append(row)
    if found:
        raise ValueError(f"covered row is not admitted: {' | '.join(min(found))}")
    return claims + extra, merged


def render(document):
    """Keep one outcome per line so a verdict change is a short diff."""
    head = {name: value for name, value in document.items() if name != "rows"}
    text = json.dumps(head, indent=1, ensure_ascii=False)[:-2] + ',\n "rows": [\n'
    entries = []
    for entry in document["rows"]:
        outcomes = ",\n".join(
            "   " + json.dumps(outcome, ensure_ascii=False) for outcome in entry["outcomes"]
        )
        fields = json.dumps({name: entry[name] for name in ("id", "surface", "op")})[:-1]
        entries.append(f'  {fields}, "outcomes": [\n{outcomes}]}}')
    return text + ",\n".join(entries) + "\n ]\n}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="rewrite the inventory, keeping owners")
    parser.add_argument(
        "--derived", type=Path, help="read saved producer output instead of running Lean"
    )
    parser.add_argument(
        "--effect-calls", type=Path, help="output of tests/EffectCallInventory.lean to check"
    )
    args = parser.parse_args()
    try:
        claims, rows = parse(args.derived.read_text() if args.derived else derive())
        document = json.loads(INVENTORY.read_text()) if INVENTORY.exists() else None
        if args.effect_calls:
            effect_calls = parse(args.effect_calls.read_text())
        else:
            effect_calls = recorded_effect_calls(document)
            names = ", ".join(WHOLE_CALL)
            print(f"{names} citations not checked: no --effect-calls", file=sys.stderr)
        claims, rows = add_effect_calls(claims, rows, effect_calls)
        if args.emit:
            document = build(
                claims,
                rows,
                curated(document) if document else {},
                document.get("openProofs", []) if document else [],
            )
            INVENTORY.write_text(render(document))
        elif document is None:
            raise ValueError(f"{INVENTORY.relative_to(ROOT)} is missing; run with --emit")
        problems = check_page(PAGE.read_text(), rows) + check(document, claims, rows)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")
    for problem in problems[:40]:
        print(problem, file=sys.stderr)
    if problems:
        parser.exit(1, f"{parser.prog}: {len(problems)} problems\n")
    print(json.dumps(document["summary"], indent=1))
    print("\n".join(coin_sentences(rows)), file=sys.stderr)


if __name__ == "__main__":
    main()
