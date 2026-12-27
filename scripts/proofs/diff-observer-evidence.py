"""Compare a public Lean channel report with its pinned development baseline."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
RECORDS = HERE.parents[1] / "docs/development"
PROFILES = ("escrow-linked-evidence", "sdk-supplement", "foundation-supplement",
            "mint-dust-evidence", "mint-membership-evidence",
            "mint-committed-release-evidence")
FIELDS = ("channel", "proposition", "axioms")
LIMIT = 2 * 1024 * 1024


def require(valid, reason):
    if not valid:
        raise ValueError(f"invalid channel evidence: {reason}")


def unique(items):
    result = dict(items)
    require(len(items) == len(result), "duplicate field")
    return result


def rows(raw):
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=unique)
    require(type(data) is dict and data.keys() == {"schemaVersion", "evidence"}, "document fields")
    require(type(data["schemaVersion"]) is int and data["schemaVersion"] == 1, "schema version")
    require(type(data["evidence"]) is list and data["evidence"], "evidence rows")
    indexed = {}
    for row in data["evidence"]:
        require(type(row) is dict and row.keys() == {"declaration", *FIELDS}, "row fields")
        for key in ("declaration", "channel", "proposition"):
            require(type(row[key]) is str and row[key].strip(), f"row {key}")
        axioms = row["axioms"]
        require(type(axioms) is list and all(type(a) is str and a.strip() for a in axioms), "axiom names")
        require(len(axioms) == len(set(axioms)), "duplicate axiom")
        name = row["declaration"]
        require(name not in indexed, "duplicate declaration")
        indexed[name] = row
    return indexed


def read(path):
    require(path.is_file(), "channel file")
    require(not path.is_symlink(), "channel link")
    with path.open("rb") as stream:
        raw = stream.read(LIMIT + 1)
    require(len(raw) <= LIMIT, "file size")
    return raw


def compare(profile, candidate):
    require(profile in PROFILES, "profile")
    require(len(candidate) <= LIMIT, "candidate size")
    baseline = read(RECORDS / (profile + ".json"))
    pin = runpy.run_path(str(HERE / f"check-{profile}.py"))["REPORT"]
    require(sha256(baseline).hexdigest() == pin, "baseline digest")
    before, after = rows(baseline), rows(candidate)
    changes = []
    for name in sorted(before.keys() | after.keys()):
        if name not in before or name not in after:
            changes.append({"declaration": name, "kind": "added" if name in after else "removed",
                            "row": after[name] if name in after else before[name]})
            continue
        for field in FIELDS:
            old, new = before[name][field], after[name][field]
            if old != new:
                changes.append({"declaration": name, "kind": field, "before": old, "after": new})
    shared = before.keys() & after.keys()
    reordered = [k for k in before if k in shared] != [k for k in after if k in shared]
    return {"profile": profile, "baselineSha256": pin, "candidateSha256": sha256(candidate).hexdigest(),
            "bytesMatch": candidate == baseline, "rootOrderChanged": reordered, "changes": changes,
            "formatOnly": candidate != baseline and not changes and not reordered,
            "kernelReplayed": False, "releaseApproved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("profile", choices=PROFILES)
    parser.add_argument("candidate", type=Path, help="public report with rendered Lean propositions")
    args = parser.parse_args()
    try:
        result = compare(args.profile, read(args.candidate))
    except (OSError, ValueError, RecursionError):
        print("Invalid public report or baseline pin mismatch.", file=sys.stderr)
        return 2
    print(json.dumps(result, sort_keys=True))
    return 0 if result["bytesMatch"] else 1


if __name__ == "__main__":
    sys.exit(main())
