#!/usr/bin/env python3
"""Show what changed in each operation's policy record between two Git revisions.

Any change invalidates an approval of the earlier revision for that operation.
The command reads committed files only. It grants no approval.
"""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DIFF = runpy.run_path(str(HERE / "diff-escrow-linked-policy.py"))
require, sha, parse = DIFF["require"], DIFF["sha"], DIFF["parse"]
SEQUENCES = "tests/operation-sequences/sequences.json"
SDK = "docs/development/sdk-policy-reviews.json"
PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
RECORDS = {
    "PrivateClaim.claim": "docs/development/private-claim-policy-candidate.json",
    "OpenZeppelinPort.ConfidentialToken.mint": (
        "docs/development/confidential-token-mint-policy-candidate.json"
    ),
    "EscrowVault.release": "docs/development/escrow-linked-policy-candidate.json",
}
CATEGORIES = ("policy", "premise", "observer", "coverage", "statement", "artifact", "approval")
PREMISES = {"admittedInputs", "enabledWhen", "initialConditions"}
OBSERVERS = {"observers", "visibility", "audience"}
SDK_FIELDS = {
    "admission": "premise",
    "success": "policy",
    "observer": "observer",
    "example": "policy",
    "limits": "policy",
    "policies": "statement",
    "profileSha256": "artifact",
}
APPROVALS = ("status", "independentPolicyReviewVerified", "releaseApproved")


def git_reader(revision):
    """Return a function which reads one committed file, or None if it is absent."""
    command = ["git", "-C", str(ROOT), "rev-parse", "--verify", "--end-of-options"]
    found = subprocess.run([*command, f"{revision}^{{commit}}"], capture_output=True, text=True)
    require(found.returncode == 0, "unknown_revision")
    commit = found.stdout.strip()

    def read(path):
        name = f"{commit}:{path}"
        listed = subprocess.run(
            ["git", "-C", str(ROOT), "ls-tree", "--name-only", commit, "--", path],
            capture_output=True,
            check=True,
        )
        if not listed.stdout:
            return None
        shown = subprocess.run(
            ["git", "-C", str(ROOT), "cat-file", "blob", name], capture_output=True, check=True
        )
        return shown.stdout

    return commit, read


def digest_of(read, path):
    raw = read(path)
    return None if raw is None else sha(raw)


def interface(operation):
    """Split an operation's shape from who may see each input."""
    shape = {key: value for key, value in operation.items() if key not in ("inputs", "arguments")}
    listed = operation.get("inputs", operation.get("arguments", []))
    shape["inputs"] = [{key: row[key] for key in ("name", "type")} for row in listed]
    seen = {row["name"]: row["visibility"] for row in listed if "visibility" in row}
    return shape, seen


def add_scope(sections, scope):
    for key, value in scope.items():
        if key in ("operation", "childOperation"):
            shape, seen = interface(value)
            sections["coverage"][f"scope.{key}"] = shape
            sections["observer"][f"scope.{key}.inputVisibility"] = seen
        else:
            category = (
                "premise" if key in PREMISES else "observer" if key in OBSERVERS else "policy"
            )
            sections[category][f"scope.{key}"] = value


def add_evidence(sections, evidence):
    for key, value in evidence.items():
        if key != "roots":
            sections["statement"][f"evidence.{key}"] = value
    for place, row in enumerate(evidence["roots"]):
        row = dict(row, position=place)
        if model := row.pop("modelSha256", None):
            sections["artifact"][f"model.{row['declaration']}"] = model
        sections["statement"][f"root.{row['declaration']}"] = row


def add_identities(sections, record, read):
    """The record may lag behind its sources, so compare the committed files as well."""
    for name, pin in record["sourceSha256"].items():
        sections["artifact"][f"source.{name}"] = {"file": digest_of(read, name), "record": pin}
    for name, pin in record["artifactSha256"].items():
        sections["artifact"][f"emitted.{name}"] = pin
    target = {"file": digest_of(read, PROFILE), "record": record["targetProfileSha256"]}
    sections["artifact"]["targetProfile"] = target


def record_sections(read, path):
    """Sort one policy record into categories, using the files at the same revision."""
    raw = read(path)
    if raw is None:
        return None
    record = parse(raw, "record")
    sections = {name: {} for name in CATEGORIES}
    add_scope(sections, record.pop("scope"))
    add_evidence(sections, record.pop("evidence"))
    add_identities(sections, record, read)
    for key in ("sourceSha256", "artifactSha256", "targetProfileSha256"):
        del record[key]
    sections["approval"] = {key: record.pop(key, None) for key in APPROVALS}
    if "assumptions" in record:
        sections["premise"]["assumptions"] = record.pop("assumptions")
    # Anything left is unfamiliar or descriptive. Report it instead of dropping it.
    sections["policy"] |= record
    return sections


def add_sequences(read, subjects):
    """Add each operation's entrypoint inventory and expected sequence."""
    raw = read(SEQUENCES)
    if raw is None:
        return
    fixture = parse(raw, "sequences")
    for row in fixture["operations"].values():
        sections = subjects.get(row["operation"])
        if sections is None:
            continue
        for contract, listed in row["contracts"].items():
            sections["coverage"][f"entrypoints.{contract}"] = listed
        steps = row["steps"]
        sections["premise"]["sequence.initial"] = row["initial"]
        sections["premise"]["sequence.inputs"] = [step["inputs"] for step in steps]
        sections["observer"]["sequence.private"] = row["private"]
        sections["policy"]["sequence.expected"] = [step["expected"] for step in steps]


def add_sdk_reviews(read, subjects):
    raw = read(SDK)
    if raw is None:
        return
    reviews = parse(raw, "sdk_reviews")
    for name, row in reviews["operations"].items():
        sections = {category: {} for category in CATEGORIES}
        for key, value in row.items():
            if key == "support":
                for file, pin in value.items():
                    sections["artifact"][f"source.{file}"] = {
                        "file": digest_of(read, file),
                        "record": pin,
                    }
            else:
                sections[SDK_FIELDS.get(key, "policy")][key] = value
        sections["coverage"]["registrySha256"] = reviews["registrySha256"]
        sections["policy"]["exclusions"] = reviews["exclusions"]
        sections["approval"]["releaseApproved"] = reviews["releaseApproved"]
        subjects[name] = sections


def subjects_at(read):
    """Read every reviewed operation at one revision."""
    found = {name: record_sections(read, path) for name, path in RECORDS.items()}
    subjects = {name: sections for name, sections in found.items() if sections is not None}
    add_sequences(read, subjects)
    add_sdk_reviews(read, subjects)
    return subjects


def subject_digest(sections):
    """Digest everything an approval covers. An approval cannot approve itself."""
    covered = {name: sections[name] for name in CATEGORIES if name != "approval"}
    return sha(json.dumps(covered, sort_keys=True).encode())


def stale_pins(sections):
    pins = sections["artifact"].items()
    return sorted(
        name for name, pin in pins if isinstance(pin, dict) and pin["file"] != pin["record"]
    )


def compare_operation(before, after):
    if before is None or after is None:
        present = after or before
        change = {"category": "coverage", "field": "operation"}
        change |= {"before": before is not None, "after": after is not None}
        changes, stale = [change], stale_pins(present)
    else:
        changes = [
            change
            for category in CATEGORIES
            for change in DIFF["field_changes"](category, before[category], after[category])
        ]
        stale = stale_pins(after)
    old, new = (subject_digest(side) if side else None for side in (before, after))
    return {
        "changed": [name for name in CATEGORIES if any(c["category"] == name for c in changes)],
        "changes": changes,
        "approvalSubject": {"before": old, "after": new},
        "earlierApprovalReusable": old == new,
        "recordOutOfDate": stale,
    }


def compare(read_before, read_after):
    before, after = subjects_at(read_before), subjects_at(read_after)
    operations = {
        name: compare_operation(before.get(name), after.get(name))
        for name in sorted(before.keys() | after.keys())
    }
    return {
        "operations": operations,
        "invalidatedApprovals": [
            name for name, row in operations.items() if not row["earlierApprovalReusable"]
        ],
        "independentPolicyReviewVerified": False,
        "releaseApproved": False,
    }


def text(report):
    """Summarize the report for a reader. The JSON form holds every value."""
    lines = [f"Before {report['before']}", f"After  {report['after']}"]
    for name, row in report["operations"].items():
        state = "subject unchanged" if row["earlierApprovalReusable"] else "earlier approval invalid"
        lines += ["", f"{name}: {state}"]
        for category in row["changed"]:
            fields = [c["field"] for c in row["changes"] if c["category"] == category]
            lines.append(f"  {category}: {', '.join(fields)}")
        if row["recordOutOfDate"]:
            lines.append(f"  record is out of date for: {', '.join(row['recordOutOfDate'])}")
    lines += ["", "No independent approval is recorded for either revision."]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("before", help="revision the earlier review covered")
    parser.add_argument("after", help="revision to compare")
    parser.add_argument("--json", action="store_true", help="print old and new values")
    args = parser.parse_args()
    try:
        (before, read_before), (after, read_after) = map(git_reader, (args.before, args.after))
        report = {"before": before, "after": after, **compare(read_before, read_after)}
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(2, f"policy revisions: {error}\n")
    print(json.dumps(report, sort_keys=True) if args.json else text(report))
    return 1 if any(row["changed"] for row in report["operations"].values()) else 0


if __name__ == "__main__":
    sys.exit(main())
