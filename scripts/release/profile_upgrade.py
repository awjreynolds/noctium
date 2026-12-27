#!/usr/bin/env python3
"""Report what a changed profile affects, and refuse evidence recorded before the change.

`plan` compares a release manifest with a later commit or a later manifest. It lists each
affected record and the commands that must run again. `accept` takes the manifest built
after the change, whose commit must descend from the earlier one. It refuses that manifest
while any affected record that needs a receipt cites none, or cites one that existed before
the change.
"""

import argparse
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import release_manifest as release

BUILD = (
    "python3 -B scripts/release/release_manifest.py build"
    ' --zkir "$zkir" --parameters "$parameters" "$output"'
)
# What must run again after each boundary changes. A build compiles the
# sources, regenerates keys and proofs, and checks each successor state in the native ledger.
REPLAYS = {
    "zkir": ("build", "model", "receipt", "host"),
    "impact": ("build", "model", "receipt", "host"),
    "ledger": ("build", "model", "receipt", "lifecycle", "host"),
    "keyParameters": ("build", "receipt", "host"),
    "hostAdapters": ("host",),
    "serialization": ("build", "model", "receipt", "lifecycle", "host"),
}
ARTIFACT_BOUNDARY = {"circuit": "zkir", "plan": "impact"}


def changed_inputs(before, after):
    """Name each changed input as boundary to input to its old and new value."""
    release.require(
        before.keys() == after.keys() == REPLAYS.keys(), "the manifests name different boundaries"
    )
    result = {}
    for boundary, row in before.items():
        old, new = row["inputs"], after[boundary]["inputs"]
        names = sorted(name for name in old.keys() | new.keys() if old.get(name) != new.get(name))
        if boundary == "hostAdapters":
            names = [name for name in names if name not in release.GROUP["hosts"]]
        if names:
            result[boundary] = {
                name: {"before": old.get(name), "after": new.get(name)} for name in names
            }
    return result


def operation_changes(row, inputs, after):
    """The boundaries that changed for one operation."""
    changed = {name for name in inputs if name not in ("hostAdapters", "keyParameters")}
    if f"k{row['k']}" in inputs.get("keyParameters", {}):
        changed.add("keyParameters")
    if after is not None:
        release.require(
            row["operation"] in after, f"{row['operation']} is missing from the later manifest"
        )
        new = after[row["operation"]]
        changed |= {
            boundary
            for role, boundary in ARTIFACT_BOUNDARY.items()
            if row["artifacts"][role] != new["artifacts"][role]
        }
        if row["keys"] != new["keys"]:
            changed.add("keyParameters")
    return changed


def replays(changed):
    return {kind for boundary in changed for kind in REPLAYS[boundary]}


def entry(record, changed, commands):
    """One affected record with its commands, omitting kinds that do not apply to it."""
    needed = replays(changed)
    selected = {kind: rows for kind, rows in commands.items() if kind in needed and rows}
    return {"record": record, "changed": sorted(changed), "replays": selected} if selected else None


def model_commands(rows):
    return sorted({row["replay"] for row in rows})


def affected_records(manifest, inputs, after):
    """Walk every record of the earlier manifest once."""
    changes = {
        row["operation"]: operation_changes(row, inputs, after) for row in manifest["operations"]
    }
    rows = []
    for row in manifest["operations"]:
        name, evidence = row["operation"], row["evidence"]
        rows.append(
            entry(
                f"operation {name}",
                changes[name],
                {
                    "build": [BUILD],
                    "model": model_commands(evidence["modelAgreement"]),
                    "receipt": sorted(part["replay"] for part in evidence["trustedObservation"]
                                      if not any(map(release.paused, part["files"]))),
                },
            )
        )
    for row in manifest["constructors"]:
        owners = [name for name in changes if name.rsplit(".", 1)[0] == row["contract"]]
        rows.append(
            entry(
                f"constructor {row['contract']}",
                set().union(*(changes[name] for name in owners)),
                {"build": [BUILD], "receipt": [row["trustedObservation"]["replay"]]},
            )
        )
    for row in manifest["compositions"]:
        sides = [row["caller"], row["callee"]]
        rows.append(
            entry(
                f"composition {sides[0]} -> {sides[1]}",
                changes[sides[0]] | changes[sides[1]],
                {
                    "build": [BUILD],
                    "model": model_commands(row["modelAgreement"]),
                    "receipt": [row["trustedObservation"]["replay"]],
                },
            )
        )
    for row in manifest["hostArtifacts"]:
        if release.paused(row["file"]):
            continue
        for host in sorted(row["hosts"].keys() - set(release.GROUP["hosts"])):
            changed = set(changes[row["operation"]])
            if host in inputs.get("hostAdapters", {}):
                changed.add("hostAdapters")
            rows.append(
                entry(f"host {host} {row['operation']}", changed, {"host": [row["replay"]]})
            )
    for row in manifest["lifecycle"]:
        # These contracts are outside the manifest's artifacts, so only shared inputs count.
        rows.append(
            entry(
                f"lifecycle {row['subject']}",
                {"ledger", "serialization"} & inputs.keys(),
                {"lifecycle": [row["check"]]},
            )
        )
    return [row for row in rows if row]


def plan(manifest, prints, after=None):
    """Report the affected records between a manifest and later fingerprints."""
    inputs = changed_inputs(manifest["fingerprints"], prints)
    later = None if after is None else {row["operation"]: row for row in after["operations"]}
    return {
        "schemaVersion": 1,
        "kind": "noctium-profile-upgrade",
        "releaseApproved": False,
        "from": manifest["source"]["commit"],
        "changedInputs": inputs,
        "artifactsCompared": after is not None,
        "affected": affected_records(manifest, inputs, later),
    }


def cited(manifest):
    """Map each record to the evidence it cites, using the names from affected_records."""
    result = {}
    for row in manifest["operations"]:
        result[f"operation {row['operation']}"] = [
            part for part in row["evidence"]["trustedObservation"]
            if not any(map(release.paused, part["files"]))
        ]
    for row in manifest["constructors"]:
        result[f"constructor {row['contract']}"] = [row["trustedObservation"]]
    for row in manifest["compositions"]:
        result[f"composition {row['caller']} -> {row['callee']}"] = [row["trustedObservation"]]
    for row in manifest["hostArtifacts"]:
        if release.paused(row["file"]):
            continue
        for host in sorted(row["hosts"].keys() - set(release.GROUP["hosts"])):
            result[f"host {host} {row['operation']}"] = [{"files": {row["file"]: row["sha256"]}}]
    for row in manifest["lifecycle"]:
        result[f"lifecycle {row['subject']}"] = [{"files": {row["file"]: row["sha256"]}}]
    return result


def transactions(parts):
    return {
        part[event]["transactionId"]
        for part in parts
        for event in ("deploy", "call")
        if event in part
    }


def stale_evidence(before, after, earlier_blobs, blobs):
    """List affected records that are gone, cite nothing, or cite evidence from before the change."""
    report = plan(before, after["fingerprints"], after)
    old = transactions(part for parts in cited(before).values() for part in parts)
    now, dropped, uncited, stale = cited(after), [], [], []
    for row in report["affected"]:
        name = row["record"]
        if not {"receipt", "host", "lifecycle"} & row["replays"].keys():
            continue
        if name not in now:
            dropped.append(name)
            continue
        if not now[name]:
            uncited.append(name)
        stale += [
            f"{name} cites {file}"
            for part in now[name]
            for file in part["files"]
            if blobs[file] in earlier_blobs
        ]
        stale += [f"{name} cites transaction {item}" for item in transactions(now[name]) & old]
    return report, dropped, uncited, sorted(stale)


def require_successor(earlier, later):
    """Refuse a later manifest unless its commit is a strict descendant of the earlier one."""
    release.require(
        earlier.commit != later.commit, f"both manifests describe commit {earlier.commit}"
    )
    ancestry = ["merge-base", "--is-ancestor", earlier.commit, later.commit]
    result = subprocess.run(
        ["git", "--no-replace-objects", *ancestry], cwd=later.root, capture_output=True, check=False
    )
    if result.returncode != 1:
        result.check_returncode()
    release.require(
        result.returncode == 0,
        f"the --from commit {earlier.commit} is not an ancestor of the --to commit {later.commit}",
    )


def accept(before, after, earlier, later):
    require_successor(earlier, later)
    report, dropped, uncited, stale = stale_evidence(
        before, after, set(earlier.blobs.values()), later.blobs
    )
    release.require(
        not dropped, f"the later manifest dropped affected records: {', '.join(dropped)}"
    )
    release.require(
        not uncited, f"missing evidence, the later manifest cites none for: {', '.join(uncited)}"
    )
    release.require(not stale, "evidence predates the change:\n  " + "\n  ".join(stale))
    return {
        "from": report["from"],
        "to": after["source"]["commit"],
        "releaseStatus": release.STATUS,
        "freshRecords": [row["record"] for row in report["affected"]],
    }


def head():
    return subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=release.ROOT, capture_output=True, text=True, check=True
    ).stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    actions = parser.add_subparsers(dest="action", required=True)
    show = actions.add_parser("plan", help="list affected records and replays")
    show.add_argument(
        "--from", dest="before", type=Path, required=True, help="manifest before the change"
    )
    target = show.add_mutually_exclusive_group()
    target.add_argument("--commit", help="full commit ID after the change (default: HEAD)")
    target.add_argument("--to", type=Path, help="manifest built after the change")
    admit = actions.add_parser("accept", help="refuse a later manifest that cites earlier evidence")
    admit.add_argument("--from", dest="before", type=Path, required=True)
    admit.add_argument("--to", type=Path, required=True)
    args = parser.parse_args()
    try:
        before = release.check(args.before.read_bytes())
        after = release.check(args.to.read_bytes()) if args.to else None
        if args.action == "accept":
            result = accept(
                before,
                after,
                release.Tree(before["source"]["commit"]),
                release.Tree(after["source"]["commit"]),
            )
        elif after:
            result = plan(before, after["fingerprints"], after)
        else:
            tree = release.Tree(args.commit or head())
            result = plan(before, release.fingerprints(tree, tree.json(release.SCOPE)))
    except (release.ReleaseError, OSError, subprocess.SubprocessError) as error:
        print(f"profile upgrade refused: {error}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=1, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
