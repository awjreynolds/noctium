"""Check the ModuleLedger fixture's exported operations and missing source roles."""
import argparse
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]
ART = runpy.run_path(str(ROOT / "scripts/proofs/check-source-operation-artifacts.py"))
require, digest = ART["require"], ART["sha256"]
TARGET = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
TARGET_PIN = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
SOURCE_PIN = "b5467e8460df83d50a8d9cecfe96e45240a18986171389deee8303ba0e9cc936"
# The schema-3 manifest pins each named Impact plan. ZKIR needs separate pins.
MANIFEST_PIN = "b47482de8586ef9a2b92d93309f0af38e31283b7cc5769f18614626ca7aa4d20"
UPDATE = "0a4ff43f92f724bed790a8f875056a23941b9bb989b639832ffdd4eb7d2a1e17"
OPERATIONS = {
    "againRead": "132d2b2e5189890ffef99dfacfdd41345f3b1b64b7b84235cebe1d443ba7ad34",
    "againUpdate": UPDATE,
    "differentUpdate": "71b634e417f196eefe705a04608969c7558ebf3a24e9c8fc8dfab06552c7b9ea",
    "firstUpdate": UPDATE,
}
ROLES = ["functional", "privacy"]
PREFIX = "NOCTIUM_SOURCE_PROOF_COVERAGE "


def check_rows(manifest, coverage):
    contracts = ART["named_inventory"](manifest.get("contracts"), "name", "contract")
    require(list(contracts) == ["ModuleLedger"] and "constructor" not in contracts["ModuleLedger"]
            and manifest.get("circuits") == [], "unexpected contract or operation kind")
    entries = ART["named_inventory"](contracts["ModuleLedger"].get("entrypoints"), "name", "entrypoint")
    require(list(entries) == list(OPERATIONS), "wrong export order or inventory")
    files = ART["named_inventory"](manifest.get("artifacts"), "file", "artifact")
    expected = {f"ModuleLedger.{name}.{ext}" for name in OPERATIONS for ext in ("impact.json", "zkir")}
    require(files.keys() == expected and all(f["role"] == "ledger" for f in files.values()),
            "wrong ledger file inventory")
    require(coverage["contract"] == "ModuleLedger" and coverage["kind"] == "source-proof-coverage"
            and type(coverage["schemaVersion"]) is int and coverage["schemaVersion"] == 1
            and coverage["sourceProofsRechecked"] is True and coverage["invalidRegistrations"] == []
            and coverage["nativeVerification"] is False and coverage["deployedVerification"] is False
            and coverage["status"] == "incomplete", "wrong coverage scope")
    rows = coverage["entrypoints"]
    require(type(rows) is list and len(rows) == len(entries), "missing or extra coverage row")
    for index, (name, row) in enumerate(zip(entries, rows, strict=True)):
        require(type(row["index"]) is int and row["index"] == index and row["entrypoint"] == name,
                "crossed source export")
        # No policies are registered for these four exports. Equal circuit bytes
        # cannot discharge another export's functional or privacy obligation.
        require(row["status"] == row["policyPairing"] == "incomplete" and row["missingRoles"] == ROLES
                and row["compatiblePolicyPairs"] == row["mismatchedPolicyPairs"] == row["ambiguousRoles"] == []
                and [r["role"] for r in row["roles"]] == ROLES
                and all(r["status"] == "missing" and r["registrations"] == []
                        and type(r["duplicateRegistrationCount"]) is int and r["duplicateRegistrationCount"] == 0
                        for r in row["roles"]), f"unexpected proof credit for ModuleLedger.{name}")
    return expected


def review(directory, log):
    require(digest((ROOT / "tests/modules/Native.lean").read_bytes()) == SOURCE_PIN, "changed module source")
    reports = [line[len(PREFIX):] for line in log.read_bytes().splitlines() if line.startswith(PREFIX.encode())]
    require(len(reports) == 1, "expected exactly one Lean coverage report")
    coverage = ART["strict_json"](reports[0], "ModuleLedger coverage")
    _, raw = ART["safe_artifact"](directory, "noctium.json", "manifest")
    manifest = ART["strict_json"](raw, "manifest")
    inventory = check_rows(manifest, coverage)
    require({p.name for p in directory.iterdir()} == inventory | {"noctium.json"}, "unexpected output files")
    require(digest(raw) == MANIFEST_PIN, "unreviewed module manifest")
    rows = []
    for entry in coverage["entrypoints"]:
        name = entry["entrypoint"]
        bound = ART["bind_operation"](directory, TARGET, TARGET_PIN, "ModuleLedger", name)
        files = {f["file"]: f["sha256"] for f in bound["artifacts"]}
        require(files[f"ModuleLedger.{name}.zkir"] == OPERATIONS[name], "unreviewed module ZKIR")
        rows.append({"operation": f"ModuleLedger.{name}", "index": entry["index"],
                     "circuit": bound["operation"]["circuit"], "artifacts": files,
                     "missingRoles": entry["missingRoles"]})
    return {"schemaVersion": 1, "scope": "ModuleLedger source registration and emitted ledger files",
            "profile": manifest["target"],
            "sourceSha256": SOURCE_PIN, "targetSha256": TARGET_PIN, "manifestSha256": MANIFEST_PIN,
            "operations": rows, "sourceCoverage": coverage["status"], "releaseApproved": False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("--require-source-proofs", action="store_true")
    args = parser.parse_args()
    try:
        result = review(args.artifacts, args.coverage)
    except (KeyError, OSError, TypeError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2, sort_keys=True))
    if args.require_source_proofs:
        for row in result["operations"]:
            for role in row["missingRoles"]:
                print(f"{result['profile']} {row['operation']}[{row['index']}] {role}: "
                      f"register and replay the {role} proof for this export", file=sys.stderr)
        sys.exit(int(result["sourceCoverage"] != "covered"))
