#!/usr/bin/env python3
"""Check retained proof reports offline. No Lean, network or release approval."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]
RENDER = runpy.run_path(str(Path(__file__).with_name("proof-profile-v1.py")))
# Reviewed replays, never supplied by the report producer at verification time.
PINS = {
    "OpenZeppelinPort.ConfidentialToken.mint": (
        "2562855692470698ba7ebda7c239e80c2c8d97ea68339f3138047a4d8d4fc3e4",
        "67326ef7e0d59442289f6825b9b0b01375c0167cf22414ba72e8342befd3108f",
    ),
    "PrivateClaim.claim": (
        "6f0959c8a5310a62cbd4277d04a0725ba7da8273ee1e37ef55942e31dc0bc5ab",
        "1b407887304473edfe0fa0c2a10549a7c7677a9cf946f5ed859de7b8232f57f3",
    ),
    "BoundedScalars.apply": (
        "0a691d42c6f2224253fed4577cc9ed0c437366c4e13380e34208035066dc0107",
        "d8aa65332d2c446eb4dd02801dae154cd7142448e91d14b7d936265e1760a841",
    ),
}


def checked(path, digest):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"expected a regular file at {path}")
    # Every reviewed input fits below 1 MiB. Bound reads of submitted files.
    with path.open("rb") as stream:
        data = stream.read(2**20 + 1)
    if len(data) > 2**20:
        raise ValueError(f"oversized evidence file {path}")
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"{path} differs from reviewed evidence, repeat the source audit and review")
    return data


def verify(operation, directory, root=ROOT):
    json_pin, markdown_pin = PINS[operation]
    raw = checked(directory / "proof-profile.json", json_pin)
    markdown = checked(directory / "proof-profile.md", markdown_pin)
    report = json.loads(raw)
    if (report["operation"] != operation or RENDER["render_json"](report).encode() != raw
            or RENDER["render_markdown"](report).encode() != markdown):
        raise ValueError("operation or canonical rendering mismatch")
    profile = report["profile"]
    checked(root / "profiles" / (profile["name"] + "-target.json"), profile["sha256"])
    for role in report["roles"]:
        provenance = role["provenance"]
        for name, digest in provenance["sourceSha256"].items():
            checked(root / name, digest)
        if operation == "PrivateClaim.claim":
            checked(root / "proofs/PrivateClaimVerification.model.sha256",
                    hashlib.sha256((provenance["modelSha256"] + "\n").encode()).hexdigest())
        if "fundedReceipt" in provenance["relatedEvidenceSha256"]:
            checked(root / "docs/development/bounded-scalars-funded-receipt.json",
                    provenance["relatedEvidenceSha256"]["fundedReceipt"])
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--operation", required=True, choices=PINS)
    parser.add_argument("--report-dir", required=True, type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check-record", action="store_true", help="allow disclosed gaps")
    mode.add_argument("--require-gate", action="append", default=[], help="repeat for each required gate")
    mode.add_argument("--require-all", action="store_true", help="require every listed gate")
    args = parser.parse_args()
    try:
        report = verify(args.operation, args.report_dir)
        gates = {gate["name"]: gate for gate in report["gates"]}
        required = list(gates) if args.require_all else args.require_gate
        if len(set(required)) != len(required):
            raise ValueError("duplicate gate request")
        unknown = set(required) - gates.keys()
        if unknown:
            raise ValueError(f"unknown gates {sorted(unknown)}, choose from {list(gates)}")
    except (OSError, ValueError) as error:
        parser.error(f"{args.operation} {error}")
    missing = [name for name in required if gates[name]["status"] != "checked"]
    print(json.dumps({"review": "retained-record", "operation": args.operation,
                      "profile": report["profile"], "required": required, "unmet": missing,
                      "roles": [{k: role[k] for k in ("role", "proofDeclaration", "proposition")}
                                for role in report["roles"]], "gates": report["gates"]}, indent=2))
    for name in missing:
        gate = gates[name]
        print(f"{args.operation} {report['profile']['name']} {name}: "
              f"{gate['evidence']} {gate['repairAction']}", file=sys.stderr)
    return int(bool(missing))


if __name__ == "__main__":
    sys.exit(main())
