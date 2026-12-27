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
    "TypedWitness.PairCaller.forward": (
        "37ec347f2231177038058a2ab249daa99dc5576365634845f652862ca1d129e2",
        "1196d2af62cfb331da4162eebdd91f1995d4dd58f57a6dc61173be1092e5ee5c",
    ),
    "ConstructorPreflight.constructor": (
        "477f021564f6387ed20cf55662174b93e3f67ce28c3d0f4ace8dc49759aa51ea",
        "9374b5871052f2c3a4aa5f39dce36d14a1ef135e2967310025582e83339ba802",
    ),
    "ConstructorPreflight.inspect": (
        "20f2f0e7c01b549812a67f5e49420202e42a134e208e60a6cf4a73fbb32aa44b",
        "2e553b01997674ed1181826b19ae4fd2453539ed75dfa36acba8ba4f985a495e",
    ),
    "TypedWitness.PairCallArguments.claim": (
        "2b1dde7dc6912ecf655548e8b8614839c028dfea0d5469c03de8b9ab1a1ba498",
        "26c54c03d854fc2e0d04694c19e5e26d40cec5e2210054f25fc6c138f1585997",
    ),
    "TypedWitness.PairWitness.claim": (
        "e78b45ef9072760780978e320eb45bde074a9a2afa9a6171512093ddb2754336",
        "b1dc7a0a86560cb4531913265f38b426062826c4ab4acd5ea7cb57db5992ce91",
    ),
    "TypedWitness.ScalarWitness.claim": (
        "8c87e498c8d8ed611d6a4b335cfe49260f0d7edfe6412195c612c292ce03dffa",
        "3007d5082b9fc354027570e8ac289f8cdd2a1e7516f02c1edcbf2346a3bd8133",
    ),
    "OpenZeppelinPort.ConfidentialToken.mint": (
        "3fb1847c54238770916444cbd780b05936b0b1e0f573ef9e5333c4d40f351623",
        "6f7fda6d888c40f33d6e4af062f54242a45f868360eabfd99fae8be8d7694b69",
    ),
    "PrivateClaim.claim": (
        "a16ebf8b61b6a89ead87e06275f6c40d2e436036d47a2c90b78f30cc332fae4a",
        "e0b3f82ad4c11352d6e96bea9fa98f2511fa75884dd6db88b4428939a2917e56",
    ),
    "BoundedScalars.apply": (
        "bef9672b405bdbcb8340c892185a0f251902a315d11f1e8a1ae8f765f5ca8867",
        "6227231f269ec1cca6a4a1cd33a048d40fa695819fd004e93e71ddfac0f87e54",
    ),
}


def checked(path, digest, *, subject=None):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"expected a regular file at {path}")
    # Every reviewed input fits below 1 MiB. Bound reads of submitted files.
    with path.open("rb") as stream:
        data = stream.read(2**20 + 1)
    if len(data) > 2**20:
        raise ValueError(f"oversized evidence file {path}")
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"{subject or path.name} differs from reviewed evidence, repeat the source audit and review")
    return data


def verify(operation, directory, root=ROOT):
    json_pin, markdown_pin = PINS[operation]
    raw = checked(directory / "proof-profile.json", json_pin)
    markdown = checked(directory / "proof-profile.md", markdown_pin)
    report = json.loads(raw)
    if report["operation"] != operation:
        raise ValueError("proof profile operation mismatch")
    if RENDER["render_json"](report).encode() != raw:
        raise ValueError("proof profile JSON rendering mismatch")
    if RENDER["render_markdown"](report).encode() != markdown:
        raise ValueError("proof profile Markdown rendering mismatch")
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
