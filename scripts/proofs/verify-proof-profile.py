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
        "c18389c9ca4ec8712cfe4e8050ddacc48a2aa942d778af6a375dd3986bf6d2e0",
        "c0a132240f432d7eb29637f1898ec4ed97445dff7443fb8265b3a59ce1cab74f",
    ),
    "ConstructorPreflight.constructor": (
        "4d19695ab3af5cdbc9a129a9a982221fbd6337099c956e2521f54922bd183a9a",
        "e4743a7038dde979b3ac3a1da388f326e1ba9dd9e63a568e6ca8050e92047c42",
    ),
    "ConstructorPreflight.inspect": (
        "5923c0ec9ee77fda5e4d7fa300b21bc11093fc1a4a4ba20597bec515d07a5e93",
        "83fbc39214069a62b9537a6f9601e59d9df3682c8da94275296a66984307f526",
    ),
    "TypedWitness.PairCallArguments.claim": (
        "d4af7f7bdc72a74f3e3527eb807a1430d145547acce0b046a7685fccd5a3934c",
        "6a82b37dcc704f2f4bf4543f41d15b0a6f801038bc060c2ef8313e613bbce01d",
    ),
    "TypedWitness.PairWitness.claim": (
        "1673760f9b8f4a2522bc7c7cb442eff7c96afaa327cba632244cf53a8da3f9c0",
        "4674ee7c7b94f5b26980ce762a4022a39d0c7bf716f1138f8e580c3ccbc0039c",
    ),
    "TypedWitness.ScalarWitness.claim": (
        "f45ad0b116abaed1e6fe7f318fdc7467943338edad97dbf4f4581253027deda5",
        "1e149dbb57e6f322b76f4fbe0c12b02f715f01d29b813731e8163d13eda1fa69",
    ),
    "OpenZeppelinPort.ConfidentialToken.mint": (
        "1498571af4b221bcacd627cc7b1ddd3f1e64cfb400eeb7a0ac17ee1bbe317e39",
        "9f0be8973ba85c34031a022e20fa90dcda22aaae5475d1fffb6c984b2c6b98c2",
    ),
    "PrivateClaim.claim": (
        "6f0959c8a5310a62cbd4277d04a0725ba7da8273ee1e37ef55942e31dc0bc5ab",
        "1b407887304473edfe0fa0c2a10549a7c7677a9cf946f5ed859de7b8232f57f3",
    ),
    "BoundedScalars.apply": (
        "b51e8782cb0e4d1d6461e986d5e2071ca36796887e63ff5d6110783c1c311125",
        "b556d8de861fa48243f95b24fc60bc0060b1f5b40f57ae625a3460d1a1dad75f",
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
