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
        "156ddd38996e8f6b9b37e5666138d846456427d9bdca63680e2476e7075e228b",
        "6e63f4dab9b6d8e6c1fcc8c322bf33706bd5368cdc43674853f5df164af48e43",
    ),
    "ConstructorPreflight.constructor": (
        "562b62cebc58122210732c49c7da10cc7222c084f9833bb163ffd0dc6163ea7c",
        "8bf624f3c711176d7607fc7e162c027b51fae94564f3ce703976ac0e576052e9",
    ),
    "ConstructorPreflight.inspect": (
        "30d23ced24605f742785b8a5b3e6296b4e02a2079735e1b279fc14b2e56f826e",
        "900a7efb78bca87be96a3f01b10955646e93d3d0b59b1b213fbc105a2e31a0a9",
    ),
    "TypedWitness.PairCallArguments.claim": (
        "dd3e2cc9b3eb0fcd187170cc6c62a3e404d84ceda05d0d4e7961403aa5535bba",
        "a3f790b6ad1e20894fc8f8c1067d5dd2217ec2d370da1ec2eacf6051ed2c3716",
    ),
    "TypedWitness.PairWitness.claim": (
        "8f99fd3ebcf481605165998e79839f9a3793dfaec7ec16217d48608a5854a83d",
        "6950e101cf69853ddcb11218bbe2ef4985bffd29f2dda3f67305752630c09697",
    ),
    "TypedWitness.ScalarWitness.claim": (
        "15ddc76cebd4cc8eba64fb25a3eca93774291c8b82ae4dabe9767098f24572d1",
        "c91a96ce09eab36be00e6dd56bb6c5f4f6c32142cc7bcf331cda65015e071d90",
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


def verify(operation, directory, root=ROOT, *, report_dir=None):
    json_pin, markdown_pin = PINS[operation]
    raw = checked(directory / "proof-profile.json", json_pin,
                       subject=str(Path(report_dir) / "proof-profile.json") if report_dir is not None else None)
    markdown = checked(directory / "proof-profile.md", markdown_pin,
                       subject=str(Path(report_dir) / "proof-profile.md") if report_dir is not None else None)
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
