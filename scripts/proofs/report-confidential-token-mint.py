#!/usr/bin/env python3
"""Produce or review a revision-specific, public mint assurance report."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CHECK = runpy.run_path(str(HERE / "check-confidential-token-mint-case.py"))
ROOT = CHECK["ROOT"]
SCHEMA = "noctium-mint-assurance-v1"
JSON_FILE = "mint-assurance.json"
MD_FILE = "mint-assurance.md"
LIMIT = 1 << 20


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def build(evidence):
    """The same validation applies to a live child and a pinned offline record."""
    result = CHECK["validate_full_replay_evidence"](evidence, ROOT)
    public = result["fundedPublicReport"]
    source = CHECK["SOURCE_POLICY"]
    path = source["sourceFile"]
    return {
        "schema": SCHEMA,
        "operation": CHECK["OPERATION"],
        "revision": result["revision"],
        "target": public["profile"],
        "source": {"path": path, "sha256": CHECK["CURRENT_FILE_SHA256"][path]},
        "releaseApproved": False,
        "theorems": [source[key] for key in ("sourceTheorem", "creditTheorem", "processorTheorem")],
        "premises": source["premises"],
        "claims": {
            "modeled-credit": "Under the listed premises, the recipient credit and supply increase equal the mint input.",
            "processor-histories": "Lean and Rust agreed on four memo and epoch histories.",
            "artifact-identity": "Fresh compiler output matched all pinned artifacts and rejected the substitution controls.",
            "funded-localnet": "Two deployments, registration and a linked claimMint and mint call finalized on an isolated development ledger.",
        },
        "openGates": {
            "processor-refinement": "Prove Rust processor agreement beyond the four tested histories.",
            "compiler-preservation": "Extend the checked lowering results to the remaining instruction and contract surface.",
            "authorization": "Specify and prove a production issuance policy for mint.",
            "privacy": "Review disclosure and prove the intended observer limits across host and ledger execution.",
            "independent-review": "Have an independent reviewer reproduce the proof, artifact and ledger checks.",
        },
        "replay": evidence,
    }


def markdown(report):
    replay = report["replay"]
    public = replay["fundedPublicReport"]
    mint = public["operations"][2]
    lines = [
        f'# {report["operation"]}', "",
        "Local replay passed. Release approval is pending.", "",
        f'Revision `{report["revision"]}`', "",
        f'Target `{report["target"]}`', "",
        "## Checked claims", "",
        *[f"- {claim}" for claim in report["claims"].values()], "",
        "## Lean declarations", "",
        *[f"- `{name}`" for name in report["theorems"]], "",
        "## Premises", "",
        *[f"- {premise}" for premise in report["premises"]], "",
        "## Finalized development receipts", "",
        "| Operation | Inclusion block | Finalized block | Transaction ID |",
        "| --- | ---: | ---: | --- |",
    ]
    for name in ("deployToken", "deployCaller", "registerWithKey", "claimMintAndMint"):
        receipt = public["receipts"][name]
        lines.append(f'| {name} | {receipt["inclusionHeight"]} | {receipt["finalizedHeight"]} | '
                     f'`{receipt["transactionId"]}` |')
    lines.extend(["", "## SHA-256 identities", "",
                  f'- Source `{report["source"]["sha256"]}`',
                  f'- Target profile `{mint["profileSha256"]}`',
                  f'- K{mint["k"]} parameters `{mint["srsSha256"]}`',
                  f'- Verifier `{mint["verifierSha256"]}`',
                  f'- Funded report `{public["canonicalReportSha256"]}`'])
    for name, sha in sorted(replay["freshArtifactSha256"].items()):
        lines.append(f"- {name} `{sha}`")
    lines.extend(["", "## Open release requirements", "",
                  *[f"- {repair}" for repair in report["openGates"].values()]])
    return ("\n".join(lines) + "\n").encode()


def publish(directory, report):
    data = encode(report)
    rendered = markdown(report)
    if max(len(data), len(rendered)) > LIMIT:
        raise ValueError("report exceeds size limit")
    directory.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
        staging = Path(tmp) / "report"
        staging.mkdir()
        (staging / JSON_FILE).write_bytes(data)
        (staging / MD_FILE).write_bytes(rendered)
        if directory.exists() or directory.is_symlink():
            raise ValueError("output directory already exists")
        staging.rename(directory)
    return hashlib.sha256(data).hexdigest()


def read(directory, name):
    path = directory / name
    if directory.is_symlink() or path.is_symlink() or not path.is_file():
        raise ValueError("expected a regular report file")
    with path.open("rb") as stream:
        data = stream.read(LIMIT + 1)
    if len(data) > LIMIT:
        raise ValueError("oversized report")
    return data


def review(directory, pin):
    data = read(directory, JSON_FILE)
    if hashlib.sha256(data).hexdigest() != pin:
        raise ValueError("report digest mismatch")
    submitted = json.loads(data, object_pairs_hook=CHECK["unique_object"])
    if not isinstance(submitted, dict) or "replay" not in submitted:
        raise ValueError("missing replay")
    report = build(submitted["replay"])
    if data != encode(report) or read(directory, MD_FILE) != markdown(report):
        raise ValueError("report differs from checked evidence")
    return report


def check_destination(directory):
    if directory.exists() or directory.is_symlink():
        raise ValueError("output directory already exists")
    target = directory.resolve() / JSON_FILE
    if target.is_relative_to(ROOT):
        relative = target.relative_to(ROOT)
        if relative.parts[0] == ".git" or any(
            subprocess.run(["git", "check-ignore", "-q", "--", str(relative.with_name(name))],
                           cwd=ROOT).returncode != 0 for name in (JSON_FILE, MD_FILE)
        ):
            raise ValueError("choose an ignored output directory or a path outside the checkout")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--full", action="store_true", help="launch the isolated local funded replay")
    mode.add_argument("--verify-sha256", help="review a trusted digest on the same clean revision")
    args = parser.parse_args()
    try:
        CHECK["validate_case"](CHECK["load_report"](CHECK["REPORT"]), ROOT)
        if args.full:
            check_destination(args.directory)
            runner = runpy.run_path(str(HERE / "replay-confidential-token-mint-case.py"))
            try:
                evidence = runner["replay"](full=True)
            except runner["ReplayError"] as exc:
                raise ValueError(f"replay failed at {exc.step}") from exc
            report = build(evidence)
            pin = publish(args.directory, report)
        else:
            pin = args.verify_sha256
            report = review(args.directory, pin)
    except (OSError, ValueError, TypeError, KeyError, RecursionError, CHECK["CaseError"]) as exc:
        print(json.dumps({"status": "rejected", "reason": str(exc)}, sort_keys=True))
        return 1
    print(json.dumps({"status": "generated" if args.full else "reviewed",
                      "revision": report["revision"], "sha256": pin,
                      "releaseApproved": False}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
