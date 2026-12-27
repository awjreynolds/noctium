#!/usr/bin/env python3
"""Export or replay the two standalone EligibilityEscrow.release source roles.

The export builds the library modules that it reads first, because Lean loads an old one without a
message.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
PROOF_MODULE = "proofs.EligibilityEscrowVerification"
POLICY = "Noctium.EligibilityEscrowVerification.policy"
FUNCTIONAL = "Noctium.EligibilityEscrowVerification.functional"
PRIVACY = "Noctium.EligibilityEscrowVerification.privacy"
OBLIGATION = "Noctium.Verification."
MODEL_ROOTS = (
    OBLIGATION + "FunctionalObligation", OBLIGATION + "PrivacyObligation", POLICY,
    "Noctium.Contract.name", "Noctium.Entrypoint.name",
    "propext", "Classical.choice", "Quot.sound",
)
MODULES = ("examples/EligibilityEscrow", "proofs/EligibilityEscrow",
           "proofs/EligibilityEscrowVerification")


def run(command: list[str], environment: dict[str, str]) -> bytes:
    result = subprocess.run(command, cwd=ROOT, env=environment, stdout=subprocess.PIPE,
                            timeout=300, check=False)
    if result.returncode:
        message = result.stdout.decode(errors="replace").strip()
        raise RuntimeError(f"{command[0]} exited with {result.returncode}\n{message}")
    return result.stdout


def build_library(environment: dict[str, str]) -> None:
    sources = "".join((ROOT / f"{module}.lean").read_text() for module in MODULES)
    modules = sorted(set(re.findall(r"^import (Noctium\.\S+)$", sources, re.MULTILINE)))
    built = subprocess.run(["lake", "build", *modules], cwd=ROOT, env=environment,
                           stdout=sys.stderr, check=False)
    if built.returncode:
        raise RuntimeError("the library modules that the exported files import do not build")


def export(directory: Path, environment: dict[str, str]) -> None:
    build_library(environment)
    experiments = ROOT / "build/experiments"
    experiments.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="escrow-source-imports.", dir=experiments) as path:
        imports = Path(path)
        (imports / "examples").mkdir()
        (imports / "proofs").mkdir()
        lake_path = run(["lake", "env", "printenv", "LEAN_PATH"], environment).decode().strip()
        lean_path = os.pathsep.join((str(imports), lake_path))
        tool = ["lake", "env", "env", f"LEAN_PATH={lean_path}"]
        for module in MODULES:
            output = run([*tool, "lean", "-D", "Elab.async=false", "-o",
                          str(imports / f"{module}.olean"), f"{module}.lean"], environment)
            sys.stderr.buffer.write(output)
        exporter = [*tool, "leanexport", PROOF_MODULE, "--"]
        model = run([*exporter, *MODEL_ROOTS], environment)
        proofs = run([*exporter, FUNCTIONAL, PRIVACY], environment)

    directory.mkdir()
    (directory / "model.ndjson").write_bytes(model)
    (directory / "proofs.ndjson").write_bytes(proofs)


def replay(args: argparse.Namespace, environment: dict[str, str]) -> None:
    command = [sys.executable, "-B", str(ROOT / "scripts/proofs/audit-source-proof.py"),
               "--model-export", str(args.trusted_model_export.resolve()),
               "--proof-export", str(args.proof_export.resolve()),
               "--trusted-model-sha256", args.trusted_model_sha256, "--policy", POLICY,
               "--functional-proof", FUNCTIONAL, "--privacy-proof", PRIVACY]
    output = run(command, environment)
    report = json.loads(output)
    expected = {
        "status": "source-functional-and-scoped-privacy-checked",
        "operation": "EligibilityEscrow.release",
        "policy": POLICY,
        "functionalProof": FUNCTIONAL,
        "privacyProof": PRIVACY,
        "sourceFunctionalChecked": True,
        "sourcePrivacyChecked": True,
        "externalModelPinChecked": True,
        "trustedModelSha256": args.trusted_model_sha256,
        "compiledContractVerified": False,
        "specificationReviewVerified": False,
        "sourceAuthorizationCorrespondenceProved": False,
    }
    for field, value in expected.items():
        actual = report.get(field)
        if type(actual) is not type(value) or actual != value:
            raise ValueError(f"unexpected source audit field {field!r}")
    specification = report["specification"]
    if (specification["privacyScope"], specification["releasePolicy"]) != (
            "successful-only-under-pinned-precondition", "none"):
        raise ValueError("unexpected escrow source privacy scope")
    sys.stdout.buffer.write(output)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subcommands = parser.add_subparsers(dest="command", required=True)
    producer = subcommands.add_parser("export", help="export from fresh author modules")
    producer.add_argument("directory", type=Path, help="new directory for candidate exports")
    auditor = subcommands.add_parser("replay", help="replay data against an independently approved pin")
    auditor.add_argument("--trusted-model-export", type=Path, required=True,
                         help="reviewed model NDJSON")
    auditor.add_argument("--trusted-model-sha256", required=True,
                         help="expected SHA-256 from the independent model review")
    auditor.add_argument("--proof-export", type=Path, required=True)
    args = parser.parse_args()

    environment = os.environ.copy()
    environment.pop("LEAN_PATH", None)
    environment.pop("LEAN_SRC_PATH", None)
    try:
        if args.command == "export":
            export(args.directory, environment)
        else:
            replay(args, environment)
    except (KeyError, OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
