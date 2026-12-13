#!/usr/bin/env python3
"""Reproduce the BoundedScalars.apply evidence from reviewed roots and fresh emission."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
PROOFS = ROOT / "scripts/proofs"
FOUNDATION = runpy.run_path(str(PROOFS / "check-foundation-source-profile.py"))
OP = runpy.run_path(str(PROOFS / "check-bounded-scalars-operation.py"))
SOURCE = FOUNDATION["BOUNDED_CHECKER"]
REFERENCE = json.loads((ROOT / "tests/bounded-scalars-audit-evidence.json").read_bytes())
OPERATION_PIN = "29dbd29d163481896ff02ef1c948a91a5242426f8f5d560570e84c8695fcf48d"
SOURCE_PINS = {
    "examples/BoundedScalars.lean": "e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e",
    "proofs/BoundedScalarsVerification.lean": "6bb2fd1d52b8fe7aed49a0f431867741817fdd84001b6f5f5fa16e341b279496",
}
require = FOUNDATION["ARTIFACT_CHECKER"]["require"]


def bind(artifacts: Path, profile: Path) -> dict:
    identity = FOUNDATION["ARTIFACT_CHECKER"]["bind_operation"](
        artifacts, profile, SOURCE["TARGET_PROFILE_SHA256"], "BoundedScalars", "apply")
    require(identity == REFERENCE["operationArtifacts"], "unreviewed native identity")
    return identity


def assemble(source: dict, preservation: dict, identity: dict) -> dict:
    """Join only in-process replay results. The CLI never imports a submitted report."""
    profile, _, _ = FOUNDATION["profile_data"]()
    operation = profile["operations"][1]
    for name, pin in SOURCE_PINS.items():
        require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == pin, f"changed {name}")
    require(source.get("operationArtifacts") == identity == REFERENCE["operationArtifacts"],
            "forged native identity")
    # Reuse the reviewed observer and exact normalized propositions, not the old model pin.
    for key in ("roleRecords", "privacyObservation", "operation", "policy", "functionalProof",
                "privacyProof", "externalModelRoots", "axioms", "targetProfile"):
        require(source.get(key) == REFERENCE[key], f"changed {key}")
    require(source.get("status") == "passed" and source.get("operationSubjectCheckedByKernel") is True
            and source.get("compiledContractVerified") is False
            and source.get("trustedModelSha256") == FOUNDATION["model_pin"](operation),
            "source replay incomplete")
    roles = FOUNDATION["validate_role_records"](
        operation["operation"], source, FOUNDATION["expected_roles"](operation))
    checks = preservation.get("reports", {})
    accepted = checks.get("accepted", {})
    require(preservation.get("status") == "passed" and preservation.get("trustedModelSha256") == OPERATION_PIN
            and preservation.get("compiledContractVerified") is False, "operation replay incomplete")
    expected = {
        "status": "generic-native-state-proofs-checked",
        "soundnessRole": OP["SOUND"], "completenessRole": OP["COMPLETE"],
        "soundnessProof": OP["FIXTURE"] + ".soundness",
        "completenessProof": OP["FIXTURE"] + ".completeness",
        "freshKernelReplay": True, "externalModelPinChecked": True, "trustedModelSha256": OPERATION_PIN,
        "compiledContractVerified": False, "wholeCompilerVerified": False,
        "rawArtifactAuthenticated": False, "nativeImplementationVerified": False,
        "compilerBuildAuthenticated": False, "chainAcceptanceVerified": False,
    }
    for key, value in expected.items():
        require(accepted.get(key) == value and type(accepted[key]) is type(value), f"changed {key}")
    require(accepted.get("axioms") == OP["AXIOMS"], "unexpected operation axioms")
    for control in ("wrongPin", "missing", "swapped", "weakened", "forgedAxiom"):
        require(checks.get(control, {}).get("status") == "rejected", f"missing rejection {control}")
    return {
        "schemaVersion": 1, "operation": operation["operation"], "sourceFiles": SOURCE_PINS,
        "policy": source["policy"], "sourceRoles": roles, "privacy": source["privacyObservation"],
        "preservation": {key: accepted[key] for key in ("soundnessRole", "completenessRole", "axioms")},
        "sha256": {"sourceModel": source["trustedModelSha256"], "sourceProofs": source["proofExportSha256"],
                   "operationModel": OPERATION_PIN, "operationProofs": accepted["proofExportSha256"]},
        "targetProfile": source["targetProfile"], "identity": identity,
        "bindings": {"public": ["expected", "old"], "private": ["left", "right"],
                     "committedReturns": [], "initialCell": "total", "finalValue": "expected"},
        "gates": {"sourcePolicy": "passed", "scopedPrivacy": "passed", "artifactIdentity": "passed",
                  "completeness": "passed", "soundness": "passed", "nativeChecker": "passed",
                  "nativeProof": "missing", "host": "missing", "finalizedLedger": "missing",
                  "wholeCompiler": "missing"},
        "observations": [
            "The optimized relation has 35 instructions. Impact executes eight operations.",
            "Private left and right range from 0 to 255. Public expected and old range from 0 to 510.",
            "Check expected equals left plus right, read total as old, require zero and write expected.",
            "255 + 255 accepts 510 and rejects 509. A nonzero read rejects the next write.",
        ],
        "assumptions": [
            "The host supplies canonical encodings and the actual initial cell.",
            "Both theorems require the executable byte certificate checked during this replay.",
            "Trust the source build, imports, file I/O, SHA-256 and profile selection.",
            "Rust parsing, field arithmetic, VM execution, proving and ledger agreement are external.",
            "Privacy covers successful source executions under the pinned precondition only.",
        ],
    }


def render(report: dict) -> str:
    target = report["targetProfile"]
    lines = [f"# {report['operation']}", "", f"Ledger {target['ledger']} / ZKIR {target['zkir']}", "",
             "## Proof roles", "", f"Policy `{report['policy']}`", ""]
    lines.extend(f"- `{role['proofDeclaration']}` proves `{role['proposition']}`"
                 for role in report["sourceRoles"])
    lines.extend(f"- `{report['preservation'][key]}`" for key in ("completenessRole", "soundnessRole"))
    axioms = ", ".join(f"`{axiom}`" for axiom in report["preservation"]["axioms"])
    lines.extend(["", f"Kernel axioms {axioms}", "", "## Evidence gates", ""])
    lines.extend(f"- `{key}` {value}" for key, value in report["gates"].items())
    lines.extend(["", "## Observations", "",
                  "Public stream `[expected, old]`. Private stream `[left, right]`. No committed return.",
                  "", *(f"- {observation}" for observation in report["observations"]),
                  "", "## Source privacy", "",
                  *(f"- `{key}` {value}" for key, value in report["privacy"].items()),
                  "", "## Assumptions and limits", "",
                  *(f"- {assumption}" for assumption in report["assumptions"]), "", "## SHA-256", ""])
    for name, digest in {**report["sourceFiles"], **report["sha256"]}.items():
        lines.append(f"- `{digest}` `{name}`")
    identity = report["identity"]
    lines.append(f"- `{target['sha256']}` `{target['path']}`")
    for item in [identity["manifest"], *identity["artifacts"]]:
        lines.append(f"- `{item['sha256']}` `{item['file']}`")
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, required=True)
    output = parser.parse_args().output_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        parser.error("use an empty output directory")
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch, prefix="bounded-report.") as temp:
        work = Path(temp)
        subprocess.run(["bash", "tests/scalars/replay-bounded-scalars.sh", "--report-inputs", work],
                       cwd=ROOT, check=True)
        artifacts = work / "artifacts"
        identity = bind(artifacts, ROOT / SOURCE["TARGET_PROFILE"])
        source_path = work / "source.json"
        with source_path.open("wb") as stream:
            subprocess.run([sys.executable, PROOFS / "check-bounded-scalars-audit.py",
                            "--trusted-model-export", work / "source-model.ndjson"],
                           cwd=ROOT, stdout=stream, check=True)
        replay = work / "operation"
        subprocess.run([sys.executable, PROOFS / "check-bounded-scalars-operation.py",
                        "--trusted-model-export", work / "operation-model.ndjson",
                        "--trusted-model-sha256", OPERATION_PIN, "--output-dir", replay], cwd=ROOT, check=True)
        summary = replay / "summary.json"
        report = assemble(json.loads(source_path.read_bytes()), json.loads(summary.read_bytes()), identity)
        subprocess.run([sys.executable, "tests/test_bounded_scalars_report.py", "--artifacts", artifacts,
                        "--source", source_path, "--preservation", summary], cwd=ROOT, check=True)
        (output / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
        (output / "report.md").write_text(render(report))


if __name__ == "__main__":
    main()
