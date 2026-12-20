"""Check the compiled ScalarWitness registration and replay its fixed theorem.

The kernel checks a conditional equivalence. The source decoders and the
registration driver must also succeed on this build before recording evidence.
"""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BODY = runpy.run_path(str(HERE / "check-sdk-scalar-body.py"))
WRAPPER = BODY["WRAPPER"]
AGREEMENT = runpy.run_path(str(HERE / "check-sdk-scalar-compiler-agreement.py"))
MODEL = "234ae18d5b93aad24a8eb3cd7adce3a5626a8131f7b129ac3e9f0711f5e5c315"
PROOFS = "3b429698ba2cde8dd83f0316c1279c651d63b1105e6af90cd6c8823b4b497f93"
RETAINED = "docs/development/sdk-scalar-registration.json"
REPORT = "fc185bd289cc35e843c647e9e7d11d7c319cb2219e6b02edb20eae2c050323ec"
DIAGNOSTIC = b"Scalar registration checked the selected claim, compiled control, five changes and five refusals.\n"
REPLAY_RECEIPT = "docs/development/sdk-scalar-registration-replay.json"
REPLAY_RECEIPT_SHA256 = "408a3ad8f53c8fa65f025cc31f6340698b085778a859952bb75dcb734d57cfd0"
REPLAY_FILENAME = "replay.json"
INPUTS = {
    RETAINED: REPORT,
    "proofs/SDKScalarRegistrationModel.lean":
        "e7fc4f3087bcb49842c87c8309299c6e15c90bc4c7ea965753e292507bba45a1",
    "proofs/SDKScalarRegistration.lean":
        "ca81e7769d63295a6ed56a51149e23709f25a7458d7b4c78b6d02b758e3f3e1c",
    "scripts/proofs/SDKScalarRegistration.lean":
        "4c8288afc289adebd7341bca4c006b601ea58c618520383ecc106c5b5f2dcb92",
    "scripts/proofs/AuditSDKScalarRegistration.lean":
        "5ba8b60f77676ca214e7cb40bed1dc487ae095738c884cea7e337df5d4893152",
    "scripts/proofs/audit-sdk-scalar-registration.py":
        "056f5e64ada1eadc8c9d992c1cb78e450252440e81b13dea2c72e07dca7a2e49",
    "Noctium/Verification/GenericStateExportAudit.lean":
        "af435a7064882fa2a0a0b6f98fc8737d5e4d6bd9ffffa1b6560918e18d04c56f",
    "Noctium/Backend/Zkir.lean":
        "d3936697b0fa478cdf88b66d8bb4ec0a59ed910c9d92878d69de2694cc0c837e",
    "proofs/SDKScalarControl.lean":
        "00276cb195d05619a3f681ba8ce98fa6165ac3c28b645e9728bb0a8a3b90bb3e",
    "proofs/SDKScalarControlElaboration.lean":
        "7ac11b8520bd96fce18b270f86d2d79240d5c00c5e8f5b1f52a001b150d011ea",
}


def check_file(path, pin):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing regular file {path.name}")
    with path.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != pin:
            raise ValueError(f"unexpected registration input {path.name}")


def check_inputs(root, artifacts):
    BODY["check_inputs"](root)
    AGREEMENT["check_inputs"](root)
    for path, pin in INPUTS.items():
        check_file(root / path, pin)
    edition = json.loads((root / BODY["EDITION"]).read_bytes())
    if (edition["operation"], edition["entrypointIndex"]) != ("TypedWitness.ScalarWitness.claim", 0):
        raise ValueError("wrong registration subject")
    for path, pin in edition["artifacts"]["sha256"].items():
        check_file(artifacts / path, pin)


def output(command):
    return subprocess.run(command, check=True, stdout=subprocess.PIPE, cwd=ROOT).stdout


def receipt_bytes(operation, entrypoint_index, artifact_sha256, reports):
    receipt = {"schemaVersion": 1, "operation": operation, "entrypointIndex": entrypoint_index,
               "artifactSha256": artifact_sha256, **reports}
    return (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode("utf-8")


def check_replay_receipt(root, operation, entrypoint_index, artifact_sha256):
    """Check the retained replay against the operation and artifacts joined by coverage."""
    path = root / REPLAY_RECEIPT
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing regular file {path.name}")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != REPLAY_RECEIPT_SHA256:
        raise ValueError(f"unexpected registration replay receipt {path.name}")
    expected = receipt_bytes(operation, entrypoint_index, artifact_sha256, {
        "wrapperReportSha256": WRAPPER["REPORT"],
        "bodyReportSha256": BODY["REPORT"],
        "diagnosticSha256": hashlib.sha256(DIAGNOSTIC).hexdigest(),
        "proofReportSha256": REPORT,
    })
    if raw != expected:
        raise ValueError("registration replay receipt does not match the selected evidence")
    return json.loads(raw)


def replay(directory, artifacts, exporter):
    artifacts = artifacts.resolve()
    directory = directory.resolve()
    check_inputs(ROOT, artifacts)
    lean = ["lean", "-DElab.async=false", "-DwarningAsError=true"]
    reports = {}
    for suffix, checker, field in (("SourceReconstruction", WRAPPER, "wrapperReportSha256"),
                                   ("Body", BODY, "bodyReportSha256")):
        result = output([*lean, f"scripts/proofs/SDKScalar{suffix}.lean"])
        reports[field] = hashlib.sha256(result).hexdigest()
        if reports[field] != checker["REPORT"]:
            raise ValueError(f"unexpected syntax report {suffix}")
    diagnostic = output([*lean, "--run", "scripts/proofs/SDKScalarRegistration.lean", str(artifacts)])
    if diagnostic != DIAGNOSTIC:
        raise ValueError("registration driver did not confirm the compiled claim")
    reports["diagnosticSha256"] = hashlib.sha256(diagnostic).hexdigest()

    model, proof = directory / "model.ndjson", directory / "proof.ndjson"
    for path, module, roots, pin in (
        (model, "proofs.SDKScalarRegistrationModel",
         ["Noctium.SDKScalarRegistration.Preservation", "propext", "Classical.choice", "Quot.sound"], MODEL),
        (proof, "proofs.SDKScalarRegistration", ["Noctium.SDKScalarRegistration.preservation"], PROOFS),
    ):
        with path.open("xb") as stream:
            subprocess.run([exporter, module, "--", *roots], check=True, stdout=stream, cwd=ROOT)
        check_file(path, pin)
    result = output([sys.executable, "-B", "scripts/proofs/audit-sdk-scalar-registration.py",
                     "--model-export", str(model), "--trusted-model-sha256", MODEL,
                     "--proof-export", str(proof)])
    reports["proofReportSha256"] = hashlib.sha256(result).hexdigest()
    if reports["proofReportSha256"] != REPORT:
        raise ValueError("unexpected registration proof report")
    check_inputs(ROOT, artifacts)
    edition = json.loads((ROOT / BODY["EDITION"]).read_bytes())
    receipt = receipt_bytes(edition["operation"], edition["entrypointIndex"],
                            edition["artifacts"]["sha256"], reports)
    if hashlib.sha256(receipt).hexdigest() != REPLAY_RECEIPT_SHA256:
        raise ValueError("unexpected registration replay receipt")
    with (directory / "report.json").open("xb") as stream:
        stream.write(result)
    with (directory / REPLAY_FILENAME).open("xb") as stream:
        stream.write(receipt)


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: check-sdk-scalar-registration.py DIRECTORY ARTIFACTS LEANEXPORT")
    replay(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
    print("ScalarWitness registration matched both source decoders, compiled claim and kernel replay.")
