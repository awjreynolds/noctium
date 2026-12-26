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
SDK = runpy.run_path(str(HERE / "check-sdk-operation-registry.py"))
NAMED = runpy.run_path(str(HERE / "sdk_named_readback.py"))
AGREEMENT = runpy.run_path(str(HERE / "check-sdk-scalar-compiler-agreement.py"))
OPERATION = "TypedWitness.ScalarWitness.claim"
MODEL = "043712de12ccd7628ccbaa1473e393f44726c332a6535e70a133fb68f40e7241"
PROOFS = "cd897c74006e0825a14fdfa596ee12d116304bca46fb73330909825bf1c3ceed"
RETAINED = "docs/development/sdk-scalar-registration.json"
REPORT = "e4cea3058627be2bfc87564498bbd2ca04ba15cacbc3b5ab7d4f30cbea789e2d"
DIAGNOSTIC = b"Scalar registration checked the selected claim, compiled control, five changes and five refusals.\n"
REPLAY_RECEIPT = "docs/development/sdk-scalar-registration-replay.json"
REPLAY_RECEIPT_SHA256 = "5e5fa4f3d6d81012b0b8cfa7bb2d730574f4064c9ddfd699463108c32b49856b"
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
    index, emitted = SDK["emitted_operation"](artifacts, OPERATION)
    if index != 0:
        raise ValueError("wrong registration subject")
    for path, pin in emitted.items():
        check_file(artifacts / path, pin)


def output(command):
    return subprocess.run(command, check=True, stdout=subprocess.PIPE, cwd=ROOT).stdout


def receipt_bytes(operation, entrypoint_index, artifact_sha256, reports, run):
    return NAMED["render"]({"schemaVersion": 2, "operation": operation, **run, **reports,
                            "entrypointIndex": entrypoint_index, "artifactSha256": artifact_sha256})


def check_replay_receipt(root, operation, entrypoint_index, artifact_sha256):
    """Check the retained replay against the operation and artifacts joined by coverage."""
    path = root / REPLAY_RECEIPT
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing regular file {path.name}")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != REPLAY_RECEIPT_SHA256:
        raise ValueError(f"unexpected registration replay receipt {path.name}")
    receipt = json.loads(raw)
    expected = receipt_bytes(operation, entrypoint_index, artifact_sha256, {
        "wrapperReportSha256": WRAPPER["REPORT"],
        "bodyReportSha256": BODY["REPORT"],
        "diagnosticSha256": hashlib.sha256(DIAGNOSTIC).hexdigest(),
        "proofReportSha256": REPORT,
    }, NAMED["run_identity"](path, receipt, ROOT))
    if raw != expected:
        raise ValueError("registration replay receipt does not match the selected evidence")
    return receipt


def replay(directory, artifacts, exporter):
    artifacts = artifacts.resolve()
    directory = directory.resolve()
    run = NAMED["committed_identity"](ROOT)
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
    record = NAMED["render"]({**json.loads(result), "commit": run["commit"]})
    check_inputs(ROOT, artifacts)
    subject = SDK["emitted_operation"](artifacts, OPERATION)
    if NAMED["committed_identity"](ROOT) != run:
        raise ValueError("the checkout changed during the registration replay")
    report = directory / "report.json"
    with report.open("xb") as stream:
        stream.write(record)
    changed = None
    try:
        NAMED["RUN"]["repeated"](report, ROOT / RETAINED)
        reports["proofReportSha256"] = REPORT
    except ValueError as error:
        changed = error
        reports["proofReportSha256"] = hashlib.sha256(record).hexdigest()
    receipt = directory / REPLAY_FILENAME
    with receipt.open("xb") as stream:
        stream.write(receipt_bytes(OPERATION, *subject, reports, run))
    if changed is not None:
        raise changed
    check_replay_receipt(ROOT, OPERATION, *subject)
    NAMED["repeated"](receipt, ROOT / REPLAY_RECEIPT, ROOT)


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: check-sdk-scalar-registration.py DIRECTORY ARTIFACTS LEANEXPORT")
    replay(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
    print("ScalarWitness registration matched both source decoders, compiled claim and kernel replay.")
