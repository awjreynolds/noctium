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
MODEL = "9781b8329177870fc32a9052fcd0423dac4a407d4f361cb164bbd8522fb99070"
PROOFS = "e29ce20992e562ad44610a80ad4b1ebc20d3b6ee66f037bed774d87537c9b8cf"
RETAINED = "docs/development/sdk-scalar-registration.json"
REPORT = "43b14c561b29ee1d6d485a2156a18ae312d705783619ba21f6f28f40ea254c28"
DIAGNOSTIC = b"Scalar registration checked the selected claim, compiled control, five changes and five refusals.\n"
REPLAY_RECEIPT = "docs/development/sdk-scalar-registration-replay.json"
REPLAY_RECEIPT_SHA256 = runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-registrations")["sdk-scalar-registration-replay"]
REPLAY_FILENAME = "replay.json"
PARTS = runpy.run_path(str(Path(__file__).with_name("divided_inputs.py")))
INPUTS = {
    RETAINED: REPORT,
    "proofs/SDKScalarRegistrationModel.lean":
        "c8777c99487fd57f8a3d02cb63c4fa5d0f142977fe7e9a21f31fcca3be1d7f44",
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
        "ff25b962e06ba8b459cb9bfc589e74fa50bc536c83c623fbb4ec459501655985",
    "Noctium/Backend/Zkir/BindingCapacity.lean":
        "65de43e93eb3adf73aa660437bce6b9fc50f4838bc570da3de386147b548b5a7",
    "Noctium/Backend/Zkir/Bytes.lean":
        "2f802aa9bde87a1b6a24dc4f1719c1d4a6ac069a3cb2accda92fa219208d8428",
    "Noctium/Backend/Zkir/BytesCapacity.lean":
        "20ca1bec1ff3d83c49bd709c93a10d2d359c04c9a901f880d58503c69f29247e",
    "Noctium/Backend/Zkir/BytesExpressionCapacity.lean":
        "1a3c527a704fd831e771148f3ed302490cde2325421361be77ddf61253993c19",
    "Noctium/Backend/Zkir/Checks.lean":
        "e3af193b2e9e4a339bef00dde9d182953d6b9922462887afae0f00e497a353d8",
    "Noctium/Backend/Zkir/Circuit.lean":
        "eec296dfbcc54ace7c77fb6ef302cb8f6768183b759f1ad88f956035657af6d6",
    "Noctium/Backend/Zkir/Digests.lean":
        "6412e8e23e9e2f7efa1a8eae56e56f05e4a9916b3ef367a5e8dca1b43c746700",
    "Noctium/Backend/Zkir/Expression.lean":
        "1336449a4bf86f2c8f01c0b82674c635c40a228e62d2830b504c8b5dd7fe88b8",
    "Noctium/Backend/Zkir/ExpressionCapacity.lean":
        "bb47e7d24ba0a7d1586c2368796496a54686fc3ad5a618619f573e40f0b9f9d5",
    "Noctium/Backend/Zkir/ForeignCapacity.lean":
        "c479d6370eafc77a453e87b53ca289e2bb1f78ca3e1a384fc65724c76f95dda8",
    "Noctium/Backend/Zkir/Inputs.lean":
        "660f8a0ddc84f07573ed396b0d78544e1b5be7913d87aff7018fc1522ff143a3",
    "Noctium/Backend/Zkir/Ledger.lean":
        "4ed69a02b2796f50b11b5c2c2f8074fca508fc76770293da65e9d4cfe40a6e8e",
    "Noctium/Backend/Zkir/Outputs.lean":
        "4892ed1365f97a339b75d15ef9745aff6145844a7667afd79a307e76868e2b22",
    "Noctium/Backend/Zkir/PointCapacity.lean":
        "2dcc0deb9ae8221d3f6037811a33c4057e7afb3240abbb9fcfed48694729803d",
    "Noctium/Backend/Zkir/Rewrites.lean":
        "71979db508dea01d954bf94610584401ce051e88f60905e224ba2504bd712013",
    "Noctium/Backend/Zkir/ScalarCapacity.lean":
        "ef291757e0b1adc7340c29498fd5e64c77ed409b72e2744b7a27e3981f2c4f52",
    "Noctium/Backend/Zkir/ScalarExpressionCapacity.lean":
        "99b1531d27f5ca2006cb1dba69e79f67be5a19098b2fef28491ad0419ad02d00",
    "Noctium/Backend/Zkir/Scalars.lean":
        "f6ccefd14ba7013d9279e6b0ed99defdddfe689db3e053b264b941501838061f",
    "Noctium/Backend/Zkir/State.lean":
        "618b080b1d50575669b2c2b6ea6766a9ae18eee371d8947116dea1ec5bec056b",
    "proofs/SDKScalarControl.lean":
        "e3ba5b70213121125ad74273e825c9be2eeb7580e0df05f1b7c050d0e294e5bb",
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
    PARTS["check_parts"](root, INPUTS)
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
    return validate_receipt(path, raw, operation, entrypoint_index, artifact_sha256)


def validate_receipt(path, raw, operation, entrypoint_index, artifact_sha256):
    receipt = json.loads(raw)
    expected = receipt_bytes(operation, entrypoint_index, artifact_sha256, {
        "wrapperReportSha256": WRAPPER["REPORT"],
        "bodyReportSha256": BODY["REPORT"],
        "diagnosticSha256": hashlib.sha256(DIAGNOSTIC).hexdigest(),
        "proofReportSha256": REPORT,
    }, NAMED["run_identity"](path, receipt, ROOT))
    def compare(actual, selected, field):
        if isinstance(selected, dict):
            if type(actual) is not dict or actual.keys() != selected.keys():
                raise ValueError(f"registration selected evidence: {field} fields")
            for key, value in selected.items():
                compare(actual[key], value, f"{field}.{key}")
        elif NAMED["render"](actual) != NAMED["render"](selected):
            raise ValueError(f"registration selected evidence: {field}")

    compare(receipt, json.loads(expected), "receipt")
    if raw != expected:
        raise ValueError("registration selected evidence: canonical bytes")
    return receipt


def replay(directory, artifacts, exporter, *, produce=False):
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
    if produce:
        if NAMED["run_identity"](receipt, json.loads(receipt.read_bytes()), ROOT) != run:
            raise ValueError("registration receipt names another run")
        return
    check_replay_receipt(ROOT, OPERATION, *subject)
    NAMED["repeated"](receipt, ROOT / REPLAY_RECEIPT, ROOT)


if __name__ == "__main__":
    produce = len(sys.argv) == 5 and sys.argv[4] == "--produce"
    if len(sys.argv) != 4 and not produce:
        raise SystemExit("usage: check-sdk-scalar-registration.py DIRECTORY ARTIFACTS LEANEXPORT")
    replay(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], produce=produce)
    print("ScalarWitness registration matched both source decoders, compiled claim and kernel replay.")
