"""Replay the pair compiler registration and audit its three theorem roots."""
import json
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SDK = runpy.run_path(str(HERE / "check-sdk-operation-registry.py"))
SOURCE_AGREEMENT = runpy.run_path(str(HERE / "check-sdk-source-agreement.py"))
NAMED = runpy.run_path(str(HERE / "sdk_named_readback.py"))
PAIR_SOURCE = SOURCE_AGREEMENT["PROFILES"]["pair-source"]
PROVIDER = runpy.run_path(str(HERE / "check-sdk-pair-provider.py"))
VERIFY = SOURCE_AGREEMENT["VERIFY"]
digest = SDK["digest"]

OPERATIONS = ("TypedWitness.PairWitness.claim", "TypedWitness.PairCallArguments.claim")
SCOPE = "pair-registration"
SOURCE = "proofs/SDKPairRegistration.lean"
SOURCE_SHA256 = "edca3e019973e68329d33903fa6c7c4d0a36c6921133b55a2bc0c9ba4df07233"
FRAME, FRAME_SHA256 = PAIR_SOURCE["FRAME"], PAIR_SOURCE["FRAME_SHA256"]
DRIVER = "scripts/proofs/SDKPairRegistration.lean"
RETAINED = "docs/development/sdk-pair-registration.json"
REPORT = "9513a8e453799a6d24d1c9ca84c2c59b881967b1e57eb8bf42fa9016b551e852"
MODEL = VERIFY["MODEL"]
PROOFS = "3c36bfc2ca845b604a9eb72759cda395f6ce7de089e582dba1620683e6673835"
REPLAY_RECEIPT = "docs/development/sdk-pair-registration-replay.json"
REPLAY_RECEIPT_SHA256 = runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-registrations")["sdk-pair-registration-replay"]
REPLAY_FILENAME = "replay.json"
DIAGNOSTIC = b"Pair registration checked both claims, compiled controls, five changes and four refusals.\n"
PARTS = runpy.run_path(str(Path(__file__).with_name("divided_inputs.py")))
SUPPORT = {
    **PAIR_SOURCE["SUPPORT"],
    PAIR_SOURCE["SOURCE"]: PAIR_SOURCE["SOURCE_SHA256"],
    PAIR_SOURCE["RETAINED"]: PAIR_SOURCE["REPORT"],
    PROVIDER["SOURCE"]: PROVIDER["SOURCE_SHA256"],
    PROVIDER["FRAME"]: PROVIDER["FRAME_SHA256"],
    PROVIDER["RETAINED"]: PROVIDER["REPORT"],
    "proofs/SDKPairWitnessControl.lean": PROVIDER["SUPPORT"]["proofs/SDKPairWitnessControl.lean"],
    DRIVER: "a21276270835f31556d27d03abcbb115acbeac419510fd470f3bf90f88537ef2",
    "Noctium/Witness.lean": "8d5cdd7aa0ddd19a04ef98a83d33ebb37899ceafe70aa2ff42a36648e2c2ab3d",
    "Noctium/Witness/Ledger.lean": "af3eee85adb149fcfe115bfbfe825e2656ae11f084d015deb9f370bc4c9087f2",
    "Noctium/Backend/Zkir.lean": "ff25b962e06ba8b459cb9bfc589e74fa50bc536c83c623fbb4ec459501655985",
    "Noctium/Backend/Zkir/BindingCapacity.lean": "65de43e93eb3adf73aa660437bce6b9fc50f4838bc570da3de386147b548b5a7",
    "Noctium/Backend/Zkir/Bytes.lean": "2f802aa9bde87a1b6a24dc4f1719c1d4a6ac069a3cb2accda92fa219208d8428",
    "Noctium/Backend/Zkir/BytesCapacity.lean": "20ca1bec1ff3d83c49bd709c93a10d2d359c04c9a901f880d58503c69f29247e",
    "Noctium/Backend/Zkir/BytesExpressionCapacity.lean": "1a3c527a704fd831e771148f3ed302490cde2325421361be77ddf61253993c19",
    "Noctium/Backend/Zkir/Checks.lean": "e3af193b2e9e4a339bef00dde9d182953d6b9922462887afae0f00e497a353d8",
    "Noctium/Backend/Zkir/Circuit.lean": "eec296dfbcc54ace7c77fb6ef302cb8f6768183b759f1ad88f956035657af6d6",
    "Noctium/Backend/Zkir/Digests.lean": "6412e8e23e9e2f7efa1a8eae56e56f05e4a9916b3ef367a5e8dca1b43c746700",
    "Noctium/Backend/Zkir/Expression.lean": "1336449a4bf86f2c8f01c0b82674c635c40a228e62d2830b504c8b5dd7fe88b8",
    "Noctium/Backend/Zkir/ExpressionCapacity.lean": "bb47e7d24ba0a7d1586c2368796496a54686fc3ad5a618619f573e40f0b9f9d5",
    "Noctium/Backend/Zkir/ForeignCapacity.lean": "c479d6370eafc77a453e87b53ca289e2bb1f78ca3e1a384fc65724c76f95dda8",
    "Noctium/Backend/Zkir/Inputs.lean": "660f8a0ddc84f07573ed396b0d78544e1b5be7913d87aff7018fc1522ff143a3",
    "Noctium/Backend/Zkir/Ledger.lean": "4ed69a02b2796f50b11b5c2c2f8074fca508fc76770293da65e9d4cfe40a6e8e",
    "Noctium/Backend/Zkir/Outputs.lean": "4892ed1365f97a339b75d15ef9745aff6145844a7667afd79a307e76868e2b22",
    "Noctium/Backend/Zkir/PointCapacity.lean": "2dcc0deb9ae8221d3f6037811a33c4057e7afb3240abbb9fcfed48694729803d",
    "Noctium/Backend/Zkir/Rewrites.lean": "71979db508dea01d954bf94610584401ce051e88f60905e224ba2504bd712013",
    "Noctium/Backend/Zkir/ScalarCapacity.lean": "ef291757e0b1adc7340c29498fd5e64c77ed409b72e2744b7a27e3981f2c4f52",
    "Noctium/Backend/Zkir/ScalarExpressionCapacity.lean": "99b1531d27f5ca2006cb1dba69e79f67be5a19098b2fef28491ad0419ad02d00",
    "Noctium/Backend/Zkir/Scalars.lean": "f6ccefd14ba7013d9279e6b0ed99defdddfe689db3e053b264b941501838061f",
    "Noctium/Backend/Zkir/State.lean": "618b080b1d50575669b2c2b6ea6766a9ae18eee371d8947116dea1ec5bec056b",
    "scripts/proofs/AuditObserverExport.lean": "91d97e666b1942e85298925d96426c6136bfc735df5f54d3ac3b3d59061bc8f6",
    "Noctium/Verification/GenericStateExportAudit.lean": "af435a7064882fa2a0a0b6f98fc8737d5e4d6bd9ffffa1b6560918e18d04c56f",
}


def check_inputs(root):
    PARTS["check_parts"](root, SUPPORT)
    for path, pin in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        file = root / path
        if file.is_symlink() or not file.is_file():
            raise ValueError(f"missing regular file {file.name}")
        VERIFY["check"](file, pin)


def artifact_snapshot(directory):
    def hash_artifact(name):
        _, content = SDK["ART"]["safe_artifact"](directory, name, "pair_registration_artifact")
        return digest(content)

    manifest = hash_artifact("noctium.json")
    return {
        operation: {"noctium.json": manifest, **{
            name: hash_artifact(name)
            for name in (f"bindings/typescript/{operation}.ts", operation + ".impact.json",
                         operation + ".zkir", operation + ".witness.json", operation + ".witness.control.json")
        }}
        for operation in OPERATIONS
    }


def receipt_bytes(artifact_sha256_by_operation, reports, run):
    return NAMED["render"]({
        "schemaVersion": 2,
        **run,
        **reports,
        "registrySha256": SDK["registry_pin"],
        "operations": {
            operation: {"entrypointIndex": 0, "artifactSha256": artifacts}
            for operation, artifacts in artifact_sha256_by_operation.items()
        },
    })


def check_replay_receipt(root, artifact_sha256_by_operation):
    """Check the retained receipt and join both complete operation artifact maps."""
    path = root / REPLAY_RECEIPT
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing regular file {path.name}")
    raw = path.read_bytes()
    if digest(raw) != REPLAY_RECEIPT_SHA256:
        raise ValueError("unexpected pair registration replay receipt")
    return validate_receipt(path, raw, artifact_sha256_by_operation)


def validate_receipt(path, raw, artifact_sha256_by_operation):
    receipt = json.loads(raw)
    expected = receipt_bytes(artifact_sha256_by_operation, {
        "sourceReportSha256": PAIR_SOURCE["REPORT"],
        "diagnosticSha256": digest(DIAGNOSTIC),
        "proofReportSha256": REPORT,
    }, NAMED["run_identity"](path, receipt, ROOT))
    if raw != expected:
        raise ValueError("pair registration replay receipt does not match the selected artifacts")
    return receipt


def replay(directory, artifacts, exporter, *, produce=False):
    directory = directory.resolve()
    artifacts = artifacts.absolute()
    run = NAMED["committed_identity"](ROOT)
    check_inputs(ROOT)
    snapshot = artifact_snapshot(artifacts)

    lean = ["lean", "-DElab.async=false", "-DwarningAsError=true"]
    target = directory.parent / "imports" / Path(SOURCE).with_suffix(".olean")
    with (directory / "report.json").open("xb") as stream:
        subprocess.run([*lean, "-o", target, SOURCE], cwd=ROOT, stdout=stream, check=True)
    syntax = subprocess.run([*lean, PAIR_SOURCE["DRIVER"]], cwd=ROOT, stdout=subprocess.PIPE, check=True).stdout
    syntax_pin = digest(syntax)
    if syntax_pin != PAIR_SOURCE["REPORT"]:
        raise ValueError("unexpected pair source syntax report")
    diagnostic = subprocess.run([*lean, "--run", DRIVER, artifacts], cwd=ROOT,
                                stdout=subprocess.PIPE, check=True).stdout
    if diagnostic != DIAGNOSTIC:
        raise ValueError("registration driver did not confirm both compiled pair claims")
    VERIFY["audit_report"](directory, exporter, module="proofs.SDKPairRegistration", stem=SCOPE,
                           report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)

    check_inputs(ROOT)
    verified_report = digest((directory / "report.json").read_bytes())
    if verified_report != REPORT:
        raise ValueError("the pair registration proof report changed after its audit")
    if artifact_snapshot(artifacts) != snapshot:
        raise ValueError("the artifacts changed during the pair registration replay")
    if NAMED["committed_identity"](ROOT) != run:
        raise ValueError("the checkout changed during the pair registration replay")
    receipt = directory / REPLAY_FILENAME
    with receipt.open("xb") as stream:
        stream.write(receipt_bytes(snapshot, {
            "sourceReportSha256": syntax_pin,
            "diagnosticSha256": digest(diagnostic),
            "proofReportSha256": verified_report,
        }, run))
    if produce:
        if NAMED["run_identity"](receipt, json.loads(receipt.read_bytes()), ROOT) != run:
            raise ValueError("registration receipt names another run")
        return
    check_replay_receipt(ROOT, snapshot)
    NAMED["repeated"](receipt, ROOT / REPLAY_RECEIPT, ROOT)


if __name__ == "__main__":
    produce = len(sys.argv) == 5 and sys.argv[4] == "--produce"
    if len(sys.argv) != 4 and not produce:
        raise SystemExit("usage: check-sdk-pair-registration.py DIRECTORY ARTIFACTS LEANEXPORT")
    replay(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], produce=produce)
    print("Pair registration matched both compiled claims and kernel replay.")
