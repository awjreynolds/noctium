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
PAIR_SOURCE = SOURCE_AGREEMENT["PROFILES"]["pair-source"]
PROVIDER = runpy.run_path(str(HERE / "check-sdk-pair-provider.py"))
VERIFY = SOURCE_AGREEMENT["VERIFY"]
digest = SDK["digest"]

OPERATIONS = ("TypedWitness.PairWitness.claim", "TypedWitness.PairCallArguments.claim")
SCOPE = "pair-registration"
SOURCE = "proofs/SDKPairRegistration.lean"
SOURCE_SHA256 = "f48c4ef4e372130e6f062c2984cbbd21e485b63fc55c391bb79e3c8507f08938"
FRAME, FRAME_SHA256 = PAIR_SOURCE["FRAME"], PAIR_SOURCE["FRAME_SHA256"]
DRIVER = "scripts/proofs/SDKPairRegistration.lean"
RETAINED = "docs/development/sdk-pair-registration.json"
REPORT = "6c71628ae4023a9508c9c02fc5afb33c22740128f39d0c664006bc4b66bf5e4a"
MODEL = VERIFY["MODEL"]
PROOFS = "4154da8cc0a95f2651eb9c53894fd184c4e9d8be323b3f2147024c6a1ab46698"
REPLAY_RECEIPT = "docs/development/sdk-pair-registration-replay.json"
REPLAY_RECEIPT_SHA256 = "df8ffe644abff8da6cc65db94175e0d767261ce9208c0069b484663b034dc036"
REPLAY_FILENAME = "replay.json"
DIAGNOSTIC = b"Pair registration checked both claims, compiled controls, five changes and four refusals.\n"
SUPPORT = {
    **PAIR_SOURCE["SUPPORT"],
    PAIR_SOURCE["SOURCE"]: PAIR_SOURCE["SOURCE_SHA256"],
    PAIR_SOURCE["RETAINED"]: PAIR_SOURCE["REPORT"],
    PROVIDER["SOURCE"]: PROVIDER["SOURCE_SHA256"],
    PROVIDER["FRAME"]: PROVIDER["FRAME_SHA256"],
    PROVIDER["RETAINED"]: PROVIDER["REPORT"],
    "proofs/SDKPairWitnessControl.lean": PROVIDER["SUPPORT"]["proofs/SDKPairWitnessControl.lean"],
    DRIVER: "a21276270835f31556d27d03abcbb115acbeac419510fd470f3bf90f88537ef2",
    "Noctium/Witness.lean": "cafec0e8da5ef94cbca7fff2a58482b8173031a5d7622f18e356b7bb6ef4b8b2",
    "Noctium/Backend/Zkir.lean": "d3936697b0fa478cdf88b66d8bb4ec0a59ed910c9d92878d69de2694cc0c837e",
    "scripts/proofs/AuditObserverExport.lean": "91d97e666b1942e85298925d96426c6136bfc735df5f54d3ac3b3d59061bc8f6",
    "Noctium/Verification/GenericStateExportAudit.lean": "af435a7064882fa2a0a0b6f98fc8737d5e4d6bd9ffffa1b6560918e18d04c56f",
}


def check_inputs(root):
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


def receipt_bytes(artifact_sha256_by_operation, source_report_sha256, diagnostic_sha256, proof_report_sha256):
    receipt = {
        "schemaVersion": 1,
        "registrySha256": SDK["registry_pin"],
        "operations": {
            operation: {"entrypointIndex": 0, "artifactSha256": artifacts}
            for operation, artifacts in artifact_sha256_by_operation.items()
        },
        "sourceReportSha256": source_report_sha256,
        "diagnosticSha256": diagnostic_sha256,
        "proofReportSha256": proof_report_sha256,
    }
    return (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode("utf-8")


def check_replay_receipt(root, artifact_sha256_by_operation):
    """Check the retained receipt and join both complete operation artifact maps."""
    path = root / REPLAY_RECEIPT
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing regular file {path.name}")
    raw = path.read_bytes()
    if digest(raw) != REPLAY_RECEIPT_SHA256:
        raise ValueError("unexpected pair registration replay receipt")
    expected = receipt_bytes(artifact_sha256_by_operation, PAIR_SOURCE["REPORT"], digest(DIAGNOSTIC), REPORT)
    if raw != expected:
        raise ValueError("pair registration replay receipt does not match the selected artifacts")
    return json.loads(raw)


def replay(directory, artifacts, exporter):
    directory = directory.resolve()
    artifacts = artifacts.absolute()
    check_inputs(ROOT)
    snapshot = artifact_snapshot(artifacts)
    check_replay_receipt(ROOT, snapshot)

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
    receipt = receipt_bytes(artifact_snapshot(artifacts), syntax_pin, digest(diagnostic), verified_report)
    if digest(receipt) != REPLAY_RECEIPT_SHA256:
        raise ValueError("unexpected pair registration replay receipt")
    with (directory / REPLAY_FILENAME).open("xb") as stream:
        stream.write(receipt)


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: check-sdk-pair-registration.py DIRECTORY ARTIFACTS LEANEXPORT")
    replay(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
    print("Pair registration matched both compiled claims and kernel replay.")
