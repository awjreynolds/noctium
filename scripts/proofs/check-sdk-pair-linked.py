"""Replay the decoded caller preimage and callee source correspondence."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKPairLinkedFrame.lean"
SOURCE_SHA256 = "59d1d16fbca19b7e809c42234bfd1493973609040ccd6fe6ef9558e8e7dd5d49"
FRAME = "proofs/SDKPairNativeJoin.lean"
FRAME_SHA256 = "da3a55b112b561f8c6b0dba19e447ca93969c907c39e9d3e48b53ba09ea8afdc"
SUPPORT = {
    "proofs/SDKPairArgumentsFrame.lean":
        "6528bde7d9ee5e0c3679ef4ebdaa574ffe261e46c269d3e5f69eccf09d4e248f",
    "proofs/SDKPairArgumentsElaboration.lean":
        "f0b3d803a3721d4ee2e3caf3557e2edc847d519567eecd9199aca45010a2a519",
    "proofs/SDKPairWitnessElaboration.lean":
        "fbe19dbaddf8b5df2b37fb76654a5a7e94a2dec9bbd8da2bb326641555100e6c",
    "proofs/SDKPairArgumentsReconstruction.lean":
        "081de1e3c90a4c5dd07b680e8036f0cb6fcb417c0fee51a2e49e2378eb653091",
    "proofs/SDKPairCallerReconstruction.lean":
        "5925810a63b87a38d1a1540888c4d9c6702be470b7474ae87c9ddc2f80e2735d",
    "proofs/SDKPairComposition.lean":
        "2e4dd459f3f56f12b3c696c33b60071be04ecf5d1f24f07ae019bdf8ed8ddc4e",
    "proofs/SDKCallerObservers.lean":
        "a31ac546d2a95619285b78e095dd9fe504581b0de467316fbcb50f3238fe3a6c",
    "scripts/proofs/SDKPairLinkedFrameControls.lean":
        "1f573ed9a415f2617d1316234fdce9ba70246f533bf7495a4abb70c2cef6fc6e",
}
RETAINED = "docs/development/sdk-pair-linked.json"
REPORT = "ae0d10185269238af6a3b5c467679ed86e567d5f0244182090f97223bba5c978"
PROOFS = "7c826ccb74d90beec9d7eba4a0118cae3d77234f1be1d27fc32268363bf23325"


def check_inputs():
    root = Path(__file__).resolve().parents[2]
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    check_inputs()
    VERIFIER["audit_report"](directory, exporter, module="proofs.SDKPairLinkedFrame",
                             stem="pair-linked", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    check_inputs()


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-pair-linked.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
