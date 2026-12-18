"""Replay both quoted pair entrypoints and the decoded header comparison."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKPairArgumentsElaboration.lean"
SOURCE_SHA256 = "f0b3d803a3721d4ee2e3caf3557e2edc847d519567eecd9199aca45010a2a519"
FRAME = "proofs/SDKPairArgumentsFrame.lean"
FRAME_SHA256 = "6528bde7d9ee5e0c3679ef4ebdaa574ffe261e46c269d3e5f69eccf09d4e248f"
# These inputs are outside the two operations' four-role source snapshots.
SUPPORT = {
    "proofs/SDKPairWitnessElaboration.lean":
        "fbe19dbaddf8b5df2b37fb76654a5a7e94a2dec9bbd8da2bb326641555100e6c",
    "proofs/SDKPairWitnessReconstruction.lean":
        "0d0d7d1f0b474c571192cbdb850cdfcd13602d01f5b5405e04c273bb0707331e",
    "proofs/SDKPairArgumentsReconstruction.lean":
        "081de1e3c90a4c5dd07b680e8036f0cb6fcb417c0fee51a2e49e2378eb653091",
    "scripts/proofs/SDKPairArgumentsElaborationControls.lean":
        "10f59f0fc2c611679e8372ded33fa4ab0a6942a4d8035bb714c2ed538eee5530",
}
RETAINED = "docs/development/sdk-pair-arguments-elaboration.json"
REPORT = "186e4a8a9cd38fcd748a08037f43622606c6c5c0653420c2865ebd3d931f6dcb"
PROOFS = "1bde7d45ba954898120483c32f6ae5a5bc7039a3ec46e34e3cfe52089eccccac"


def check_inputs():
    root = Path(__file__).resolve().parents[2]
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    check_inputs()
    VERIFIER["audit_report"](directory, exporter, module="proofs.SDKPairArgumentsFrame",
                             stem="pair-elaboration", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    check_inputs()


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-pair-elaboration.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
