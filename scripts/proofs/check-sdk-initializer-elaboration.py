"""Check raw constructor bindings and replay all seven proofs in a fresh kernel."""
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]
VERIFY = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
REPORT = "96deba1949bdbd49ed3d5a22314f17b154a31e5ba3c21d3493a68857f762cede"
PROOFS = "de6bcc642fa813fb57ad9912b47f4d10cc75da3c3c54e5805574858d7fb8be20"
MODEL = VERIFY["MODEL"]
FRAME = "contracts/ConstructorPreflight.lean"
FRAME_SHA256 = "423a633263754e2ce4c7a3455cb492c9dce44587e4e25f755e813e79137e6211"
SOURCE = "proofs/SDKInitializerElaboration.lean"
SOURCE_SHA256 = "ec1fca8dcd3d3968936bdb6de3cd8d901f320dee6a27059d3ac411e93a4da370"
RETAINED = "docs/development/sdk-initializer-elaboration.json"
SUPPORT = {
    "proofs/SDKInitializerPolicy.lean": "6e065e52cab24f81dc40e7cd0286c6845c06fe8fdde0d727f599215445c8a159",
    "proofs/SDKInitializerVerification.lean": "728169a68c48caf91f87b33dedeb51d13f8bcb967457fcab981725866f7a6670",
    "proofs/SDKInitializerRelation.lean": "fac27813e0709863f66d74e3241af5d06943da06e9cd376293f38825e7d54b77",
}
PINS = {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}


def check_inputs(root):
    for path, pin in PINS.items():
        VERIFY["check"](root / path, pin)


def replay(directory, exporter):
    check_inputs(ROOT)
    VERIFY["audit_report"](directory, exporter, module="proofs.SDKInitializerElaboration",
                           stem="initializer-elaboration", report_pin=REPORT,
                           model_pin=MODEL, proofs_pin=PROOFS)
    check_inputs(ROOT)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-initializer-elaboration.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
