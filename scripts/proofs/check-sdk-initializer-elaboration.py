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
FRAME_SHA256 = "dd5f231ee0c348e788dc4d69b1f3fe44de4d1d407eb362625a2819157e5c8681"
SOURCE = "proofs/SDKInitializerElaboration.lean"
SOURCE_SHA256 = "75b6a299314e2dfbfaa45b77cb2af971fc174b93251fb6112870c2ab05f729ac"
RETAINED = "docs/development/sdk-initializer-elaboration.json"
SUPPORT = {
    "proofs/SDKInitializerPolicy.lean": "8be2e5bfbdfd006f248f3feea72edc8e2b0abaaca021a25f9dd971fb3536beb7",
    "proofs/SDKInitializerVerification.lean": "ccaac99121922d5e05e57a8125ff27c5410cd181ff8a1f18c8a3226fba61f1e5",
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
