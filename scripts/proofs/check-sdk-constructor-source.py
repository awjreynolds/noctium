"""Check the reviewed constructor source pins and replay its proofs in a fresh kernel."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VERIFY = runpy.run_path(str(HERE / "check-observer-export.py"))
MODEL = VERIFY["MODEL"]
SOURCE = "proofs/SDKConstructorSource.lean"
SOURCE_SHA256 = "9ec85f968b7184b3f3bd815036ef9b51fdeeb2731e0eb2d719d436f3beddb718"
RETAINED = "docs/development/sdk-constructor-source.json"
REPORT = "54da0b91b40e07f67e8c4683e35b85deb5b8feb7c90b5122c73cace0178a15bd"
MODULE = "proofs.SDKConstructorSource"
PROOFS = "564f8b96d48ea36efe8a962bc7136d4a62a527254840a2840392a7bc90fb1788"
SUPPORT = {
    "contracts/ConstructorPreflight.lean": "423a633263754e2ce4c7a3455cb492c9dce44587e4e25f755e813e79137e6211",
    "scripts/proofs/SDKConstructorSource.lean": "64b34adcf65acb4f6b23e0a6ac505a84c80cdb1a67d148fe3c754b29e75bbc81",
}


def check_inputs():
    for path, pin in {SOURCE: SOURCE_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFY["check"](ROOT / path, pin)


def replay(directory, exporter):
    check_inputs()
    VERIFY["audit_report"](directory, exporter, module=MODULE, stem="constructor-source",
                           report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    check_inputs()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    parser.add_argument("exporter")
    args = parser.parse_args()
    replay(args.directory.resolve(), args.exporter)
