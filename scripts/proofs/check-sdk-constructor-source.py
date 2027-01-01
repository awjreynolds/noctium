"""Check the reviewed constructor source pins and replay its proofs in a fresh kernel."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VERIFY = runpy.run_path(str(HERE / "check-observer-export.py"))
MODEL = VERIFY["MODEL"]
SOURCE = "proofs/SDKConstructorSource.lean"
SOURCE_SHA256 = "ee8dac5af08ff3a6f6dba1839e8ac169a0fa3c051fad71a2538762e9b0601467"
RETAINED = "docs/development/sdk-constructor-source.json"
REPORT = "54da0b91b40e07f67e8c4683e35b85deb5b8feb7c90b5122c73cace0178a15bd"
MODULE = "proofs.SDKConstructorSource"
PROOFS = "564f8b96d48ea36efe8a962bc7136d4a62a527254840a2840392a7bc90fb1788"
SUPPORT = {
    "contracts/ConstructorPreflight.lean": "dd5f231ee0c348e788dc4d69b1f3fe44de4d1d407eb362625a2819157e5c8681",
    "scripts/proofs/SDKConstructorSource.lean": "393a8df672697404f003e6449dca4f0c0c06183480ba096864e2b5e4ea7371ed",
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
