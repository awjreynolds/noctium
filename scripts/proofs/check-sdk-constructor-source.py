"""Check the reviewed constructor source pins and replay its proofs in a fresh kernel."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VERIFY = runpy.run_path(str(HERE / "check-observer-export.py"))
MODEL = VERIFY["MODEL"]
SOURCE = "proofs/SDKConstructorSource.lean"
SOURCE_SHA256 = "ac9c4051332b009229f08719a6408a953e1f5a20de8b8b17a47c72cc14b98b0c"
RETAINED = "docs/development/sdk-constructor-source.json"
REPORT = "54da0b91b40e07f67e8c4683e35b85deb5b8feb7c90b5122c73cace0178a15bd"
MODULE = "proofs.SDKConstructorSource"
PROOFS = "4a2f805efc9b31a7ec5c6312d8d9d89108e73b546ec7c753fd8e2f51f1c45d2f"
SUPPORT = {
    "tests/ConstructorPreflight.lean": "79982e251aa13c526f827a5a74a160e368745ef0f82ffa1bd76cb42ca3b9834c",
    "scripts/proofs/SDKConstructorSource.lean": "fbdad29271095f1316cd2a7730cbe7d2a863e54671290e4b2e0f03b278b98636",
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
