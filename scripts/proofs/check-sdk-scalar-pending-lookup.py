"""Check the scoped scalar pending lookup replay and its theorem closure."""

import argparse
from pathlib import Path
import runpy
import subprocess

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
PARTS = runpy.run_path(str(Path(__file__).with_name("divided_inputs.py")))
SDK = runpy.run_path(str(Path(__file__).with_name("check-sdk-operation-registry.py")))
MODEL = VERIFIER["MODEL"]
OPERATION = "TypedWitness.ScalarWitness.claim"
SCOPE = "scalar-pending-lookup"
SOURCE = "proofs/SDKScalarPendingLookup.lean"
SOURCE_SHA256 = "a201567b4d3d2687ad0680c40496fdd5cf0cd8b0d9bce83bbb48f9d9d7ef79e4"
FRAME = "contracts/WitnessSource.lean"
FRAME_SHA256 = "b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad"
DRIVER = "scripts/proofs/SDKScalarPendingLookup.lean"
SUPPORT = {
    DRIVER: "75978673808ff99415315ae354458a38cded6c8850226a3da5fd2b7946a2d977",
    "Noctium/Witness/Semantics.lean":
        "af3fbbe42d8db5a849f208190f0ca663fc5f4d3df8931bfcdc735ac7c17dec47",
    "proofs/SDKScalarRecording.lean":
        "67c2b0da97495f87b1c726d565e3996074582b3c40f864c89f76872ef01303cf",
    "proofs/SDKScalarReplay.lean":
        "bbbf680a0e64e8dd25cd6f14361c85b1546a8c1184fed42e7612e49d4086f622",
    "proofs/SDKScalarStagedRefusal.lean":
        "6e681058cd15fc9941215860a5efbf6dd4ff763d59ee1ccbee50d49240fbbe49",
}
RETAINED = "docs/development/sdk-scalar-pending-lookup.json"
REPORT = "0e605d96609d0e49a9978f14b3259c89305086c9a9bbe976543ccc90016895db"
PROOFS = "bb848861e5d0f9a62e68a5fff9ce2a6ea1ffb0dfe8f48f3e331637862bc8c734"


def check_inputs(root, artifacts):
    PARTS["check_parts"](root, SUPPORT)
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)
    _, emitted = SDK["emitted_operation"](artifacts, OPERATION)
    for path, digest in emitted.items():
        VERIFIER["check"](artifacts / path, digest)


def replay(directory, exporter, artifacts):
    root = Path(__file__).resolve().parents[2]
    check_inputs(root, artifacts)
    VERIFIER["audit_report"](
        directory, exporter, module="proofs.SDKScalarPendingLookup", stem=SCOPE,
        report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS,
    )
    subprocess.run(["lean", "-DElab.async=false", "-DwarningAsError=true", "--run", DRIVER, artifacts],
                   cwd=root, check=True)
    check_inputs(root, artifacts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    parser.add_argument("exporter")
    parser.add_argument("artifacts", type=Path)
    args = parser.parse_args()
    replay(args.directory, args.exporter, args.artifacts)
