"""Check the scoped scalar pending lookup replay and its theorem closure."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
OPERATION = "TypedWitness.ScalarWitness.claim"
SCOPE = "scalar-pending-lookup"
SOURCE = "proofs/SDKScalarPendingLookup.lean"
SOURCE_SHA256 = "9a6d02aac7a9f7170eae0c7463129ecb02f7f6d662c08f70a09c299ac72f2870"
FRAME = "tests/WitnessSource.lean"
FRAME_SHA256 = "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8"
EDITION = "docs/development/sdk-scalar-edition-cell-reply.json"
DRIVER = "scripts/proofs/SDKScalarPendingLookup.lean"
SUPPORT = {
    EDITION: "9ac3e2e35a436def46fefa79f0509f029218f4bce5b72db057a65367d7c4e9ed",
    DRIVER: "75978673808ff99415315ae354458a38cded6c8850226a3da5fd2b7946a2d977",
    "Noctium/Witness/Semantics.lean":
        "c777c11ec7259fbe749276dc78d9dc10458a0605d630eba48a8bcacd97eb2b03",
    "proofs/SDKScalarRecording.lean":
        "ca6a3cceb26b12c06af315180537a2c04221d8dbedc07849fe5d8ee5d4d43dd3",
    "proofs/SDKScalarReplay.lean":
        "bbbf680a0e64e8dd25cd6f14361c85b1546a8c1184fed42e7612e49d4086f622",
    "proofs/SDKScalarStagedRefusal.lean":
        "d24e74d1c9f9ab9b59e1ec186b12656c7514bb95fb047294dca6a55a718df063",
}
RETAINED = "docs/development/sdk-scalar-pending-lookup.json"
REPORT = "0e605d96609d0e49a9978f14b3259c89305086c9a9bbe976543ccc90016895db"
PROOFS = "a01eb0bdf82777ce2b3fd4e6360f655cad0a95ef065c53ddb1f83e6e5b51d8e8"


def check_inputs(root, artifacts):
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)
    edition = json.loads((root / EDITION).read_bytes())
    for path, digest in edition["artifacts"]["sha256"].items():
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
