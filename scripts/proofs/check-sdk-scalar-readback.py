"""Bind scalar ABI proofs to the generated client and native witness replay."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAMED = runpy.run_path(str(HERE / "sdk_named_readback.py"))
TAPE = runpy.run_path(str(HERE / "check-sdk-scalar-tape.py"))
HOST = TAPE["HOST"]
VERIFY = HOST["VERIFIER"]
MODEL = VERIFY["MODEL"]
FRAME, FRAME_SHA256 = HOST["FRAME"], HOST["FRAME_SHA256"]
SOURCE = "proofs/SDKScalarConformance.lean"
RETAINED = "docs/development/sdk-scalar-conformance.json"
RUNTIME = "docs/development/sdk-scalar-readback.json"
MODULE = "proofs.SDKScalarConformance"
OPERATION = HOST["OPERATION"]
CASE = "generated_scalar_claim_abi_readback"
REFUSALS = "generated_scalar_claim_rejects_each_wrong_witness"
COUNT = 65536
SOURCE_SHA256 = "ada3b3e039d375d88bc1a859d64e5f6e236f6e8749c19a06f96e02cdc749b532"
REPORT = "50376c72fd3af6a0df8f405de849e729c00ce2abd1c2446b7d468100d26b7a96"
PROOFS = "b7b275502fc693228550fdd2e0d6a9c603cbf04b6c7b7ea7f612434c3b7ed741"
FRAMES = "e7539872d206b70305edd49859cdff47b2ea3dad9e9dff1562f9a8db37881564"
READBACK = runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-readbacks")["sdk-scalar-readback"]
SUPPORT = {
    **HOST["SUPPORT"],
    HOST["SOURCE"]: HOST["SOURCE_SHA256"],
    HOST["RETAINED"]: HOST["REPORT"],
    "scripts/proofs/SDKScalarFrames.lean": "c801fe491427aabe5922060b7c10aa6e2ea7704a2033f71bb8818d609ae5e931",
    "scripts/proofs/sdk-scalar-readback.mjs": "853cf0c698a4534809f1798988108481d3297aad522eaade6e9f2d0385f07e39",
    "runtime/tests/common/cell_snapshot.rs": "56e6df9fc6c00465ed0094c7a9af806fb573ca947201dc3a9e0fb736ab86b440",
    "runtime/tests/sdk_scalar_readback.rs": "ab69aae3b0d22efd17e63245abd3ab8a737b8655e686267f6bdfdf1efa3f338a",
}
CLIENT = {
    **NAMED["CLIENT"],
    "dist/TypedWitness.ScalarWitness.claim.js": "2ccaa90a5c750fef5b7a513a4c0cecd8d0d1d638f863b0e0537950198a11905c",
}


def check_results(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for expected in range(256):
            for seed in range(256):
                row = (b'{"expected":%d,"seed":%d,"result":null,"state":{"total":"%d"}}\n'
                       % (expected, seed, expected))
                actual = stream.read(len(row))
                if actual != row:
                    raise NAMED["row_error"](
                        actual, row, f"wrong scalar result or successor for {expected}, {seed}")
                digest.update(actual)
        if stream.read(1):
            raise ValueError("extra scalar records")
    return {"count": COUNT, "resultsSha256": digest.hexdigest()}


def check_inputs(scratch, runtime):
    TAPE["check_inputs"](scratch / "first")
    for path, pin in {SOURCE: SOURCE_SHA256, RETAINED: REPORT, RUNTIME: READBACK,
                      **SUPPORT}.items():
        VERIFY["check"](ROOT / path, pin)
    directory = scratch / "scalar-conformance"
    VERIFY["check"](directory / "lean.jsonl", FRAMES)
    if runtime:
        for path, pin in CLIENT.items():
            VERIFY["check"](directory / "client" / path, pin)


def run_runtime(scratch, directory):
    binding = directory / "client/dist/TypedWitness.ScalarWitness.claim.js"
    frames = directory / "sdk.jsonl"
    results = directory / "results.ndjson"
    with frames.open("xb") as stream:
        subprocess.run(["node", HERE / "sdk-scalar-readback.mjs", "frames", binding],
                       cwd=ROOT, check=True, stdout=stream, timeout=180)
    VERIFY["check"](frames, FRAMES)
    env = dict(os.environ, NOCTIUM_SCALAR_ARTIFACT_DIR=str(scratch / "first"),
               NOCTIUM_SCALAR_SDK_FRAMES=str(frames), NOCTIUM_SCALAR_ABI_RESULTS=str(results))
    with (directory / "native.log").open("x") as log:
        subprocess.run(["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                        "runtime/Cargo.toml",
                        "--test", "sdk_scalar_readback", "--", "--ignored", "--exact",
                        "--color", "never", "--format", "pretty", CASE, REFUSALS],
                       env=env, cwd=ROOT, check=True, stdout=log, timeout=1200)
    counts = check_results(results)
    subprocess.run(["node", HERE / "sdk-scalar-readback.mjs", "readback", binding, results],
                   check=True, cwd=ROOT, timeout=180)
    VERIFY["check"](results, counts["resultsSha256"])
    for name, body in measure(scratch).items():
        NAMED["record"](scratch / "readbacks" / name, scratch / "first/noctium.json", ROOT, body)


def measure(scratch):
    """Read the kept rows, client and artifacts of a finished native run again."""
    directory = scratch / "scalar-conformance"
    check_inputs(scratch, runtime=True)
    VERIFY["check"](directory / "sdk.jsonl", FRAMES)
    NAMED["passed"](directory / "native.log", (CASE, REFUSALS))
    _, emitted = TAPE["REGISTRATION"]["SDK"]["emitted_operation"](scratch / "first", OPERATION)
    for path, pin in emitted.items():
        VERIFY["check"](scratch / "first" / path, pin)
    body = {"operation": OPERATION, "releaseCredit": False,
            "proofReportSha256": REPORT, "rustTest": CASE, "refusalTest": REFUSALS,
            "clientSha256": CLIENT, "artifactSha256": emitted, "framesSha256": FRAMES,
            **check_results(directory / "results.ndjson")}
    return {Path(RUNTIME).name: body}


def replay(scratch, exporter, runtime):
    directory = scratch / "scalar-conformance"
    check_inputs(scratch, runtime)
    VERIFY["audit_report"](directory, exporter, module=MODULE, stem="scalar-conformance",
                           report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    if runtime:
        run_runtime(scratch, directory)
    check_inputs(scratch, runtime)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("exporter")
    parser.add_argument("--runtime", action="store_true")
    args = parser.parse_args()
    replay(args.scratch.resolve(), args.exporter, args.runtime)
