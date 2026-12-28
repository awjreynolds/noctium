"""Audit inspection theorem roots and compare native result and Cell records."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAMED = runpy.run_path(str(HERE / "sdk_named_readback.py"))
CTOR = runpy.run_path(str(HERE / "check-sdk-constructor-conformance.py"))
VERIFY = CTOR["VERIFY"]
MODEL = VERIFY["MODEL"]
FRAME, FRAME_SHA256 = CTOR["FRAME"], CTOR["FRAME_SHA256"]
SOURCE = "proofs/SDKInspectConformance.lean"
RETAINED = "docs/development/sdk-inspect-conformance.json"
RUNTIME = "docs/development/sdk-inspect-readback.json"
OPERATION = "ConstructorPreflight.inspect"
CASE = "generated_inspect_abi_readback"
COUNT = 65536
MODULE = "proofs.SDKInspectConformance"
SOURCE_SHA256 = "920ec2a56d4c58ce814927004bd28e611a48fb628bd6956608f2586c1d365fae"
REPORT = "fbac2ceb9db7ddf47fe7a5c4b2d0b59b68dcf6258ebf47d1793411c95a46a1c0"
PROOFS = "143b384929e3fac94da6a83c373ef93f2ae5f498b7baba8d436220dc4db9f8da"
READBACK = runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-readbacks")["sdk-inspect-readback"]
INSPECTION_FRAMES = "72d5dd46aa84ad27808aca7f00a05390f10b7a70904d99940fcf272ed09f0324"
SUPPORT = {
    **CTOR["SUPPORT"],
    CTOR["SOURCE"]: CTOR["SOURCE_SHA256"],
    CTOR["RETAINED"]: CTOR["REPORT"],
    CTOR["RUNTIME"]: CTOR["READBACK"],
    "scripts/proofs/sdk-inspect-readback.mjs": "ee1c059094ef341e0942f162717136ff3a4fa8e1f101e5d3456a9840fbf605e9",
    "runtime/tests/sdk_inspect_readback.rs": "a66f1c1f1c0078d0884611240163e3ffc2ec5e47ece105a2ca006a56207d8902",
}


def check_results(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for seed in range(COUNT):
            row = b'[{"amountResult":"%d"},{"initialAmount":"%d","spent":true}]\n' % (seed, seed)
            actual = stream.read(len(row))
            if actual != row:
                raise NAMED["row_error"](
                    actual, row, f"wrong inspection result or successor for seed {seed}")
            digest.update(actual)
        if stream.read(1):
            raise ValueError("extra inspection records")
    return {"count": COUNT, "resultsSha256": digest.hexdigest()}


def check_inputs(scratch, runtime):
    CTOR["check_inputs"](scratch, runtime)
    for path, pin in {SOURCE: SOURCE_SHA256, RETAINED: REPORT, RUNTIME: READBACK,
                      **SUPPORT}.items():
        VERIFY["check"](ROOT / path, pin)
    VERIFY["check"](scratch / "inspect-abi/lean.jsonl", INSPECTION_FRAMES)
    if runtime:
        VERIFY["check"](scratch / "inspect-abi/sdk.jsonl", INSPECTION_FRAMES)
        VERIFY["check"](scratch / "inspect-abi/constructor.ndjson", CTOR["FRAMES"])


def run_runtime(scratch, directory):
    inputs = scratch / "inspect-abi"
    frames = inputs / "sdk.jsonl"
    results = directory / "results.ndjson"
    env = dict(os.environ, NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR=str(scratch / "ctor"),
               NOCTIUM_CONSTRUCTOR_SDK_FRAMES=str(inputs / "constructor.ndjson"),
               NOCTIUM_INSPECTION_SDK_FRAMES=str(frames), NOCTIUM_INSPECT_ABI_RESULTS=str(results))
    with (directory / "native.log").open("x") as log:
        subprocess.run(["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                        "runtime/Cargo.toml",
                        "--test", "sdk_inspect_readback", "--", "--ignored", "--exact",
                        "--color", "never", "--format", "pretty", CASE],
                       env=env, cwd=ROOT, check=True, stdout=log, timeout=1200)
    counts = check_results(results)
    binding = inputs / "client/dist/ConstructorPreflight.inspect.js"
    subprocess.run(["node", HERE / "sdk-inspect-readback.mjs", binding, frames, results],
                   check=True, cwd=ROOT, timeout=180)
    subprocess.run([sys.executable, "-B", ROOT / "tests/check-sdk-inspect-readback-eof.py",
                    binding, frames, results], check=True, cwd=ROOT, timeout=240)
    VERIFY["check"](results, counts["resultsSha256"])
    for name, body in measure(scratch).items():
        NAMED["record"](scratch / "readbacks" / name, scratch / "ctor/noctium.json", ROOT, body)


def measure(scratch):
    """Read the kept rows, client and artifacts of a finished native run again."""
    directory = scratch / "inspect-conformance"
    check_inputs(scratch, runtime=True)
    NAMED["passed"](directory / "native.log", (CASE,))
    constructor = scratch / "readbacks" / Path(CTOR["RUNTIME"]).name
    body = {"operation": OPERATION, "releaseCredit": False,
            "proofReportSha256": REPORT, "rustTest": CASE, "clientSha256": CTOR["CLIENT"],
            "artifactSha256": CTOR["INSPECT"]["ARTIFACTS"], "framesSha256": INSPECTION_FRAMES,
            "constructorReadbackSha256": NAMED["digest"](constructor),
            **check_results(directory / "results.ndjson")}
    return {Path(RUNTIME).name: body}


def replay(scratch, exporter, runtime):
    directory = scratch / "inspect-conformance"
    check_inputs(scratch, runtime)
    VERIFY["audit_report"](directory, exporter, module=MODULE, stem="inspect-conformance",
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
