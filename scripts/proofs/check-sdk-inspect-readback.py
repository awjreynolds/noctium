"""Audit inspection theorem roots and compare native result and Cell records."""
import argparse
import hashlib
import json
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
MODULE = "proofs.SDKInspectConformance"
SOURCE_SHA256 = "86b9ef9ada7de99f9f166274eb18ffd65d5b4e1d9fdbbd0b1539841b38a12c07"
REPORT = "4311933c84c758051aa4546dd0dab609d9eb67659774078d23e5f8f9c1554a37"
PROOFS = "11bb30ff4458c9a01f3673515157cf4600fda1b625fd70de185c2f5380bd8705"
READBACK = "7b46a0ab097b0e978e4944d08d81f739b48f66d10c93147e5e7a0c65a7a3bc40"
INSPECTION_FRAMES = "72d5dd46aa84ad27808aca7f00a05390f10b7a70904d99940fcf272ed09f0324"
SUPPORT = {
    **CTOR["SUPPORT"],
    CTOR["SOURCE"]: CTOR["SOURCE_SHA256"],
    CTOR["RETAINED"]: CTOR["REPORT"],
    CTOR["RUNTIME"]: CTOR["READBACK"],
    "scripts/proofs/sdk-inspect-readback.mjs": "ee1c059094ef341e0942f162717136ff3a4fa8e1f101e5d3456a9840fbf605e9",
    "runtime/tests/sdk_inspect_readback.rs": "142c5b3a0253c2c8303698a4483b0c57df67b135a0a0bda3ddef42ea84dc2001",
}


def check_results(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for seed in range(65536):
            row = b'[{"amountResult":"%d"},{"initialAmount":"%d","spent":true}]\n' % (seed, seed)
            actual = stream.read(len(row))
            if actual != row:
                raise ValueError(f"wrong inspection result or successor for seed {seed}")
            digest.update(actual)
        if stream.read(1):
            raise ValueError("extra inspection records")
    return {"count": 65536, "resultsSha256": digest.hexdigest()}


def check_inputs(scratch, runtime):
    CTOR["check_inputs"](scratch, runtime)
    for path, pin in {SOURCE: SOURCE_SHA256, RETAINED: REPORT, RUNTIME: READBACK,
                      **SUPPORT}.items():
        VERIFY["check"](ROOT / path, pin)
    VERIFY["check"](scratch / "inspect-abi/lean.jsonl", INSPECTION_FRAMES)
    if runtime:
        VERIFY["check"](scratch / "inspect-abi/sdk.jsonl", INSPECTION_FRAMES)
        initial = json.loads((ROOT / CTOR["RUNTIME"]).read_bytes())
        VERIFY["check"](scratch / "inspect-abi/constructor.ndjson", initial["framesSha256"])


def run_runtime(scratch, directory):
    inputs = scratch / "inspect-abi"
    frames = inputs / "sdk.jsonl"
    results = directory / "results.ndjson"
    env = dict(os.environ, NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR=str(scratch / "ctor"),
               NOCTIUM_CONSTRUCTOR_SDK_FRAMES=str(inputs / "constructor.ndjson"),
               NOCTIUM_INSPECTION_SDK_FRAMES=str(frames), NOCTIUM_INSPECT_ABI_RESULTS=str(results))
    run = subprocess.run(["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                          "runtime/Cargo.toml", "--no-default-features", "--features", "zkir-321",
                          "--test", "sdk_inspect_readback", "--", "--ignored", "--exact",
                          "--color", "never", "--format", "pretty", CASE],
                         env=env, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True, timeout=1200)
    if run.stdout.splitlines().count(f"test {CASE} ... ok") != 1:
        raise ValueError("wrong inspection readback test selection")
    counts = check_results(results)
    binding = inputs / "client/dist/ConstructorPreflight.inspect.js"
    subprocess.run(["node", HERE / "sdk-inspect-readback.mjs", binding, frames, results],
                   check=True, cwd=ROOT, timeout=180)
    subprocess.run([sys.executable, "-B", ROOT / "tests/check-sdk-inspect-readback-eof.py",
                    binding, frames, results], check=True, cwd=ROOT, timeout=240)
    VERIFY["check"](results, counts["resultsSha256"])
    report = {"schemaVersion": 1, "operation": OPERATION, "releaseCredit": False,
              "proofReportSha256": REPORT, "rustTest": CASE, "clientSha256": NAMED["client"](CTOR["CLIENT"]),
              "artifactSha256": CTOR["INSPECT"]["ARTIFACTS"], "framesSha256": INSPECTION_FRAMES,
              "constructorReadbackSha256": NAMED["digest"](scratch / "constructor-conformance/readback.json"), **counts}
    path = directory / "readback.json"
    with path.open("x") as stream:
        stream.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    NAMED["check"](path, ROOT / RUNTIME, READBACK)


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
