"""Compare the caller's projected wire frame, native claim and read-only route."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAMED = runpy.run_path(str(HERE / "sdk_named_readback.py"))
LINK = runpy.run_path(str(HERE / "check-sdk-pair-linked.py"))
DEDICATED = runpy.run_path(str(HERE / "check-sdk-dedicated.py"))
SDK = DEDICATED["SDK"]
VERIFY = LINK["VERIFIER"]
MODEL = VERIFY["MODEL"]
FRAME = "contracts/WitnessSource.lean"
FRAME_SHA256 = "dee7474ddda1ed747fcade43f0182bdbbaa3b28945984c487b6dd8560b1ce420"
SOURCE = "proofs/SDKPairCallerConformance.lean"
RETAINED = "docs/development/sdk-caller-conformance.json"
RUNTIME = "docs/development/sdk-caller-readback.json"
MODULE = "proofs.SDKPairCallerConformance"
OPERATION = DEDICATED["CALLER"]
CASE = "generated_pair_caller_abi_readback"
SMOKE = "generated_pair_caller_readback_smoke"
COUNT = 131072
SOURCE_SHA256 = "a0eb1832ce8d740be9de92fff9ca3cc99472b0aa124ea9d0fe38cd79fbba11a7"
REPORT = "23181af9bcfc4bdc98b7b941c27b23d2322cf963fd67f606830be960464333ba"
PROOFS = "edf0d81f9b1395a7110736cb03aaa87eaaf5a7cc13c4d091c6fa1be776483351"
FRAMES = "0afe5c7ad3f6fa9c513653fa87526a9ded1ec4c5778a723b44a78c9cd9f16576"
READBACK = runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-readbacks")["sdk-caller-readback"]
SUPPORT = {
    **LINK["SUPPORT"],
    LINK["SOURCE"]: LINK["SOURCE_SHA256"],
    LINK["FRAME"]: LINK["FRAME_SHA256"],
    LINK["RETAINED"]: LINK["REPORT"],
    "runtime/tests/sdk_caller_readback.rs": "25683ed5103eb0d228771cf4c3cd44679a4a43dc1b6ffc53523c5a74e0038a2f",
    "runtime/tests/common/cell_snapshot.rs": "3970d9abf16183425e45d98f7d1b395dec526c85dab641ebcb09091c04c586e7",
    "runtime/src/collection_ffi.rs": "5830dbfeea4a67f61e97bde03b2ce1583fef03a5ee7b042ff0b2e141325a6430",
    "runtime/src/collection_ffi/opaque_marker_tests.rs": "d3c103fd8c17d0834a8b1cb05096826a670ebfad5a5788cc1e18a2a3b32d82fb",
    "runtime/src/ledger_schema/record_values.rs": "6f07070d9b353c41e145a41292f42366c97d06f6a4e68a5c43850fd0e35f4a1a",
    "sdk/typescript/src/index.ts": "799bf9d01030330e8a9fc29b6c921d2d2d79eaf9dce7fba759072d8046271998",
    "sdk/typescript/src/binding.ts": "bdb8bd040220ac2e5f48d7cd4b81ac23c51a16712312ff8bcba17059c1c7ff0e",
    "scripts/proofs/build-sdk-caller-client.sh": "43157c2f5eec7154491df6eccdac4b2b812d1d6db13aea09404e256ee353369a",
    "scripts/proofs/sdk-caller-readback.mjs": "26630d4c858eefb67955b3bd6e239646f24c31ad723047726c0b198e7b817ddd",
    "scripts/proofs/SDKCallerFrames.lean": "5439d312c968b8ac15ca8e9d9f103fdc620535aa0b4109b4575559695db9ea90",
    "proofs/SDKScalarABI.lean": "eb61cd8480d4fcf73d74517fa614fc7f3ebf0b9619910122f314e171242ad077",
}
CLIENT = {
    **NAMED["CLIENT"],
    "dist/TypedWitness.PairCaller.forward.js": "6e44f4278bd91c12523cc3c77cec9c7225b6958ce5a68178cdcdf1212407f888",
}


def check_results(path):
    route = json.dumps(list(range(32)), separators=(",", ":")).encode()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for amount in range(256):
            for flag in (b"false", b"true"):
                for expected in range(256):
                    row = (b'{"amount":%d,"okay":%s,"expected":%d,"result":null,'
                           b'"state":{"route":{"kind":"bytes","values":%s}}}\n'
                           % (amount, flag, expected, route))
                    actual = stream.read(len(row))
                    if actual != row:
                        raise NAMED["row_error"](
                            actual, row, f"wrong caller readback for {amount}, {flag}, {expected}")
                    digest.update(actual)
        if stream.read(1):
            raise ValueError("extra caller records")
    return {"count": COUNT, "resultsSha256": digest.hexdigest()}


def check_inputs(scratch, runtime):
    raw = (scratch / "sdk-registry.json").read_bytes()
    SDK["require"](SDK["digest"](raw) == SDK["registry_pin"], "wrong caller registry")
    pins = DEDICATED["artifacts"](json.loads(raw), OPERATION, {FRAME: FRAME_SHA256})
    for path, pin in pins.items():
        VERIFY["check"](scratch / "first" / path, pin)
    for path, pin in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT,
                      RUNTIME: READBACK, **SUPPORT}.items():
        VERIFY["check"](ROOT / path, pin)
    directory = scratch / "caller-conformance"
    VERIFY["check"](directory / "lean.jsonl", FRAMES)
    if runtime:
        for path, pin in CLIENT.items():
            VERIFY["check"](directory / "client" / path, pin)
    return pins


def run_runtime(scratch, directory):
    binding = directory / "client/dist/TypedWitness.PairCaller.forward.js"
    frames = directory / "sdk.jsonl"
    results = directory / "results.ndjson"
    with frames.open("xb") as stream:
        subprocess.run(["node", HERE / "sdk-caller-readback.mjs", "frames", binding],
                       cwd=ROOT, check=True, stdout=stream, timeout=180)
    VERIFY["check"](frames, FRAMES)
    env = dict(os.environ, NOCTIUM_CALLER_ARTIFACT_DIR=str(scratch / "first"),
               NOCTIUM_CALLER_SDK_FRAMES=str(frames), NOCTIUM_CALLER_ABI_RESULTS=str(results))
    with (directory / "native.log").open("x") as log:
        subprocess.run(["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                        "runtime/Cargo.toml",
                        "--test", "sdk_caller_readback", "--", "--ignored", "--exact",
                        "--color", "never", "--format", "pretty", CASE, SMOKE],
                       env=env, cwd=ROOT, check=True, stdout=log, timeout=1200)
    counts = check_results(results)
    subprocess.run(["node", HERE / "sdk-caller-readback.mjs", "readback", binding, results],
                   check=True, cwd=ROOT, timeout=180)
    VERIFY["check"](results, counts["resultsSha256"])
    for name, body in measure(scratch).items():
        NAMED["record"](scratch / "readbacks" / name, scratch / "first/noctium.json", ROOT, body)


def measure(scratch):
    """Read the kept rows, client and artifacts of a finished native run again."""
    directory = scratch / "caller-conformance"
    pins = check_inputs(scratch, runtime=True)
    VERIFY["check"](directory / "sdk.jsonl", FRAMES)
    NAMED["passed"](directory / "native.log", (CASE, SMOKE))
    body = {"operation": OPERATION, "releaseCredit": False,
            "proofReportSha256": REPORT, "rustTest": CASE, "smokeTest": SMOKE,
            "clientSha256": CLIENT, "artifactSha256": pins, "framesSha256": FRAMES,
            **check_results(directory / "results.ndjson")}
    return {Path(RUNTIME).name: body}


def replay(scratch, exporter, runtime):
    directory = scratch / "caller-conformance"
    check_inputs(scratch, runtime)
    VERIFY["audit_report"](directory, exporter, module=MODULE, stem="caller-conformance",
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
