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
FRAME = "tests/WitnessSource.lean"
FRAME_SHA256 = "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8"
SOURCE = "proofs/SDKPairCallerConformance.lean"
RETAINED = "docs/development/sdk-caller-conformance.json"
RUNTIME = "docs/development/sdk-caller-readback.json"
MODULE = "proofs.SDKPairCallerConformance"
OPERATION = DEDICATED["CALLER"]
CASE = "generated_pair_caller_abi_readback"
SMOKE = "generated_pair_caller_readback_smoke"
SOURCE_SHA256 = "a0eb1832ce8d740be9de92fff9ca3cc99472b0aa124ea9d0fe38cd79fbba11a7"
REPORT = "23181af9bcfc4bdc98b7b941c27b23d2322cf963fd67f606830be960464333ba"
PROOFS = "82b043d20fe21b9525e42b3e0e44142b9946f5dc61789893366b31a0545444fc"
FRAMES = "0afe5c7ad3f6fa9c513653fa87526a9ded1ec4c5778a723b44a78c9cd9f16576"
READBACK = "e65c24ae49033db6982ca7fbd266959c1316231cefee62d72453d6a87ffbb55a"
SUPPORT = {
    **LINK["SUPPORT"],
    LINK["SOURCE"]: LINK["SOURCE_SHA256"],
    LINK["FRAME"]: LINK["FRAME_SHA256"],
    LINK["RETAINED"]: LINK["REPORT"],
    "runtime/tests/sdk_caller_readback.rs": "c5c910e5b630dcbdc595d67a1a543eee9aa88ba2c4575f0942b575654d8eaf37",
    "runtime/tests/common/cell_snapshot.rs": "56e6df9fc6c00465ed0094c7a9af806fb573ca947201dc3a9e0fb736ab86b440",
    "runtime/src/collection_ffi.rs": "f1c81491f6f02494a7f91770e62ffdeb33790a6ac2c64cbed40b9613fc925746",
    "sdk/typescript/src/index.ts": "65b2d9d7c5bd2114cdad2afcc6a35793d067a914acb7039138bf71754da071d9",
    "sdk/typescript/src/binding.ts": "1090323ff7450c939b42cd9e0ab9504fe53d064e46ae90e0f7825b9650f40b4a",
    "scripts/proofs/build-sdk-caller-client.sh": "43157c2f5eec7154491df6eccdac4b2b812d1d6db13aea09404e256ee353369a",
    "scripts/proofs/sdk-caller-readback.mjs": "f77c9dc9e72f82ad1e7c86ada0e4b01cd95c253294edeba71dd0c823911c8458",
    "scripts/proofs/SDKCallerFrames.lean": "5439d312c968b8ac15ca8e9d9f103fdc620535aa0b4109b4575559695db9ea90",
    "proofs/SDKScalarABI.lean": "e51dc9b07b00d1fc076d29d91872f57a8b489ceda4e259929cb8e5cb984e3fe8",
}
CLIENT = {
    "package.json": "1239d4d885dcad42201a27ed9324f8f0f760b78700d8db9ced39a511cffe7eae",
    "dist/TypedWitness.PairCaller.forward.js": "d89df475188c1f3d4169d31fb110c504d480fdf586579ca7becb99df4238f796",
    "node_modules/@noctium/sdk/package.json": "d847535b5fe9250b0fcb1954f097d7a9c653e0570e16b9ded1b213038a09d4af",
    "node_modules/@noctium/sdk/dist/index.js": "c798b3b954984ad8ef297f0eda456b6bf1ee8827da8f0b612679452991dea90a",
    "node_modules/@noctium/sdk/dist/binding.js": "7ef8666750b5b08bc37a98654954edb1cd823c39180da2023f23f4ca54aa1d44"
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
                        raise ValueError(f"wrong caller readback for {amount}, {flag}, {expected}")
                    digest.update(actual)
        if stream.read(1):
            raise ValueError("extra caller records")
    return {"count": 131072, "resultsSha256": digest.hexdigest()}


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
        for path, pin in NAMED["client"](CLIENT).items():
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
    run = subprocess.run(["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                          "runtime/Cargo.toml", "--no-default-features", "--features", "zkir-321",
                          "--test", "sdk_caller_readback", "--", "--ignored", "--exact",
                          "--color", "never", "--format", "pretty", CASE, SMOKE],
                         env=env, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True, timeout=1200)
    if any(run.stdout.splitlines().count(f"test {case} ... ok") != 1 for case in (CASE, SMOKE)):
        raise ValueError("wrong caller readback test selection")
    counts = check_results(results)
    subprocess.run(["node", HERE / "sdk-caller-readback.mjs", "readback", binding, results],
                   check=True, cwd=ROOT, timeout=180)
    VERIFY["check"](frames, FRAMES)
    VERIFY["check"](results, counts["resultsSha256"])
    pins = check_inputs(scratch, True)
    report = {"schemaVersion": 1, "operation": OPERATION, "releaseCredit": False,
              "proofReportSha256": REPORT, "rustTest": CASE, "smokeTest": SMOKE, "clientSha256": NAMED["client"](CLIENT),
              "artifactSha256": pins, "framesSha256": FRAMES, **counts}
    path = directory / "readback.json"
    with path.open("x") as stream:
        stream.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    NAMED["check"](path, ROOT / RUNTIME, READBACK)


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
