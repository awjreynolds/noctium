"""Bind scalar ABI proofs to the generated client and native witness replay."""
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
SOURCE_SHA256 = "135544ce5dd6da327d4c12d69ddd5ec0f2863f74f0f35af2e7bcaa088c986794"
REPORT = "50376c72fd3af6a0df8f405de849e729c00ce2abd1c2446b7d468100d26b7a96"
PROOFS = "8bd7b936803e87ef87109873d060de73fb0bd6b0b7298e01fe04acbb8a901a03"
FRAMES = "e7539872d206b70305edd49859cdff47b2ea3dad9e9dff1562f9a8db37881564"
READBACK = "732c0422dc57af4c1c2427ed976a3052c29c61658564ae0559bf775e9dd4b337"
SUPPORT = {
    **HOST["SUPPORT"],
    HOST["SOURCE"]: HOST["SOURCE_SHA256"],
    HOST["RETAINED"]: HOST["REPORT"],
    "scripts/proofs/SDKScalarFrames.lean": "c801fe491427aabe5922060b7c10aa6e2ea7704a2033f71bb8818d609ae5e931",
    "scripts/proofs/sdk-scalar-readback.mjs": "2a1302496797e130e4159484a485b0fd1a89c2761c42d312105628885fcf6319",
    "runtime/tests/common/cell_snapshot.rs": "56e6df9fc6c00465ed0094c7a9af806fb573ca947201dc3a9e0fb736ab86b440",
    "runtime/tests/sdk_scalar_readback.rs": "9d2bea87844219ceedabec044681a14a89cdd4126d22ac4c062e65a1ff6693ed",
}
CLIENT = {
    "package.json": "1239d4d885dcad42201a27ed9324f8f0f760b78700d8db9ced39a511cffe7eae",
    "dist/TypedWitness.ScalarWitness.claim.js": "1e1d6d525ec82786f5f2b5717d38e66976279514d6133bdedb178ba467bdee78",
    "node_modules/@noctium/sdk/package.json": "d847535b5fe9250b0fcb1954f097d7a9c653e0570e16b9ded1b213038a09d4af",
    "node_modules/@noctium/sdk/dist/index.js": "c798b3b954984ad8ef297f0eda456b6bf1ee8827da8f0b612679452991dea90a",
    "node_modules/@noctium/sdk/dist/binding.js": "7ef8666750b5b08bc37a98654954edb1cd823c39180da2023f23f4ca54aa1d44"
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
                    raise ValueError(f"wrong scalar result or successor for {expected}, {seed}")
                digest.update(actual)
        if stream.read(1):
            raise ValueError("extra scalar records")
    return {"count": 65536, "resultsSha256": digest.hexdigest()}


def check_inputs(scratch, runtime):
    TAPE["check_inputs"](scratch / "first")
    for path, pin in {SOURCE: SOURCE_SHA256, RETAINED: REPORT, RUNTIME: READBACK,
                      **SUPPORT}.items():
        VERIFY["check"](ROOT / path, pin)
    directory = scratch / "scalar-conformance"
    VERIFY["check"](directory / "lean.jsonl", FRAMES)
    if runtime:
        for path, pin in NAMED["client"](CLIENT).items():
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
    run = subprocess.run(["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                          "runtime/Cargo.toml", "--no-default-features", "--features", "zkir-321",
                          "--test", "sdk_scalar_readback", "--", "--ignored", "--exact",
                          "--color", "never", "--format", "pretty", CASE, REFUSALS],
                         env=env, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True, timeout=1200)
    if any(run.stdout.splitlines().count(f"test {case} ... ok") != 1 for case in (CASE, REFUSALS)):
        raise ValueError("wrong scalar readback test selection")
    counts = check_results(results)
    subprocess.run(["node", HERE / "sdk-scalar-readback.mjs", "readback", binding, results],
                   check=True, cwd=ROOT, timeout=180)
    VERIFY["check"](frames, FRAMES)
    VERIFY["check"](results, counts["resultsSha256"])
    edition = json.loads((ROOT / HOST["EDITION"]).read_bytes())
    report = {"schemaVersion": 1, "operation": OPERATION, "releaseCredit": False,
              "proofReportSha256": REPORT, "rustTest": CASE, "refusalTest": REFUSALS, "clientSha256": NAMED["client"](CLIENT),
              "artifactSha256": edition["artifacts"]["sha256"], "framesSha256": FRAMES, **counts}
    path = directory / "readback.json"
    with path.open("x") as stream:
        stream.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    NAMED["check"](path, ROOT / RUNTIME, READBACK)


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
