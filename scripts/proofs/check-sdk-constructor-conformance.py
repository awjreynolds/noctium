"""Replay the checked constructor boundary and the complete native readback corpus."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAMED = runpy.run_path(str(HERE / "sdk_named_readback.py"))
VERIFY = runpy.run_path(str(HERE / "check-observer-export.py"))
INSPECT = runpy.run_path(str(HERE / "check-sdk-inspect-abi.py"))
INITIAL = runpy.run_path(str(HERE / "check-sdk-initializer-abi.py"))
MODEL = VERIFY["MODEL"]
FRAME, FRAME_SHA256 = INITIAL["FRAME"], INITIAL["FRAME_SHA256"]
SOURCE = "proofs/SDKConstructorConformance.lean"
RETAINED = "docs/development/sdk-constructor-conformance.json"
RUNTIME = "docs/development/sdk-constructor-readback.json"
OPERATION = "ConstructorPreflight.constructor"
CASE = "generated_constructor_abi_cells"
COUNT = 65536
MODULE = "proofs.SDKConstructorConformance"
SOURCE_SHA256 = "b40a6e4e094c086d527765e002bedf32bcedf555ea463b9eff8fc3fa724fe51e"
REPORT = "6310aa895e55d2edfe5cae4f8960e373525d276687335aafd4cc270ac8d22f05"
PROOFS = "6761905432d84f933fee8418aec1b83e8082b6955c5849696859a2e7c895d5f4"
FRAMES = "b4cb4a90bbb1750cba76ad173e9e46309bfc3101cfcfa0652cce5999c3acfbec"
READBACK = "fc5254023c049c6965ca1beee7aece8f11d46b42a30694cfd82c7c030ada6ab3"
SUPPORT = {
    INITIAL["SOURCE"]: INITIAL["SOURCE_SHA256"],
    INSPECT["SOURCE"]: INSPECT["SOURCE_SHA256"],
    **INITIAL["SUPPORT"],
    **INSPECT["SUPPORT"],
    "proofs/SDKInitializerPolicy.lean": "6e065e52cab24f81dc40e7cd0286c6845c06fe8fdde0d727f599215445c8a159",
    "proofs/SDKInitializerVerification.lean": "728169a68c48caf91f87b33dedeb51d13f8bcb967457fcab981725866f7a6670",
    "proofs/SDKInitializerOperation.lean": "86d5cf9a6ee0fdafb90bbb6f8102f5c66375a628ec34e50233cb2809ff5ab5f8",
    "proofs/SDKInitializerBridge.lean": "7cc42dbab686758e0232a14dc99d995f76504da9173158db8dab2cf8e3745dfb",
    "proofs/SDKConstructorInspectPolicy.lean": "789e6baa4afba326ededaa950f4909ffcea4d6ec489ec82268623abaa906a615",
    "proofs/SDKConstructorInspectImpact.lean": "5353b276659d6d22eb5cdb32e70715262ac454fdcd0a52eecd3bae5dd59cc721",
    "proofs/SDKConstructorInspectRelation.lean": "c4589c05ff358a3c61eb33f06e6b0a87f00cd8988c5fa734fb65c4c1a76f1c75",
    "scripts/proofs/sdk-constructor-abi.mjs": "9e9b6c2c593f391939d856ce1e4410cfcc55043442863518a4cb7379a052f25c",
    "runtime/tests/sdk_constructor_abi.rs": "5cefeecf9904b1ba13ca4f885b95ff445d5eb4042d138d86f59fa72806092908",
    "runtime/tests/common/cell_snapshot.rs": "56e6df9fc6c00465ed0094c7a9af806fb573ca947201dc3a9e0fb736ab86b440",
    "runtime/src/constructor.rs": "507a18a1de42044def68ba90a5e7c4a853eaf57481786affad565d81054a6903",
    "runtime/src/collection_ffi.rs": "bb8ee878384b090e4deec7c78dc39301f9cc7c87d753398886394b89befffc8e",
    "runtime/src/lib.rs": "06cbbb0d250a0702a55468d9c8243bd5888d5333d00cf58f8438810d8e9cd9de",
    "runtime/src/native_ffi.rs": "7aa048f1cd65e28a86ef6a44b4256ef3c1e73da8e55398d1eb86faa4e386a7ff",
    "runtime/Cargo.lock": "4bc3c5b2ecef7ff69d5d600a310601ef19ca257bc077d1b5aa1bde9b75a2cd90",
}
CLIENT = {
    **NAMED["CLIENT"],
    "dist/ConstructorPreflight.inspect.js": "b2319982d14b92b276bffece4362d86891b38de40cb5f031f32ced124263e75a",
}


def check_frames(lean, generated, cells):
    frames_hash = hashlib.sha256()
    cells_hash = hashlib.sha256()
    with lean.open("rb") as oracle, generated.open("rb") as sdk, cells.open("rb") as native:
        for seed in range(COUNT):
            frame = b'{"seedValue":"%d"}\n' % seed
            state = b'{"initialAmount":"%d","spent":false}\n' % seed
            for stream, expected, label in ((oracle, frame, "Lean"), (sdk, frame, "SDK"),
                                             (native, state, "native Cell")):
                actual = stream.read(len(expected))
                if actual != expected:
                    raise NAMED["row_error"](actual, expected, f"wrong {label} row for seed {seed}")
            frames_hash.update(frame)
            cells_hash.update(state)
        if any(stream.read(1) for stream in (oracle, sdk, native)):
            raise ValueError("extra constructor rows")
    return {"count": COUNT, "framesSha256": frames_hash.hexdigest(),
            "cellsSha256": cells_hash.hexdigest()}


def check_inputs(scratch, runtime):
    for path, pin in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT,
                      RUNTIME: READBACK, **SUPPORT}.items():
        VERIFY["check"](ROOT / path, pin)
    for path, pin in INSPECT["ARTIFACTS"].items():
        VERIFY["check"](scratch / "ctor" / path, pin)
    if runtime:
        for path, pin in CLIENT.items():
            VERIFY["check"](scratch / "inspect-abi/client" / path, pin)


def run_runtime(scratch, directory):
    frames = scratch / "inspect-abi/constructor.ndjson"
    cells = directory / "cells.ndjson"
    binding = scratch / "inspect-abi/client/dist/ConstructorPreflight.inspect.js"
    env = dict(os.environ, NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR=str(scratch / "ctor"),
               NOCTIUM_CONSTRUCTOR_SDK_FRAMES=str(frames), NOCTIUM_CONSTRUCTOR_ABI_CELLS=str(cells))
    with (directory / "native.log").open("x") as log:
        subprocess.run(["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                        "runtime/Cargo.toml",
                        "--test", "sdk_constructor_abi", "--", "--ignored", "--exact",
                        "--color", "never", "--format", "pretty", CASE],
                       env=env, cwd=ROOT, check=True, stdout=log, timeout=1200)
    before = measure(scratch)
    subprocess.run(["node", HERE / "sdk-constructor-abi.mjs", binding, frames, cells],
                   check=True, cwd=ROOT, timeout=180)
    if before != measure(scratch):
        raise ValueError("constructor frames changed during readback")
    for name, body in before.items():
        NAMED["record"](scratch / "readbacks" / name, scratch / "ctor/noctium.json", ROOT, body)


def measure(scratch):
    """Read the kept rows, client and artifacts of a finished native run again."""
    directory = scratch / "constructor-conformance"
    check_inputs(scratch, runtime=True)
    NAMED["passed"](directory / "native.log", (CASE,))
    counts = check_frames(scratch / "initializer-abi/lean.jsonl",
                          scratch / "inspect-abi/constructor.ndjson", directory / "cells.ndjson")
    body = {"operation": OPERATION, "releaseCredit": False,
            "proofReportSha256": REPORT, "rustTest": CASE, "clientSha256": CLIENT,
            "artifactSha256": INSPECT["ARTIFACTS"], **counts}
    return {Path(RUNTIME).name: body}


def replay(scratch, exporter, runtime):
    directory = scratch / "constructor-conformance"
    check_inputs(scratch, runtime)
    VERIFY["audit_report"](directory, exporter, module=MODULE, stem="constructor-conformance",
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
