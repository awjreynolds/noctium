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
SOURCE_SHA256 = "4703ebe7ee5f4123089f1b769d255345047278b5cf0e6a971f9e33143caa65f4"
REPORT = "6310aa895e55d2edfe5cae4f8960e373525d276687335aafd4cc270ac8d22f05"
PROOFS = "5a266a1f837fcf84acb159b2c0172ad92e3db709cd75073f9aeba8d907d6d832"
FRAMES = "b4cb4a90bbb1750cba76ad173e9e46309bfc3101cfcfa0652cce5999c3acfbec"
READBACK = runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-readbacks")["sdk-constructor-readback"]
SUPPORT = {
    INITIAL["SOURCE"]: INITIAL["SOURCE_SHA256"],
    INSPECT["SOURCE"]: INSPECT["SOURCE_SHA256"],
    **INITIAL["SUPPORT"],
    **INSPECT["SUPPORT"],
    "proofs/SDKInitializerPolicy.lean": "6e065e52cab24f81dc40e7cd0286c6845c06fe8fdde0d727f599215445c8a159",
    "proofs/SDKInitializerVerification.lean": "728169a68c48caf91f87b33dedeb51d13f8bcb967457fcab981725866f7a6670",
    "proofs/SDKInitializerOperation.lean": "86d5cf9a6ee0fdafb90bbb6f8102f5c66375a628ec34e50233cb2809ff5ab5f8",
    "proofs/SDKInitializerBridge.lean": "bd711ce97d236dc1ca138708787253d50885b2fb29cd2dd43deac93c8efbcfdc",
    "proofs/SDKConstructorInspectPolicy.lean": "789e6baa4afba326ededaa950f4909ffcea4d6ec489ec82268623abaa906a615",
    "proofs/SDKConstructorInspectImpact.lean": "88df2072c5b73a15d6df65381bf5096d237819c76dfadd6b0d5d90b9c634684f",
    "proofs/SDKConstructorInspectRelation.lean": "b16fc8c7448bb48980fbb138409b91e2a4b203697a1234f23b82f65b83c8ca18",
    "scripts/proofs/sdk-constructor-abi.mjs": "9e9b6c2c593f391939d856ce1e4410cfcc55043442863518a4cb7379a052f25c",
    "runtime/tests/sdk_constructor_abi.rs": "7564cf916c0a5106db57d0db092399e51c368fefd2e03fbf389125b6330fb6df",
    "runtime/tests/common/cell_snapshot.rs": "56e6df9fc6c00465ed0094c7a9af806fb573ca947201dc3a9e0fb736ab86b440",
    "runtime/src/constructor.rs": "dec47e73fd43c99a44d605c59d88a843f2719ac10c7847ac3374e82b8cbe66ec",
    "runtime/src/collection_ffi.rs": "7351719417b706d9a7c7541139289a798f3998f64ad7989937aaaca74de4ebb7",
    "runtime/src/lib.rs": "cae72f0b078078e31268d348c1e266c7807050522cc6307587f24a58b09bb6e2",
    "runtime/src/native_ffi.rs": "91d582ad569174089f30cafddcdba1305ba31b3f884cec5d6ca902c7d0f5bf1b",
    "runtime/Cargo.lock": "f69f2fc71880e48b207c21ae90de6d0b5568a73a793c458f915d35571d8db59f",
}
CLIENT = {
    **NAMED["CLIENT"],
    "dist/ConstructorPreflight.inspect.js": "8244559d9ac272fafed59e681cea06cd13255e38981f80a8fcc4bc62dc66eafd",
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
