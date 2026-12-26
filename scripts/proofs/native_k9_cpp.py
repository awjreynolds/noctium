"""Compile a public C++17 ABI consumer against one reviewed macOS runtime."""
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CHAIN_PARAMETERS = ROOT / "runtime/tests/fixtures/ledger-parameters/development.params"
MANIFEST = "2ee04b05fec96356c88c14837854afce33f54e6205d58b4a83cae1df2b2c3523"
SRS = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd"
SYNTHETIC = "b88e5f53c9f28e734661ea4aa91a3029aefb55d37e59e2e5279d8c503ca6de20"
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
INVALID = b"NOCTIUM_CPP_K9_INVALID_ARGUMENT\n"


def require(ok):
    if not ok:
        raise ValueError("C++ PrivateClaim check failed")


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def unique(pairs):
    record = dict(pairs)
    require(len(record) == len(pairs))
    return record


def exact(record, fixed, other):
    require(type(record) is dict and record.keys() == fixed.keys() | set(other))
    require(all(type(record[key]) is type(value) and record[key] == value for key, value in fixed.items()))


def decode(completed, *, reject):
    require(completed.returncode == 0 and not completed.stderr)
    if reject:
        require(completed.stdout == INVALID)
        return None
    try:
        request, result, end = completed.stdout.split(b"\n")
        require(end == b"")
        request, result = (json.loads(data, object_pairs_hook=unique) for data in (request, result))
    except (ValueError, RecursionError):
        raise ValueError("C++ PrivateClaim check failed") from None
    exact(request, dict(abiVersion=1, status="need_proof", operation="native.prove.v1",
                        capability="host.prover", profile=PROFILE, encoding="midnight-prove-v2",
                        maxResponseBytes=1048576, k=9, sourceManifestSha256=MANIFEST, srsSha256=SRS),
          {"privatePayloadBytes", "requestId"})
    for key, limit in (("requestId", 2**64 - 1), ("privatePayloadBytes", 1048576)):
        require(type(request[key]) is int and 0 < request[key] <= limit)
    exact(result, dict(abiVersion=1, status="proved", profile=PROFILE, intentEncoding="public-pedersen-commitment",
                       funded=False, submitted=False), {"publicIntentHex", "publicIntentSha256"})
    raw = result["publicIntentHex"]
    require(type(raw) is str and len(raw) % 2 == 0 and re.fullmatch(r"[a-f0-9]+", raw))
    intent = sha256(bytes.fromhex(raw)).hexdigest()
    require(intent == result["publicIntentSha256"])
    return intent


def build(work, library, pin, env):
    staged = work / "libnoctium_runtime.dylib"
    shutil.copyfile(library, staged)
    require(digest(staged) == pin)
    shutil.copyfile(ROOT / "runtime/include/noctium_native.h", work / "noctium_native.h")

    def command(*args):
        return subprocess.run(args, env=env, cwd=work, check=True, capture_output=True, timeout=120).stdout

    # Match the existing C++ K7 driver. The linker stub names the staged library
    # instead of embedding an absolute path to the shared Cargo directory.
    command("xcrun", "tapi", "stubify", "--filetype=tbd-v4", staged, "-o", "original.tbd")
    stub, count = re.subn(r"^install-name:.*$", 'install-name: "@rpath/libnoctium_runtime.dylib"',
                          (work / "original.tbd").read_text(), flags=re.MULTILINE)
    require(count == 1)
    (work / "runtime.tbd").write_text(stub)
    exe = work / "private-claim"
    command("clang++", "-arch", "arm64", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-I", work,
            HERE / "native_k9_cpp.cpp", "runtime.tbd", "-Wl,-rpath,@loader_path", "-o", exe)
    linked = command("otool", "-L", exe).decode().splitlines()[1:]
    require([line.split()[0] for line in linked if "libnoctium_runtime" in line] == ["@rpath/" + staged.name])
    return {"cppRuntime": staged, "cppTests": exe}


def replay(work, fixture, *, library=None, library_sha256=None):
    require(library is not None and library.is_file() and not library.is_symlink()
            and type(library_sha256) is str and re.fullmatch(r"[0-9a-f]{64}", library_sha256)
            and digest(library) == library_sha256)
    require(sys.platform == "darwin" and platform.machine() == "arm64")
    env = {name: os.environ[name] for name in ("PATH", "HOME", "DEVELOPER_DIR") if name in os.environ}
    env.update(TMPDIR=str(work), CLANG_MODULE_CACHE_PATH=str(work / "clang"))
    files = build(work, library, library_sha256, env)
    pins = {name: digest(f) for name, f in files.items()}
    require(pins["cppRuntime"] == library_sha256)
    require(digest(fixture / "bundle/manifest.json") == MANIFEST and digest(fixture / "srs") == SRS
            and digest(fixture / "synthetic-claim.json") == SYNTHETIC)
    target = json.loads((fixture / "target.json").read_bytes(), object_pairs_hook=unique)
    exact(target, dict(abiVersion=1, profile=PROFILE, trustedManifestSha256=MANIFEST,
                       proofParametersSha256=SRS, k=9, ttl=2000000000), set())

    def run(bundle, inputs, *, reject):
        descriptor = work / "descriptor.json"
        descriptor.write_text(json.dumps(dict(target, bundleDirectory=str(bundle),
                                              proofServiceCapability="host.prover", maxResponseBytes=1048576)))
        require(pins == {name: digest(f) for name, f in files.items()})
        result = subprocess.run([files["cppTests"], "reject" if reject else "prove",
                                 descriptor, inputs, CHAIN_PARAMETERS, fixture / "srs"],
                                cwd=work, env=env, capture_output=True, timeout=240)
        return decode(result, reject=reject)

    bundle, inputs = fixture / "bundle", fixture / "synthetic-claim.json"
    intent = run(bundle, inputs, reject=False)
    with tempfile.TemporaryDirectory(dir=work) as temp:
        changed = Path(temp) / "synthetic.json"
        raw = inputs.read_bytes()
        require(raw.count(b'"secret": "42"') == 1)
        changed.write_bytes(raw.replace(b'"secret": "42"', b'"secret": "0"'))
        run(bundle, changed, reject=True)
    for name in ("keys/entrypoint.verifier", "plan/entrypoint.impact.json"):
        with tempfile.TemporaryDirectory(dir=work) as temp:
            altered = Path(temp) / "bundle"
            shutil.copytree(bundle, altered)
            path = altered / name
            data = bytearray(path.read_bytes())
            data[-1] ^= 1
            path.write_bytes(data)
            run(altered, inputs, reject=True)
    require(pins == {name: digest(f) for name, f in files.items()})
    return dict(status="proved", proofVerified=True, operation="PrivateClaim.claim", profile=PROFILE,
                k=9, manifestSha256=MANIFEST, proofParametersSha256=SRS, publicIntentSha256=intent,
                wrongSecretRejected=True, alteredPlanRefused=True, alteredVerifierRefused=True,
                funded=False, submitted=False, transactionSubmitted=False, binaries=pins)
