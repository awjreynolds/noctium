"""Prepare pinned synthetic K9 inputs and adapt local Rust/C++ receipt streams.

The caller owns the disposable node, the deliberate replay decision, and the
independent receipt proof audit. Importing this module starts no processes.
"""
from hashlib import sha256
import json
import os
import shutil
import subprocess
import sys

import private_claim_handoff as handoff


def fixture_settings(fixture, record):
    target = json.loads(handoff.K9["target_bytes"](record["material"]))
    target.update(bundleDirectory=str(fixture / "bundle"), proofServiceCapability="host.prover",
                  maxResponseBytes=1_048_576, ttl=1)

    policy = dict(record["specification"]["policy"])
    policy["maxDust"] = str(policy["maxDust"])
    handoff.require(policy["genesis"] == handoff.K7["GENESIS"], "native genesis")
    handoff.require(policy["profile"] == handoff.K9["PROFILE"], "native profile")
    client = dict(abiVersion=1, policy=policy,
                  capabilities=dict(chain="localnet", funding="development", signing="approval", journal="store"))
    endpoint = handoff.K7["ENDPOINT"]
    settings = dict(client, endpoint=endpoint, timeoutMillis=30_000, maxResponseBytes=67_108_864,
                    maxReplayBlocks="100000", publicDevelopmentGenesis=True, parameterSource=endpoint,
                    parameterCache=str(fixture / "params"), journalDirectory=str(fixture / "journal"),
                    dustSrsSha256=handoff.FUNDING["SRS"][12])
    return {name: handoff.encode(value) for name, value in
            (("target.json", target), ("client.json", client), ("localnet.json", settings))}


def funding_pins():
    return {"bls_midnight_2p12": handoff.FUNDING["SRS"][12], **handoff.FUNDING["DUST"]}


def fixture_pins(fixture, record):
    pins = handoff.K9["fixture_pins"](fixture, record["material"])
    pins.update({f"params/{name}": pin for name, pin in funding_pins().items()})
    pins.update({name: sha256(raw).hexdigest() for name, raw in fixture_settings(fixture, record).items()})
    return pins


def stage(host, work, proof_fixture, funding_cache):
    """Copy only verified public and synthetic inputs into a fresh host directory."""
    handoff.require(host in ("rust", "cpp"), "native host")
    for path in (work, proof_fixture, funding_cache):
        handoff.require(path.is_dir() and path.resolve(strict=True) == path, "native directory")
    record = handoff.reviewed_record()
    proof_pins = handoff.K9["fixture_pins"](proof_fixture, record["material"])
    handoff.K9["verify_fixture"](proof_fixture, proof_pins)
    fixture = work / "funded-fixture"
    fixture.mkdir(mode=0o700)
    try:
        for name, pin in proof_pins.items():
            if name != "target.json":
                handoff.copy_pinned(proof_fixture / name, fixture / name, pin)
        for name, pin in funding_pins().items():
            handoff.copy_pinned(funding_cache / name, fixture / "params" / name, pin)
        for name, raw in fixture_settings(fixture, record).items():
            (fixture / name).write_bytes(raw)
        handoff.K9["verify_fixture"](fixture, fixture_pins(fixture, record))
        return fixture
    except (OSError, ValueError):
        shutil.rmtree(fixture)
        raise


def receipts(stdout, returncode, start, *, drop_call_submit=False):
    """Accept a single JSON receipt pair and use the same verifier as Swift/Android."""
    handoff.require(type(returncode) is int, "native exit type")
    handoff.require(returncode == 0, "native exit code")
    handoff.require(type(stdout) is bytes, "native stream type")
    handoff.require(len(stdout) <= handoff.MAX_STREAM, "native stream size")
    lines = stdout.splitlines()
    handoff.require(len(lines) == 1, "native line count")
    try:
        record = json.loads(lines[0].decode("utf-8"), object_pairs_hook=handoff.K7["unique"])
    except (UnicodeDecodeError, json.JSONDecodeError):
        raise ValueError("invalid native receipt JSON") from None
    return handoff.project_result(record, start, drop_call_submit)


def runner(host, work, fixture, binary, binary_sha256, *, runtime=None, runtime_sha256=None,
           drop_call_submit=False):
    """Stage caller-pinned executables and return a one-shot receipt runner.

    C++ uses an adjacent runtime library loaded by its loader-relative link.
    Rust must be a standalone executable.
    """
    handoff.require(type(drop_call_submit) is bool, "native recovery flag")
    handoff.require(host in ("rust", "cpp"), "runner host")
    handoff.require(fixture == work / "funded-fixture", "fixture location")
    handoff.require(fixture.resolve(strict=True) == fixture, "fixture path")
    handoff.require(handoff.digest(binary_sha256), "binary digest")
    handoff.require(os.access(binary, os.X_OK), "executable permission")
    handoff.require((runtime is None) == (host == "rust"), "runtime selection")
    handoff.require(handoff.digest(runtime_sha256) if host == "cpp" else runtime_sha256 is None, "runtime digest")
    expected = fixture_pins(fixture, handoff.reviewed_record())
    handoff.K9["verify_fixture"](fixture, expected)

    binaries = work / "native-host-bin"
    binaries.mkdir(mode=0o700)
    key = "rustTests" if host == "rust" else "cppTests"
    exe = binaries / ("sdk_private_claim_localnet" if host == "rust" else "native_client_cpp_smoke")
    try:
        handoff.copy_pinned(binary, exe, binary_sha256)
        exe.chmod(0o500)
        files = {key: exe}
        pins = {key: binary_sha256}
        if host == "cpp":
            handoff.require(sys.platform == "darwin" or sys.platform.startswith("linux"), "native platform")
            suffix = "dylib" if sys.platform == "darwin" else "so"
            files["cppRuntime"] = binaries / f"libnoctium_runtime.{suffix}"
            handoff.copy_pinned(runtime, files["cppRuntime"], runtime_sha256)
            files["cppRuntime"].chmod(0o400)
            pins["cppRuntime"] = runtime_sha256
    except (OSError, ValueError):
        shutil.rmtree(binaries)
        raise

    arguments = [exe, fixture] if host == "rust" else [exe, "private-claim", fixture]
    if drop_call_submit:
        arguments.insert(-1, "--drop-call-submit")
    invoked = False

    def check_pins(paths, expected_pins):
        handoff.require({name: handoff.file_pin(path) for name, path in paths.items()} == expected_pins, "staged binary pins")

    def run(start):
        nonlocal invoked
        handoff.require(not invoked, "runner already invoked")
        handoff.require(not (fixture / "journal").exists(), "existing journal")
        handoff.K7["start_height"](start)
        handoff.K9["verify_fixture"](fixture, expected)
        check_pins(files, pins)
        invoked = True
        result = subprocess.run(arguments, cwd=work, env={}, stdout=subprocess.PIPE,
                                stderr=subprocess.DEVNULL, timeout=600)
        check_pins(files, pins)
        check_pins({name: fixture / name for name in expected}, expected)
        return receipts(result.stdout, result.returncode, start, drop_call_submit=drop_call_submit)

    return run, dict(pins)
