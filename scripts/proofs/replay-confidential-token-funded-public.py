#!/usr/bin/env python3
"""Replay one funded ConfidentialToken mint and emit checked public evidence.

All emitted artifacts, temporary bundles, SRS copies, and test-driver scratch
live under one temporary directory and are removed before this command exits.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterator
import contextlib
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import secrets
import signal
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request


ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT.parents[2] if ROOT.parent.name == "worktrees" else ROOT
USE_CHECKOUT_TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"]
EXPERIMENTS = CACHE / "build/experiments"
TOKEN_SOURCE = ROOT / "examples/openzeppelin/ConfidentialToken.lean"
CALLER_SOURCE = ROOT / "examples/openzeppelin/ConfidentialTokenComposition.lean"
PROFILE = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
TOOL_MANIFEST = CACHE / "build/zkir/build-manifest.json"
ZKIR = CACHE / "build/zkir/bin/zkir"
VERIFIED_TOOL = runpy.run_path(str(ROOT / "scripts/zkir/native_tool.py"))["verified_tool"]
VERIFIED_PARAMS = CACHE / "build/verified-params"
CHAIN = runpy.run_path(str(ROOT / "scripts/development_chain.py"))
NODE_IMAGE = CHAIN["NODE_IMAGE"]
RELAY_IMAGE = CHAIN["RELAY_IMAGE"]
GENESIS = CHAIN["GENESIS"]
PROFILE_NAME = "midnight-ledger-10-zkir-4.0.0-rc.2"
DEFAULT_RPC_PORT = 29944
RPC_URL = f"http://127.0.0.1:{DEFAULT_RPC_PORT}"
committed_compiler = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["committed_compiler"]
PARAMETERS = runpy.run_path(str(ROOT / "scripts/proving_parameters.py"))
SRS = PARAMETERS["SRS"]
OPERATIONS = {
    "caller": ("OpenZeppelinPort.TokenMinter", "claimMint"),
    "register": ("OpenZeppelinPort.ConfidentialToken", "registerWithKey"),
    "mint": ("OpenZeppelinPort.ConfidentialToken", "mint"),
}
RECEIPT_ORDER = ("deployToken", "deployCaller", "registerWithKey", "claimMintAndMint")
RECEIPT_EVENTS = ("Deploy", "Deploy", "Call", "Call")
OPERATION_ORDER = tuple(OPERATIONS)
STOP_SECONDS = 15
KILL_SECONDS = 10
HEX_256 = re.compile(r"[0-9a-f]{64}\Z")
CHANGED_DRIVER = re.compile(
    r"(?m)^Review changed test driver (confidential_token|refusal)\.rs before replay$")
# Development fixture policy in runtime/tests/confidential_token.rs.
DUST_FUNDING_SEGMENT = 2
DUST_MAX_SPENDS = 8
DUST_MAX_SPECKS = 10**22


class ReplayError(RuntimeError):
    """Raised when an input or replay result fails a public check."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ReplayError(message)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_sha(path: Path) -> str:
    if not path.is_file():
        raise ReplayError(f"required file missing: {path.name}")
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def canonical_bytes(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False).encode("utf-8")


def canonical_report_sha256(value: dict) -> str:
    without_digest = {key: item for key, item in value.items()
                      if key != "canonicalReportSha256"}
    return sha256(canonical_bytes(without_digest))


def checked_hex(value: object, name: str) -> str:
    require(isinstance(value, str) and HEX_256.fullmatch(value) is not None,
            f"invalid public digest: {name}")
    return value


def checked_height(value: object, name: str) -> int:
    require(isinstance(value, int) and not isinstance(value, bool) and value >= 0,
            f"invalid public height: {name}")
    return value


def emission_failure_category(stdout: str, stderr: str) -> str:
    """Classify compiler messages without copying source text, paths or values."""
    for marker, category in (
        ("unknown module prefix", "module search path"),
        ("object file", "compiled module"),
        ("invalid import", "module import"),
        ("maximum heartbeats", "Lean heartbeat limit"),
        ("maximum recursion depth", "Lean recursion limit"),
        ("no space left on device", "disk capacity"),
        ("permission denied", "filesystem permission"),
        ("noctium: error:", "Noctium compiler diagnostic"),
        ("error:", "Lean diagnostic"),
    ):
        if marker in stderr or marker in stdout:
            return category
    return "unclassified compiler failure"


def native_failure_category(stdout: str, stderr: str) -> str:
    """Keep native diagnostics private, including assertion values and paths."""
    refused = CHANGED_DRIVER.search(stderr)
    if refused:
        return refused.group()
    for marker, category in (
        ("settled mint negative", "settlement negative control"),
        ("unexpected settled mint statement width", "statement width"),
        ("settled mint caller claim", "caller claim"),
        ("settled mint membership differs", "membership projection"),
        ("entering token map declaration", "map declaration"),
        ("entering token map", "map layout"),
        ("entering token state layout", "state layout"),
        ("entering mint state differs", "registration snapshot"),
        ("settled mint link differs", "sealed offer"),
        ("mint membership child", "membership child"),
        ("recipient membership child", "finalized membership"),
        ("could not compile", "native compilation"),
        ("timed out", "native timeout"),
        ("panicked at", "native panic"),
        ("test result: FAILED", "native test"),
    ):
        if marker in stderr or marker in stdout:
            return category
    return "unclassified native failure"


@contextlib.contextmanager
def interruptible_children() -> Iterator[None]:
    """Let a child started here receive SIGINT.

    A child inherits a signal that is ignored, as in a background shell job, or blocked.
    terminate_process_tree could then only kill it, and it would leave its scratch
    directory behind.
    """
    if os.name != "posix":
        yield
        return
    ignored = signal.getsignal(signal.SIGINT) is signal.SIG_IGN
    if ignored:
        signal.signal(signal.SIGINT, signal.default_int_handler)
    try:
        mask = signal.pthread_sigmask(signal.SIG_UNBLOCK, [signal.SIGINT])
        try:
            yield
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, mask)
    finally:
        if ignored:
            signal.signal(signal.SIGINT, signal.SIG_IGN)


def run(args: list[str], *, env: dict[str, str], timeout: int = 1800,
        label: str) -> subprocess.CompletedProcess[str]:
    try:
        with interruptible_children():
            process = subprocess.Popen(args, cwd=ROOT, env=env, text=True,
                                       stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                       start_new_session=(os.name == "posix"))
    except OSError as error:
        raise ReplayError(f"{label} could not start") from error
    try:
        stdout, stderr = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired as error:
        try:
            terminate_process_tree(process)
        except Exception as cleanup_error:
            raise ReplayError(f"{label} timed out and child-process cleanup failed") from cleanup_error
        raise ReplayError(f"{label} timed out") from error
    except BaseException as error:
        try:
            terminate_process_tree(process)
        except Exception:
            if hasattr(error, "add_note"):
                error.add_note("child-process cleanup failed")
        raise
    if process.returncode:
        message = f"{label} failed with exit code {process.returncode}"
        if label in {"caller source emission", "token source emission"}:
            message += f" ({emission_failure_category(stdout, stderr)})"
        elif label == "funded mint native assurance":
            message += f" ({native_failure_category(stdout, stderr)})"
        raise ReplayError(message)
    return subprocess.CompletedProcess(args, process.returncode, stdout, stderr)


def wait_until_group_is_gone(process: subprocess.Popen) -> None:
    """Wait until every process of the child's group has ended and was collected.

    macOS refuses a signal to a group of ended processes that nobody has collected yet.
    A process that this user may not signal gives the same error, and it does not go away.
    """
    deadline = time.monotonic() + KILL_SECONDS
    while time.monotonic() < deadline:
        process.poll()
        try:
            os.killpg(process.pid, 0)
        except ProcessLookupError:
            return
        except PermissionError:
            time.sleep(0.01)
    raise ReplayError("child process group did not stop")


def terminate_process_tree(process: subprocess.Popen) -> None:
    """Let the child end by itself after SIGINT, then kill what is left of its group.

    A descendant can miss SIGINT while it starts and keep the output pipes open. So the
    wait is for the child, not for the end of its output.
    """
    def signal_group(signal_number: int) -> None:
        try:
            if os.name == "posix":
                os.killpg(process.pid, signal_number)
            else:
                process.send_signal(signal_number)
        except ProcessLookupError:
            pass
        except PermissionError:
            wait_until_group_is_gone(process)

    signal_group(signal.SIGINT)
    deadline = time.monotonic() + STOP_SECONDS
    try:
        while process.poll() is None and time.monotonic() < deadline:
            with contextlib.suppress(subprocess.TimeoutExpired):
                process.communicate(timeout=0.1)
    except BaseException:
        signal_group(signal.SIGKILL)
        try:
            process.communicate(timeout=KILL_SECONDS)
        except Exception:
            pass
        raise
    # Let the wrapper unwind its temporary directory, then stop any survivor
    # in the owned process group, including Cargo descendants.
    signal_group(signal.SIGKILL)
    try:
        process.communicate(timeout=KILL_SECONDS)
    except subprocess.TimeoutExpired as error:
        raise ReplayError("child process group did not stop") from error


def docker(args: list[str], *, check: bool = True) -> subprocess.CompletedProcess[str]:
    stage = " ".join(args[:2]) if args and args[0] in {
        "container", "image", "network", "volume"
    } else (args[0] if args else "command")
    try:
        result = subprocess.run(["docker", *args], cwd=ROOT, text=True,
                                capture_output=True, timeout=45)
    except subprocess.TimeoutExpired as error:
        raise ReplayError(f"Docker {stage} timed out") from error
    if check and result.returncode:
        detail = sanitize_docker_stderr(result.stderr or result.stdout)
        raise ReplayError(f"Docker {stage} failed: {detail or 'no diagnostic output'}")
    return result


def sanitize_docker_stderr(stderr: str) -> str:
    value = " ".join(stderr.strip().split())
    value = re.sub(r"https?://[^\s\"']+", "<url>", value)
    value = re.sub(r"(?<![A-Za-z0-9])/(?:[^/\s:]+/)*[^/\s:]+", "<path>", value)
    value = re.sub(r"\b[0-9a-fA-F]{32,}\b", "<digest>", value)
    value = re.sub(r"\b([A-Za-z_][A-Za-z0-9_-]*=)[^\s]+",
                   r"\1<redacted>", value)
    value = value[:240]
    return value + ("..." if len(" ".join(stderr.strip().split())) > 240 else "")


def rpc(method: str, params: list | None = None, *, endpoint: str = RPC_URL) -> object:
    body = json.dumps({"jsonrpc": "2.0", "id": 1,
                       "method": method, "params": params or []}).encode()
    request = urllib.request.Request(endpoint, body,
                                    {"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(request, timeout=3) as response:
            result = json.load(response)
    except (OSError, urllib.error.URLError, json.JSONDecodeError) as error:
        raise ReplayError(f"local node RPC failed: {method}") from error
    if "error" in result or "result" not in result:
        raise ReplayError(f"local node RPC returned no result: {method}")
    return result["result"]


def loopback_port_available(port: int) -> bool:
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as probe:
            probe.bind(("127.0.0.1", port))
        return True
    except OSError:
        return False


def ephemeral_loopback_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as probe:
        probe.bind(("127.0.0.1", 0))
        return int(probe.getsockname()[1])


def choose_localnet_port(env: dict[str, str]) -> int:
    override = env.get("NOCTIUM_CONFIDENTIAL_MINT_LOCALNET_PORT")
    if override is not None:
        require(re.fullmatch(r"[0-9]{1,5}", override) is not None,
                "localnet port override must be a decimal u16")
        port = int(override)
        require(1 <= port <= 65_535, "localnet port override is outside the u16 range")
        require(loopback_port_available(port), "requested loopback port is already allocated")
        return port
    if loopback_port_available(DEFAULT_RPC_PORT):
        return DEFAULT_RPC_PORT
    port = ephemeral_loopback_port()
    require(port != DEFAULT_RPC_PORT and loopback_port_available(port),
            "could not select a free loopback port")
    return port


def configure_localnet_endpoint(env: dict[str, str], port: int) -> str:
    require(1 <= port <= 65_535, "localnet port is outside the u16 range")
    endpoint = f"http://127.0.0.1:{port}"
    env["NOCTIUM_CONFIDENTIAL_MINT_NODE"] = endpoint
    env["NOCTIUM_CONFIDENTIAL_MINT_LOCALNET_PORT"] = str(port)
    return endpoint


def current_tree_state() -> tuple[str, str]:
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True,
                          capture_output=True, check=True).stdout.strip()
    status = subprocess.run(["git", "status", "--porcelain"], cwd=ROOT, text=True,
                            capture_output=True, check=True).stdout
    return head, status


def require_clean_tree(expected_head: str | None = None) -> str:
    head, status = current_tree_state()
    require(not status.strip(), "checkout has uncommitted changes")
    if expected_head is not None:
        require(head == expected_head, "checkout revision changed during replay")
    return head


def local_env() -> dict[str, str]:
    env = os.environ.copy()
    # Cargo runs from ROOT even when the adapter is launched from elsewhere.
    env["CARGO_TARGET_DIR"] = str((ROOT / USE_CHECKOUT_TARGET(ROOT, env)).resolve())
    env["CARGO_NET_OFFLINE"] = "true"
    env.setdefault("CARGO_INCREMENTAL", "0")
    env.setdefault("CARGO_PROFILE_TEST_DEBUG", "0")
    cargo = ROOT / (env.get("CARGO_HOME") or CACHE / "build/toolchains/cargo")
    rustup = ROOT / (env.get("RUSTUP_HOME") or CACHE / "build/toolchains/rustup")
    if (cargo / "bin/cargo").is_file() and rustup.is_dir():
        env.update(CARGO_HOME=str(cargo), RUSTUP_HOME=str(rustup))
        env["PATH"] = str(cargo / "bin") + os.pathsep + env.get("PATH", "")
    return env


def build_bundle_tool(env: dict[str, str]) -> Path:
    return build_tool(env, "noctium-bundle", "bin")


def build_tool(env: dict[str, str], name: str, kind: str) -> Path:
    # Cargo's configured target may put the executable under a target triple.
    # A previous host build in debug/ is not evidence for this invocation.
    build = run(["cargo", "+1.100.0", "build", "--offline", "--locked", "--manifest-path",
                 "runtime/Cargo.toml",
                 f"--{kind}", name, "--message-format=json-render-diagnostics"],
                env=env, timeout=1800, label=f"{name} build")
    executables = []
    for line in build.stdout.splitlines():
        try:
            message = json.loads(line)
        except json.JSONDecodeError as error:
            raise ReplayError("invalid Cargo build output") from error
        require(isinstance(message, dict), "invalid Cargo build message")
        if message.get("reason") != "compiler-artifact":
            continue
        target = message.get("target")
        if (isinstance(target, dict) and target.get("name") == name
                and target.get("kind") == [kind]):
            executables.append(message.get("executable"))
    require(len(executables) == 1, "expected exactly one native bundle tool artifact")
    executable = executables[0]
    require(isinstance(executable, str) and executable, "missing native bundle tool path")
    tool = Path(executable)
    require(tool.is_absolute() and tool.is_file() and os.access(tool, os.X_OK),
            "invalid native bundle tool executable")
    return tool


def validate_toolchain() -> None:
    require(file_sha(PROFILE) ==
            "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871",
            "target profile identity changed")
    VERIFIED_TOOL(TOOL_MANIFEST.parent)


def exported_entry(metadata: dict, contract_name: str, entrypoint: str) -> dict:
    contracts = [item for item in metadata.get("contracts", [])
                 if item.get("name") == contract_name]
    require(len(contracts) == 1, f"missing emitted contract: {contract_name}")
    entries = [item for item in contracts[0].get("entrypoints", [])
               if item.get("name") == entrypoint]
    require(len(entries) == 1, f"missing emitted operation: {contract_name}.{entrypoint}")
    return entries[0]


def emitted_witness(metadata: dict, contract_name: str, entrypoint: str) -> dict | None:
    matches = [item for item in metadata.get("hostWitnessPlans", [])
               if item.get("contract") == contract_name
               and item.get("entrypoint") == entrypoint
               and item.get("target") == "entrypoint"]
    require(len(matches) <= 1, f"duplicate emitted witness plan: {entrypoint}")
    return matches[0] if matches else None


def selection(role: str, name: str, path: Path) -> dict[str, str]:
    require(path.is_file(), f"emitted bundle input missing: {name}")
    return {"role": role, "name": name, "input": str(path)}


def key_degree(circuit: Path, env: dict[str, str]) -> int:
    """Measure the size of a circuit and return the degree of its keys."""
    result = run([str(ZKIR), "mock-compile", str(circuit)], env=env,
                 timeout=1800, label=f"{circuit.name} circuit check")
    sizes = {int(size) for size in re.findall(r"\bk=(\d+)\b", result.stdout + result.stderr)}
    require(len(sizes) == 1, f"no single circuit size for {circuit.name}")
    degree = PARAMETERS["key_degree"](sizes.pop())
    require(degree in SRS, f"no pinned K{degree} SRS for {circuit.name}")
    return degree


def copy_parameters(params: Path) -> None:
    """Copy the public parameters that make the keys, the proofs and the DUST fee proof."""
    pins = {f"bls_midnight_2p{k}": pin for k, pin in SRS.items()} | PARAMETERS["DUST"]
    for name, pin in pins.items():
        source, target = VERIFIED_PARAMS / name, params / name
        require(source.is_file() and file_sha(source) == pin,
                f"missing or changed {name}. Run python3 scripts/proving_parameters.py "
                f"--fetch {VERIFIED_PARAMS}")
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)


def bundle_operation(role: str, manifest: dict, manifest_sha: str, compiler_digest: str,
                     circuit: Path, plan: Path, degree: int) -> dict:
    """Describe the operation of a new bundle that holds the emitted circuit and plan."""
    members = {item["role"]: item["sha256"] for item in manifest["entries"]}
    require(members["circuit"] == file_sha(circuit) and members["plan"] == file_sha(plan),
            f"{role} bundle does not hold the emitted circuit and plan")
    return {
        "entrypoint": OPERATIONS[role][1],
        "compilerDigest": compiler_digest,
        "manifestSha256": manifest_sha,
        "circuitSha256": members["circuit"],
        "impactSha256": members["plan"],
        "profileSha256": file_sha(PROFILE),
        "verifierSha256": members["verifierKey"],
        "k": degree,
        "srsSha256": SRS[degree],
    }


def prepare_bundles(env: dict[str, str], work: Path) -> tuple[dict[str, dict], Path, Path]:
    validate_toolchain()
    before_token_sha = file_sha(TOKEN_SOURCE)
    before_caller_sha = file_sha(CALLER_SOURCE)
    tool = build_bundle_tool(env)
    run(["lake", "build", "Noctium:shared", "Noctium.Cli", "Noctium.Compiler", "Noctium.Frontend",
         "Noctium.Semantics", "noctium"], env=env, timeout=1800, label="compiler build")
    compiler = committed_compiler(
        ROOT, *(path.relative_to(ROOT) for path in (TOKEN_SOURCE, CALLER_SOURCE, PROFILE)), proof=True)

    # The caller imports the token. Build that import from this checkout and
    # prefer it to any existing example module, including on a warm builder.
    modules = work / "oleans"
    token_module = modules / TOKEN_SOURCE.relative_to(ROOT).with_suffix(".olean")
    token_module.parent.mkdir(parents=True)
    lake_path = run(["lake", "env", "printenv", "LEAN_PATH"], env=env,
                    label="resolve Lean imports").stdout.strip()
    lean_env = dict(env, NOCTIUM_USE_LEAN_PATH="1",
                    LEAN_PATH=str(modules) + os.pathsep + lake_path)
    run(["lean", "-o", str(token_module), str(TOKEN_SOURCE)], env=lean_env,
        label="build caller token import")

    emissions: dict[str, tuple[Path, dict]] = {}
    for label, source in (("caller", CALLER_SOURCE), ("token", TOKEN_SOURCE)):
        output = work / f"emitted-{label}"
        output.mkdir()
        run(["lean", "--run", "NoctiumMain.lean", "compile",
             str(source), "--target", str(PROFILE), "--emit", "ledger", "--emit",
             "witness", "--output", str(output)], env=lean_env, timeout=1800,
            label=f"{label} source emission")
        metadata = json.loads((output / "noctium.json").read_text())
        emissions[label] = (output, metadata)

    bundles_root = work / "bundles"
    bundles_root.mkdir()
    params = work / "params"
    params.mkdir()
    env["MIDNIGHT_PP"] = str(params)
    copy_parameters(params)
    expected_operations: dict[str, dict] = {}

    for role in OPERATION_ORDER:
        contract, entrypoint = OPERATIONS[role]
        output, metadata = emissions["caller" if role == "caller" else "token"]
        entry = exported_entry(metadata, contract, entrypoint)
        circuit = output / entry["nativeCircuitFile"]
        plan = output / entry["nativePlanFile"]
        degree = key_degree(circuit, env)

        files = [selection("source", "examples/openzeppelin/ConfidentialToken.lean",
                           TOKEN_SOURCE),
                 selection("circuit", circuit.name, circuit),
                 selection("plan", plan.name, plan),
                 selection("metadata", "noctium.json", output / "noctium.json"),
                 selection("abi", "noctium_native.h", compiler.header),
                 selection("profile", "target.json", PROFILE),
                 selection("toolchain", "native-zkir.json", TOOL_MANIFEST)]
        if role == "caller":
            files.append(selection("source", "examples/openzeppelin/ConfidentialTokenComposition.lean",
                                   CALLER_SOURCE))
        witness = emitted_witness(metadata, contract, entrypoint)
        if role == "caller":
            require(witness is None, "caller operation unexpectedly gained a host witness")
        else:
            require(witness is not None, f"current {role} operation has no witness plan")
            files.extend((selection("witnessBinding", witness["bindingFile"],
                                    output / witness["bindingFile"]),
                          selection("witnessControl", witness["controlFile"],
                                    output / witness["controlFile"])))

        recipe = work / f"{role}.recipe.json"
        recipe.write_text(json.dumps({"schemaVersion": 2, "compilerDigest": compiler.digest,
                                      "files": files}, sort_keys=True) + "\n")
        bundle = bundles_root / f"{role}-bundle"
        assembled = run([str(tool), "assemble", str(recipe), str(bundle)],
                        env=env, timeout=1800, label=f"{role} bundle assembly")
        try:
            manifest_sha = json.loads(assembled.stdout)["manifestSha256"]
        except (json.JSONDecodeError, KeyError, TypeError) as error:
            raise ReplayError(f"{role} bundle assembler returned no manifest identity") from error
        checked_hex(manifest_sha, f"{role} manifest")
        run([str(tool), "verify", str(bundle), manifest_sha], env=env,
            timeout=1800, label=f"{role} bundle verification")
        manifest = json.loads((bundle / "manifest.json").read_text())
        require(manifest.get("compiler", {}).get("sourceDigest") == compiler.digest,
                f"{role} bundle does not bind the current compiler")
        require(manifest.get("profile") == PROFILE_NAME,
                f"{role} bundle has the wrong profile")
        require(file_sha(bundle / "manifest.json") == manifest_sha,
                f"{role} bundle manifest digest changed")

        expected_operations[role] = bundle_operation(
            role, manifest, manifest_sha, compiler.digest, circuit, plan, degree)

    require(file_sha(TOKEN_SOURCE) == before_token_sha
            and file_sha(CALLER_SOURCE) == before_caller_sha,
            "ConfidentialToken source changed during bundle preparation")
    return expected_operations, bundles_root, params


def validate_chain(chain: object) -> dict:
    require(isinstance(chain, dict), "receipt chain identity missing")
    expected = {
        "networkId": "undeployed",
        "genesis": GENESIS,
        "profile": PROFILE_NAME,
        "specVersion": CHAIN["SPEC_VERSION"],
        "transactionVersion": 4,
    }
    for key, value in expected.items():
        require(chain.get(key) == value, f"receipt chain field changed: {key}")
    return expected


def validate_report(raw_report: object, expected_operations: dict[str, dict],
                    revision: str) -> dict:
    require(isinstance(raw_report, dict) and raw_report.get("version") == 1,
            "funded mint public report version changed")
    require(set(raw_report.get("receipts", {})) == set(RECEIPT_ORDER),
            "funded mint public report has the wrong receipt set")
    require(len(raw_report.get("operations", [])) == len(OPERATION_ORDER),
            "funded mint public report has the wrong operation count")

    runtime_code = checked_hex(raw_report.get("runtimeCode"), "runtime code hash")
    metadata_fingerprint = checked_hex(raw_report.get("metadataFingerprint"),
                                       "metadata fingerprint")
    operations = []
    for role, actual in zip(OPERATION_ORDER, raw_report["operations"], strict=True):
        require(isinstance(actual, dict), f"{role} operation identity is malformed")
        expected = expected_operations[role]
        keys = ("entrypoint", "compilerDigest", "manifestSha256", "circuitSha256",
                "impactSha256", "profileSha256", "verifierSha256", "k", "srsSha256")
        clean = {key: actual.get(key) for key in keys}
        require(clean == expected, f"{role} operation identity does not match its fresh bundle")
        for key in ("compilerDigest", "manifestSha256", "circuitSha256", "impactSha256",
                    "profileSha256", "verifierSha256", "srsSha256"):
            checked_hex(clean[key], f"{role} {key}")
        operations.append(clean)

    raw_receipts = raw_report["receipts"]
    receipts: dict[str, dict] = {}
    for name, expected_event in zip(RECEIPT_ORDER, RECEIPT_EVENTS, strict=True):
        actual = raw_receipts[name]
        require(isinstance(actual, dict), f"{name} receipt is malformed")
        chain = validate_chain(actual.get("chain"))
        require(actual.get("event") == expected_event,
                f"{name} receipt event changed")
        receipt = {
            "event": expected_event,
            "chain": chain,
            "inclusionHash": checked_hex(actual.get("inclusionHash"), name + " inclusion hash"),
            "inclusionHeight": checked_height(actual.get("inclusionHeight"), name + " inclusion height"),
            "finalizedHash": checked_hex(actual.get("finalizedHash"), name + " finalized hash"),
            "finalizedHeight": checked_height(actual.get("finalizedHeight"), name + " finalized height"),
            "extrinsicBlake2b256": checked_hex(actual.get("extrinsicBlake2b256"), name + " extrinsic hash"),
            "extrinsicIndex": checked_height(actual.get("extrinsicIndex"), name + " extrinsic index"),
            "transactionId": checked_hex(actual.get("transactionId"), name + " transaction id"),
            "intentId": checked_hex(actual.get("intentId"), name + " intent id"),
            "contractAddress": checked_hex(actual.get("contractAddress"), name + " contract address"),
            "stateSha256": checked_hex(actual.get("stateSha256"), name + " state digest"),
            "secondaryStateSha256": actual.get("secondaryStateSha256"),
            "ledgerParametersSha256": checked_hex(actual.get("ledgerParametersSha256"), name + " ledger parameters"),
        }
        require(receipt["finalizedHeight"] >= receipt["inclusionHeight"],
                f"{name} finalized before inclusion")
        require(isinstance(receipt["secondaryStateSha256"], dict),
                f"{name} secondary state map is malformed")
        secondary = receipt["secondaryStateSha256"]
        for address, digest in secondary.items():
            checked_hex(address, name + " secondary address")
            checked_hex(digest, name + " secondary state")
        receipts[name] = receipt

    heights = [receipts[name]["inclusionHeight"] for name in RECEIPT_ORDER]
    require(heights == sorted(set(heights)), "receipt inclusion heights are not strictly ordered")
    for field in ("transactionId", "intentId", "extrinsicBlake2b256"):
        values = [receipts[name][field] for name in RECEIPT_ORDER]
        require(len(values) == len(set(values)), f"receipt {field} values are not distinct")
    token_address = receipts["deployToken"]["contractAddress"]
    caller_address = receipts["deployCaller"]["contractAddress"]
    require(token_address != caller_address, "token and caller deployments share an address")
    require(receipts["registerWithKey"]["contractAddress"] == token_address,
            "registration receipt names the wrong contract")
    require(receipts["claimMintAndMint"]["contractAddress"] == caller_address,
            "mint receipt names the wrong caller contract")
    require(receipts["claimMintAndMint"]["secondaryStateSha256"] == {token_address:
            receipts["claimMintAndMint"]["secondaryStateSha256"].get(token_address)},
            "mint receipt has unexpected secondary contract state")

    deployments = raw_report.get("deployments")
    require(isinstance(deployments, list) and len(deployments) == 2,
            "expected two finalized deployments")
    for slot, (role, name) in enumerate((("caller", "deployCaller"), ("mint", "deployToken"))):
        entry = deployments[slot]
        operation = expected_operations[role]
        require(isinstance(entry, dict) and type(entry.get("slot")) is int and entry == {
            "slot": slot,
            "contractAddress": receipts[name]["contractAddress"],
            "entrypoint": operation["entrypoint"],
            "profileSha256": operation["profileSha256"],
            "verifierSha256": operation["verifierSha256"],
            "intentId": receipts["claimMintAndMint"]["intentId"],
            "stateSha256": receipts[name]["stateSha256"],
        }, f"installed deployment mismatch at slot {slot}")

    public = {
        "schemaVersion": 1,
        "compilerRevision": revision,
        "genesis": GENESIS,
        "profile": PROFILE_NAME,
        "runtimeCodeHash": runtime_code,
        "metadataFingerprintSha256": metadata_fingerprint,
        "operations": operations,
        "deployments": deployments,
        "receipts": receipts,
    }
    public["canonicalReportSha256"] = canonical_report_sha256(public)
    return public


def verify_receipts_live(public: dict, rpc_call=rpc) -> None:
    require(rpc_call("chain_getBlockHash", [0]) == "0x" + GENESIS,
            "live local node genesis changed")
    current_finalized = rpc_call("chain_getFinalizedHead")
    require(isinstance(current_finalized, str) and current_finalized.startswith("0x"),
            "live local node returned no finalized head")
    finalized_header = rpc_call("chain_getHeader", [current_finalized])
    require(isinstance(finalized_header, dict), "live finalized header missing")
    latest_finalized_height = int(finalized_header["number"], 16)

    for name in RECEIPT_ORDER:
        receipt = public["receipts"][name]
        inclusion_height = receipt["inclusionHeight"]
        finalized_height = receipt["finalizedHeight"]
        inclusion_hash = receipt["inclusionHash"]
        finalized_hash = receipt["finalizedHash"]
        require(rpc_call("chain_getBlockHash", [inclusion_height]) == "0x" + inclusion_hash,
                f"{name} inclusion block is not canonical")
        require(rpc_call("chain_getBlockHash", [finalized_height]) == "0x" + finalized_hash,
                f"{name} finalized block is not canonical")
        require(finalized_height >= inclusion_height
                and latest_finalized_height >= finalized_height,
                f"{name} receipt is not covered by live finality")
        block = rpc_call("chain_getBlock", ["0x" + inclusion_hash])
        try:
            extrinsic = block["block"]["extrinsics"][receipt["extrinsicIndex"]]
            encoded = bytes.fromhex(extrinsic.removeprefix("0x"))
        except (KeyError, IndexError, TypeError, ValueError) as error:
            raise ReplayError(f"{name} extrinsic is absent from its inclusion block") from error
        actual_extrinsic = hashlib.blake2b(encoded, digest_size=32).hexdigest()
        require(actual_extrinsic == receipt["extrinsicBlake2b256"],
                f"{name} extrinsic digest differs from the inclusion block")


def parse_test_report(stdout: str) -> dict:
    marker = "NOCTIUM_FUNDED_MINT="
    rows = [line.split(marker, 1)[1] for line in stdout.splitlines() if marker in line]
    require(len(rows) == 1, "funded mint test did not emit exactly one public report")
    try:
        value = json.loads(rows[0])
    except json.JSONDecodeError as error:
        raise ReplayError("funded mint test emitted malformed public JSON") from error
    require(isinstance(value, dict), "funded mint test emitted non-object JSON")
    return value


def validate_settled_release(stdout: str, mint_receipt: dict) -> dict:
    """Project only the checked receipt identity and two public verification results."""
    marker = "NOCTIUM_FUNDED_MINT_SETTLED_RELEASE="
    rows = [line[len(marker):] for line in stdout.splitlines() if line.startswith(marker)]
    require(len(rows) == 1, "expected one settled mint release observation")

    def unique_fields(pairs):
        fields = dict(pairs)
        require(len(fields) == len(pairs), "duplicate settled release field")
        return fields

    try:
        actual = json.loads(rows[0], object_pairs_hook=unique_fields)
    except (ValueError, RecursionError) as error:
        raise ReplayError("malformed settled release observation") from error
    expected = {field: mint_receipt[field] for field in ("transactionId", "extrinsicBlake2b256", "intentId")}
    expected.update(schemaVersion=1, claimChecked=True, membershipChecked=True)
    require(isinstance(actual, dict) and actual.keys() == expected.keys()
            and all(type(actual[k]) is type(v) and actual[k] == v for k, v in expected.items()),
            "settled release differs from the verified linked mint")
    return expected


def validate_dust_observation(stdout: str, mint_receipt: dict) -> dict:
    marker = "NOCTIUM_FUNDED_MINT_DUST="
    rows = [line[len(marker):] for line in stdout.splitlines() if line.startswith(marker)]
    require(len(rows) == 1, "funded mint test did not emit exactly one DUST observation")

    def unique_fields(pairs):
        fields = dict(pairs)
        require(len(fields) == len(pairs), "duplicate DUST observation field")
        return fields

    try:
        dust = json.loads(rows[0], object_pairs_hook=unique_fields)
    except json.JSONDecodeError as error:
        raise ReplayError("funded mint test emitted malformed DUST JSON") from error
    require(isinstance(dust, dict) and set(dust) == {
        "transactionId", "extrinsicBlake2b256", "fundingSegment",
        "dustSpendCount", "dustSpentSpecks",
    }, "funded mint DUST observation schema changed")
    require(dust["transactionId"] == mint_receipt["transactionId"],
            "DUST observation transaction differs from the linked mint receipt")
    require(dust["extrinsicBlake2b256"] == mint_receipt["extrinsicBlake2b256"],
            "DUST observation extrinsic differs from the linked mint receipt")
    segment = dust["fundingSegment"]
    require(type(segment) is int and segment == DUST_FUNDING_SEGMENT,
            "wrong DUST funding segment")
    count = dust["dustSpendCount"]
    require(type(count) is int and 1 <= count <= DUST_MAX_SPENDS,
            "invalid DUST spend count")
    specks = dust["dustSpentSpecks"]
    require(isinstance(specks, str) and re.fullmatch(r"[1-9][0-9]{0,22}", specks) is not None
            and count <= int(specks) <= DUST_MAX_SPECKS, "invalid DUST spend total")
    return dust


def prepare_field_checker(env: dict[str, str], work: Path, operations: dict[str, dict]) -> Path:
    # Build before starting the test network. Only a success marker leaves the owner.
    root = work / "field-check"
    root.mkdir(mode=0o700)
    circuit = work / "emitted-token/OpenZeppelinPort.ConfidentialToken.mint.zkir"
    require(file_sha(circuit) == operations["mint"]["circuitSha256"], "wrong field replay circuit")
    caller = work / "emitted-caller/OpenZeppelinPort.TokenMinter.claimMint.zkir"
    require(file_sha(caller) == operations["caller"]["circuitSha256"],
            "wrong caller replay circuit")
    tool = build_tool(env, "mint_processor_oracle", "example")
    run(["bash", "-euo", "pipefail", "-c", """
        unset LEAN_PATH LEAN_SRC_PATH
        scratch=$1
        source scripts/proofs/mint-source-closure.sh --proof-only \\
            proofs.ConfidentialTokenMintProcessorCases proofs.ConfidentialTokenMintProcessorStatement \\
            proofs.ConfidentialTokenClaimObservation
        printf '%s' "$scratch/oleans:$base_lean_path" > "$scratch/lean-path"
    """, "mint-fields", str(root)], env=env, timeout=1800, label="field replay build")
    env.update(NOCTIUM_MINT_FIELD_CHECKER=str(ROOT / "scripts/proofs/check-owner-mint-fields.py"),
               NOCTIUM_MINT_FIELD_DIR=str(root), NOCTIUM_MINT_FIELD_ORACLE=str(tool))
    return root


def run_funded_test(env: dict[str, str]) -> str:
    name = "confidential_token_funded_mint_finalizes_registered_key_and_checked_pair"
    args = ["python3", "-B", "scripts/proofs/run-native-assurance.py", "--localnet",
            "confidential_token", name,
            "--", "--ignored", "--exact", "--nocapture"]
    result = run(args, env=env, timeout=2400, label="funded mint native assurance")
    require(result.stdout.splitlines().count(f"test {name} ... ok") == 1, "funded mint selection")
    return result.stdout


def start_localnet(name: str, owned: dict[str, str | None], port: int = DEFAULT_RPC_PORT,
                   rpc_call=None) -> None:
    rpc_call = rpc_call or rpc
    owned.update(network=name, node=name + "-node", relay=name + "-relay")
    docker(["image", "inspect", NODE_IMAGE, "--format", "{{.Id}}"])
    docker(["image", "inspect", RELAY_IMAGE, "--format", "{{.Id}}"])
    docker(["network", "create", "--internal", name])
    docker(["run", "--pull", "never", "--rm", "-d", "--network", name,
            "--name", owned["node"], "--cap-drop", "ALL", "--security-opt",
            "no-new-privileges", "--cpus=2", "--memory=3g", "--pids-limit=512",
            "--env", "CFG_PRESET=dev", NODE_IMAGE, "--dev", "--force-authoring",
            "--base-path", "/tmp/noctium-dev", "--no-telemetry", "--reserved-only",
            "--state-pruning", "archive", "--blocks-pruning", "archive",
            "--rpc-external", "--rpc-cors", "all"])
    forward = ("const net=require('net');net.createServer(s=>{const t=net.connect(9944,'"
               + owned["node"] + "');s.pipe(t);t.pipe(s);s.on('error',()=>t.destroy());"
               "t.on('error',()=>s.destroy());}).listen(9944,'0.0.0.0');")
    docker(["run", "--pull", "never", "--rm", "-d", "--read-only", "--name", owned["relay"],
            "--cap-drop", "ALL", "--security-opt", "no-new-privileges", "-p",
            f"127.0.0.1:{port}:9944", "--entrypoint", "node", RELAY_IMAGE, "-e", forward])
    docker(["network", "connect", name, owned["relay"]])
    for _ in range(60):
        try:
            if rpc_call("chain_getBlockHash", [0]) == "0x" + GENESIS:
                break
        except ReplayError:
            time.sleep(1)
    else:
        raise ReplayError("isolated development node did not report the pinned genesis")
    time.sleep(20)
    head = rpc_call("chain_getHeader")
    require(isinstance(head, dict), "isolated development node returned no head")
    height = int(head["number"], 16)
    require(0 < height < 100, "isolated development node failed warmup")


def _exists(kind: str, name: str) -> bool:
    result = docker([kind, "inspect", name], check=False)
    if result.returncode == 0:
        return True
    output = result.stdout + result.stderr
    if ("No such object" in output or "No such container" in output
            or "not found" in output):
        return False
    raise ReplayError(f"cannot inspect owned Docker {kind}")


def cleanup_localnet(network: str | None, node: str | None, relay: str | None) -> None:
    first_error: Exception | None = None
    for kind, name in (("container", relay), ("container", node), ("network", network)):
        if name is None:
            continue
        try:
            if _exists(kind, name):
                if kind == "container":
                    docker([kind, "rm", "--force", name])
                else:
                    docker([kind, "rm", name])
            if _exists(kind, name):
                raise ReplayError(f"owned Docker {kind} remains after cleanup")
        except Exception as error:  # finish removing other owned resources too
            if first_error is None:
                first_error = error
    if first_error is not None:
        raise ReplayError("owned Docker cleanup failed") from first_error


def run_replay(*, include_release: bool) -> tuple[dict, dict, dict | None]:
    if not EXPERIMENTS.is_dir():
        raise ReplayError("project build/experiments directory is missing")
    revision = require_clean_tree()
    require(file_sha(TOKEN_SOURCE), "ConfidentialToken source missing")
    require(file_sha(CALLER_SOURCE), "ConfidentialToken caller source missing")
    validate_toolchain()
    env = local_env()
    env.pop("NOCTIUM_MINT_SETTLED_RELEASE", None)
    if include_release:
        env["NOCTIUM_MINT_SETTLED_RELEASE"] = "1"
    localnet_port = choose_localnet_port(env)
    localnet_endpoint = configure_localnet_endpoint(env, localnet_port)
    rpc_call = lambda method, params=None: rpc(method, params, endpoint=localnet_endpoint)

    with tempfile.TemporaryDirectory(prefix="mint-funded-public-", dir=EXPERIMENTS) as temporary:
        work = Path(temporary)
        expected_operations, bundles_root, params = prepare_bundles(env, work)
        field_check = prepare_field_checker(env, work, expected_operations)
        env.update({
            "NOCTIUM_CONFIDENTIAL_MINT_BUNDLES": str(bundles_root),
            "NOCTIUM_CONFIDENTIAL_MINT_SRS": str(params),
        })
        for role in OPERATION_ORDER:
            upper = role.upper()
            env[f"NOCTIUM_CONFIDENTIAL_MINT_{upper}_SHA256"] = expected_operations[role]["manifestSha256"]
            env[f"NOCTIUM_CONFIDENTIAL_MINT_{upper}_SRS_SHA256"] = expected_operations[role]["srsSha256"]

        require_clean_tree(revision)
        name = "noctium-mint-funded-" + secrets.token_hex(6)
        owned: dict[str, str | None] = {"network": None, "node": None, "relay": None}
        public = None
        active_error: BaseException | None = None
        try:
            start_localnet(name, owned, localnet_port, rpc_call)
            stdout = run_funded_test(env)
            raw_report = parse_test_report(stdout)
            for role in ("mint", "claim"):
                marker = field_check / f"{role}-passed"
                require(marker.is_file() and marker.read_bytes() == b"passed",
                        f"missing owner-local {role} field comparison")
            public = validate_report(raw_report, expected_operations, revision)
            mint = public["receipts"]["claimMintAndMint"]
            dust = validate_dust_observation(stdout, mint)
            release = validate_settled_release(stdout, mint) if include_release else None
            verify_receipts_live(public, rpc_call)
            require_clean_tree(revision)
        except BaseException as error:
            active_error = error
            raise
        finally:
            try:
                cleanup_localnet(owned["network"], owned["node"], owned["relay"])
            except Exception as cleanup_error:
                if active_error is None:
                    raise
                active_error.add_note("owned Docker cleanup failed")
        require(public is not None, "funded replay did not produce public evidence")
        require_clean_tree(revision)
        return public, dust, release


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--include-dust", action="store_true",
                        help="also print the verified public spend summary for the linked mint")
    parser.add_argument("--include-release", action="store_true",
                        help="check the settled claim and entering membership and include both release and DUST evidence")
    args = parser.parse_args()
    try:
        public, dust, release = run_replay(include_release=args.include_release)
    except (OSError, KeyError, TypeError, ValueError, ReplayError,
            subprocess.CalledProcessError) as error:
        notes = getattr(error, "__notes__", [])
        suffix = " (" + "; ".join(notes) + ")" if notes else ""
        print(f"funded mint public replay failed: {error}{suffix}", file=sys.stderr)
        return 1
    if release is not None:
        bound = dict(release, reportSha256=public["canonicalReportSha256"])
        print("NOCTIUM_MINT_SETTLED_RELEASE_PUBLIC=" + canonical_bytes(bound).decode("utf-8"))
    if args.include_dust or args.include_release:
        observation = dict(dust, reportSha256=public["canonicalReportSha256"])
        print("NOCTIUM_MINT_DUST_PUBLIC=" + canonical_bytes(observation).decode("utf-8"))
    print("NOCTIUM_MINT_FUNDED_PUBLIC=" + canonical_bytes(public).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
