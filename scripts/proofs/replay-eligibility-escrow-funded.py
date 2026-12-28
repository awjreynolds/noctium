#!/usr/bin/env python3
"""Build a checked registry/vault pair and settle it on disposable development localnet."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import secrets
import subprocess
import signal
import tempfile
import time
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT.parents[2] if ROOT.parent.name == "worktrees" else ROOT
USE_CHECKOUT_TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"]
OUT = CACHE / "build/experiments/eligibility-funded"
SOURCE = ROOT / "examples/EligibilityEscrowComposition.lean"
CHAIN = runpy.run_path(str(ROOT / "scripts/development_chain.py"))
GENESIS = CHAIN["GENESIS"]
NODE_IMAGE = CHAIN["NODE_IMAGE"]
RELAY_IMAGE = CHAIN["RELAY_IMAGE"]
URL = "http://127.0.0.1:27944"
committed_compiler = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["committed_compiler"]
PARAMETERS = runpy.run_path(str(ROOT / "scripts/proving_parameters.py"))
SRS = {k: PARAMETERS["SRS"][k] for k in (9, 10, 12, 15)}
DUST = PARAMETERS["DUST"]
RELATIONS = {
    "registry": ("EligibilityRegistry.authorize", 9,
                 "4dcb39dd3d15a4fe95a4a0911b1c931f909dd6bf32d18f87e38a921b5a9254d5",
                 "29166ffcbd19ee24561d7366f30aeaf86a243df375bbc4a5f1e617ffbfa68fc9"),
    "vault": ("EscrowVault.release", 9,
              "aa2bbc8e8f7099e6f576b1fa38b2ae046257212fec542103fd663632a97c97b9",
              "daabe77389e8c7dd176623d5ed89623ac39d07d6614375b45cf14a44ba84e62b"),
}


def digest(path):
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(chunk)
    return value.hexdigest()


def prepare_parameters(work, *, cache=CACHE):
    """Expose only checked inputs to the read-only Rust ProofCache."""
    verified = cache / "build/verified-params"
    pins = {f"bls_midnight_2p{k}": pin for k, pin in SRS.items()}
    pins.update(DUST)
    for name, pin in pins.items():
        source = verified / name
        if not source.is_file() or digest(source) != pin:
            raise RuntimeError(f"missing or mismatched pinned parameter: {name}")
        link = work / "params" / name
        link.parent.mkdir(parents=True, exist_ok=True)
        link.symlink_to(source.resolve(strict=True))


def run(*args, env=None, capture=False):
    return subprocess.run(args, cwd=ROOT, env=env, text=True, check=True,
                          capture_output=capture, timeout=1200)


def docker(*args):
    return subprocess.check_output(["docker", *args], text=True, timeout=40).strip()


def rpc(method, params=None):
    req = urllib.request.Request(URL, json.dumps({"jsonrpc":"2.0","id":1,
        "method":method,"params":params or []}).encode(), {"Content-Type":"application/json"})
    with urllib.request.urlopen(req, timeout=3) as response:
        return json.load(response)["result"]


def cleanup(relay, node, network):
    first_error = None
    for args in (("stop", "--time", "2", relay),
                 ("stop", "--time", "10", node),
                 ("network", "rm", network)):
        if args[-1] is None:
            continue
        try:
            docker(*args)
        except Exception as error:
            if first_error is None:
                first_error = error
    if first_error is not None:
        raise RuntimeError("owned Docker cleanup failed") from first_error


def prepare(env, work):
    prepare_parameters(work)
    env["MIDNIGHT_PP"] = str(work / "params")
    tool = CACHE / "build/zkir/bin/zkir"
    if not tool.is_file() or not os.access(tool, os.X_OK):
        raise RuntimeError(f"missing local build tool: {tool}")
    run("cargo", "+1.100.0", "build", "--offline", "--locked", "--manifest-path",
        "runtime/Cargo.toml", "--features", "localnet",
        "--bin", "noctium-bundle", env=env)
    bundle_tool = Path(env["CARGO_TARGET_DIR"]) / "debug/noctium-bundle"
    artifacts = work / "artifacts"
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    run("bash", "scripts/proofs/build-eligibility-escrow.sh", str(work), env=env)
    base = run("lake", "env", "printenv", "LEAN_PATH", env=env, capture=True).stdout.strip()
    env["LEAN_PATH"] = str(work) + os.pathsep + base
    profile = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
    run("lake", "build", "noctium", env=env)
    compiler = committed_compiler(ROOT, SOURCE.relative_to(ROOT), profile, proof=True)
    for role, (entry, k, circuit_pin, plan_pin) in RELATIONS.items():
        circuit = artifacts / (entry + ".zkir")
        plan = artifacts / (entry + ".impact.json")
        for path, expected in ((circuit, circuit_pin), (plan, plan_pin)):
            if digest(path) != expected:
                runpy.run_path(str(Path(__file__).with_name("pin_review.py")))["review"](path.name, expected, digest(path), after=path.read_bytes(),
                    sources=("examples/EligibilityEscrowComposition.lean", "Noctium"))
        if digest(circuit) != circuit_pin or digest(plan) != plan_pin:
            raise RuntimeError(f"{role} circuit or Impact digest changed")
        prover = work / (role + ".prover")
        verifier = work / (role + ".verifier")
        run(str(tool), "compile", str(circuit), str(prover), str(verifier), env=env)
        def part(kind, name, source):
            if not source.is_file():
                raise RuntimeError(f"missing {role} bundle input: {source}")
            return {"role":kind,"name":name,"input":str(source)}
        files = [part("source", "examples/EligibilityEscrowComposition.lean", SOURCE),
                 part("circuit", entry + ".zkir", circuit),
                 part("plan", entry + ".impact.json", plan),
                 part("metadata", "noctium.json", artifacts / "noctium.json"),
                 part("abi", "noctium_native.h", compiler.header),
                 part("profile", "target.json", ROOT / profile),
                 part("toolchain", "native-zkir.json",
                      CACHE / "build/zkir/build-manifest.json")]
        recipe = work / (role + ".json")
        recipe.write_text(json.dumps({"schemaVersion":2,"compilerDigest":compiler.digest,"files":files}))
        bundle = work / (role + "-bundle")
        if bundle.exists():
            raise RuntimeError(f"expected a fresh {role} bundle directory")
        result = json.loads(run(str(bundle_tool), "assemble", str(recipe), str(bundle),
                                env=env, capture=True).stdout)
        pin = result["manifestSha256"]
        run(str(bundle_tool), "verify", str(bundle), pin, env=env, capture=True)
        env[f"NOCTIUM_ELIGIBILITY_{role.upper()}_SHA256"] = pin
        env[f"NOCTIUM_ELIGIBILITY_{role.upper()}_SRS_SHA256"] = SRS[k]
        env[f"NOCTIUM_ELIGIBILITY_{role.upper()}_VERIFIER_SHA256"] = digest(verifier)
    env["NOCTIUM_ELIGIBILITY_COMPILER_DIGEST"] = compiler.digest
    env["NOCTIUM_ELIGIBILITY_COMPILER_REVISION"] = compiler.commit
    env["NOCTIUM_ELIGIBILITY_BUNDLES"] = str(work)
    env["NOCTIUM_ELIGIBILITY_NODE"] = URL
    return env


def funded(env):
    for image in (NODE_IMAGE, RELAY_IMAGE):
        docker("image", "inspect", image, "--format", "{{.Id}}")
    name = "noctium-escrow-" + secrets.token_hex(5)
    network = docker("network", "create", "--internal", name)
    node = relay = None
    active_error = None
    try:
        node = docker("run", "--pull", "never", "--rm", "-d", "--network", name,
            "--name", name, "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
            "--cpus=2", "--memory=3g", "--pids-limit=512", "--env", "CFG_PRESET=dev",
            NODE_IMAGE, "--dev", "--force-authoring", "--base-path", "/tmp/noctium-dev",
            "--no-telemetry", "--reserved-only", "--state-pruning", "archive",
            "--blocks-pruning", "archive", "--rpc-external", "--rpc-cors", "all")
        forward = ("const net=require('net');net.createServer(s=>{const t=net.connect(9944,'"
                   + name + "');s.pipe(t);t.pipe(s);s.on('error',()=>t.destroy());"
                   "t.on('error',()=>s.destroy());}).listen(9944,'0.0.0.0');")
        relay = docker("run", "--pull", "never", "--rm", "-d", "--read-only",
            "--name", name + "-relay", "--cap-drop", "ALL", "--security-opt",
            "no-new-privileges", "-p", URL.removeprefix("http://") + ":9944", "--entrypoint", "node",
            RELAY_IMAGE, "-e", forward)
        docker("network", "connect", name, relay)
        for _ in range(60):
            try:
                if rpc("chain_getBlockHash", [0]) == "0x" + GENESIS:
                    break
            except (OSError, KeyError, ValueError):
                time.sleep(1)
        else:
            raise RuntimeError("isolated development node unavailable")
        time.sleep(20)
        height = int(rpc("chain_getHeader")["number"], 16)
        if not 0 < height < 100:
            raise RuntimeError(f"unexpected development node height: {height}")
        args = ["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                "runtime/Cargo.toml", "--features", "localnet",
                "--test", "eligibility_escrow_funded", "eligibility_registry_and_vault_fund_one_intent",
                "--", "--ignored", "--exact", "--nocapture"]
        public_path = Path(env["NOCTIUM_ELIGIBILITY_BUNDLES"]) / "public.json"
        expected_path = Path(env["NOCTIUM_ELIGIBILITY_BUNDLES"]) / "expected.json"
        env["NOCTIUM_ELIGIBILITY_PUBLIC_PATH"] = str(public_path)
        env["NOCTIUM_ELIGIBILITY_EXPECTED_PATH"] = str(expected_path)
        result = subprocess.run(args, cwd=ROOT, env=env, text=True,
                                capture_output=True, timeout=1200)
        if result.returncode or result.stdout.splitlines().count(
                "test eligibility_registry_and_vault_fund_one_intent ... ok") != 1:
            raise RuntimeError(f"funded Rust test failed (exit {result.returncode})")
        marker = "NOCTIUM_ESCROW_FUNDED="
        rows = [line.removeprefix(marker) for line in result.stdout.splitlines()
                if line.startswith(marker)]
        if len(rows) != 1:
            raise RuntimeError("expected exactly one public receipt report")
        report = json.loads(rows[0])
        report["bundles"] = {
            role: {
                "manifestSha256": env[f"NOCTIUM_ELIGIBILITY_{role.upper()}_SHA256"],
                "verifierKeySha256": env[f"NOCTIUM_ELIGIBILITY_{role.upper()}_VERIFIER_SHA256"],
                "circuitSha256": relation[2],
                "impactSha256": relation[3],
                "srsSha256": SRS[relation[1]],
                "compilerDigest": env["NOCTIUM_ELIGIBILITY_COMPILER_DIGEST"],
                "compilerRevision": env["NOCTIUM_ELIGIBILITY_COMPILER_REVISION"],
            }
            for role, relation in RELATIONS.items()
        }
        if rpc("chain_getBlockHash", [report["inclusionHeight"]]) != "0x" + report["inclusionHash"]:
            raise RuntimeError("receipt inclusion block mismatch")
        expected = {
            "chain": {"networkId":"undeployed", "genesis":GENESIS,
                      "profile":"midnight-ledger-10-zkir-4.0.0-rc.2",
                      "specVersion":CHAIN["SPEC_VERSION"], "transactionVersion":4},
            "bundles": report["bundles"],
            "inclusionHash": report["inclusionHash"],
            "inclusionHeight": report["inclusionHeight"],
            "transactionId": report["transactionId"],
            "intentId": report["intentId"],
            "registryAddress": report["registryAddress"],
            "vaultAddress": report["vaultAddress"],
            "registryStateSha256": report["registryStateSha256"],
            "vaultStateSha256": report["vaultStateSha256"],
        }
        if report["chain"] != expected["chain"]:
            raise RuntimeError("receipt chain mismatch")
        expected_path.write_text(json.dumps(expected, sort_keys=True, indent=2) + "\n")
        env["NOCTIUM_REGISTRY_FIELDS"] = str(public_path.with_name("registry-fields.json"))
        env["NOCTIUM_VAULT_FIELDS"] = str(public_path.with_name("vault-fields.json"))
        audit = subprocess.run(args[:args.index("eligibility_registry_and_vault_fund_one_intent")]
            + ["independently_audit_funded_public_run", "--", "--ignored", "--exact", "--nocapture"],
            cwd=ROOT, env=env, text=True, capture_output=True, timeout=1200)
        if (audit.returncode or audit.stdout.splitlines().count("NOCTIUM_ESCROW_PUBLIC_AUDIT=passed") != 1
                or audit.stdout.splitlines().count("test independently_audit_funded_public_run ... ok") != 1):
            raise RuntimeError(f"independent public audit failed (exit {audit.returncode})")
        return report
    except BaseException as error:
        active_error = error
        raise
    finally:
        try:
            cleanup(relay, node, network)
        except Exception as error:
            if active_error is None:
                raise
            active_error.add_note(str(error))


def check_statements(env, report):
    """Check the sealed statements before retaining only their public digests."""
    paths = [Path(env[key]) for key in ("NOCTIUM_REGISTRY_FIELDS", "NOCTIUM_VAULT_FIELDS")]
    replay = run("lean", "-D", "warningAsError=true", "--run",
                 "scripts/proofs/EligibilityRegistryFields.lean", *map(str, paths),
                 env["NOCTIUM_ELIGIBILITY_EXPECTED_PATH"], env=env, capture=True)
    marker = "Verified both escrow statements against Lean (40 registry fields, 87 vault fields)"
    if replay.stdout.splitlines().count(marker) != 1:
        raise RuntimeError("missing funded Lean statement comparison")
    print(marker)
    results = {}
    for role, path, width in zip(("registry", "vault"), paths, (40, 87), strict=True):
        fields = json.loads(path.read_text())["statement"]
        if len(fields) != width:
            raise RuntimeError(f"unexpected {role} statement length")
        encoded = b"".join(int(field).to_bytes(32, "little") for field in fields)
        results[role] = {"fields": width, "sha256": hashlib.sha256(encoded).hexdigest()}
    report["leanVerifiedStatements"] = results


def publish_receipt(report):
    # Stage beside the destination so replacement is atomic on this filesystem.
    staged = tempfile.NamedTemporaryFile(dir=OUT, prefix=".receipt-", mode="w",
                                         encoding="utf-8", delete=False)
    try:
        with staged:
            json.dump(report, staged, sort_keys=True, indent=2)
            staged.write("\n")
        os.replace(staged.name, OUT / "receipt.json")
    except BaseException:
        Path(staged.name).unlink(missing_ok=True)
        raise


def main():
    env = os.environ.copy()
    env.setdefault("CARGO_HOME", str(CACHE / "build/toolchains/cargo"))
    env.setdefault("RUSTUP_HOME", str(CACHE / "build/toolchains/rustup"))
    env.update(CARGO_NET_OFFLINE="true",
        CARGO_PROFILE_TEST_DEBUG="0", CARGO_INCREMENTAL="0",
        PATH=str(Path(env["CARGO_HOME"]) / "bin") + os.pathsep + env.get("PATH", ""))
    USE_CHECKOUT_TARGET(ROOT, env)
    OUT.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=OUT, prefix="run-") as directory:
        prepare(env, Path(directory))
        report = funded(env)
        check_statements(env, report)
    publish_receipt(report)
    print("funded registry and vault independently audited", report["inclusionHash"])


def terminate(signum, _frame):
    # Unwind the same cleanup paths as a keyboard interrupt.
    raise SystemExit(128 + signum)


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, terminate)
    main()
