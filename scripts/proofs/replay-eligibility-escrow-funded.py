#!/usr/bin/env python3
"""Build a checked registry/vault pair and settle it on disposable development localnet."""
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import subprocess
import sys
import time
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT.parents[2] if ROOT.parent.name == "worktrees" else ROOT
OUT = CACHE / "build/experiments/eligibility-funded"
SOURCE = ROOT / "examples/EligibilityEscrowComposition.lean"
GENESIS = "823383ec0302be8417cfcbcc62f21df08f4047bca37aaea89e3f54b550ebae1d"
NODE_IMAGE = "midnightntwrk/midnight-node@sha256:0c1ad548d523c1109aa1f16daab1bf72dcb78c7e17b8a8c6d97424ad0eba7b8a"
RELAY_IMAGE = "node@sha256:e67514e5d0f6c46656005e1b693b2ec9d52e80b641307de684d4a015ba7a4eaf"
URL = "http://127.0.0.1:29944"
SRS = {8: "909b707551eaaea79828e883cde6fc46ab15986c3b1d791bed462c9e2805c933",
       9: "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
       10: "46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42",
       13: "d3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803",
       15: "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de"}
RELATIONS = {
    "registry": ("EligibilityRegistry.authorize", 8,
                 "ff0d31391cd834d439147235444ebaa6a84cb5511b2af87528c04eaf03ce0c0a",
                 "963d5b97685e56b046fad1a0dfe2b68d802f0e9637a931da15e63998041b9b78"),
    "vault": ("EscrowVault.release", 9,
              "d087876748058e6882cf76cc22e790bfc15fbd93db4bb20f195d78cfcbd12b6a",
              "776c5a1ebe4d256024b17ef4cdd58bffd1b6ffda638d4b86c4708270830c5b76"),
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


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
    work.mkdir()
    artifacts = work / "artifacts"
    artifacts.mkdir(exist_ok=True)
    run("lake", "build", "Noctium.Cli", "Noctium.Compiler", "Noctium.Frontend",
        "Noctium.Semantics", env=env)
    run("lake", "env", "lean", "--run", "NoctiumMain.lean", "compile", str(SOURCE),
        "--target", "profiles/midnight-ledger-9-zkir-3.2.1-target.json", "--emit", "ledger",
        "--emit", "witness", "--output", str(artifacts), env=env)
    tool = CACHE / "build/experiments/1608-zkir/bin/zkir"
    bundle_tool = CACHE / "runtime/target/debug/noctium-bundle"
    params = work / "params"
    params.mkdir(exist_ok=True)
    for k, pin in SRS.items():
        source = CACHE / "build/verified-params/ledger-9-zkir-321" / f"bls_midnight_2p{k}"
        if not source.is_file():
            source = CACHE / "build/experiments/mint-whole/funded/params" / f"bls_midnight_2p{k}"
        assert digest(source) == pin, (k, source)
        shutil.copyfile(source, params / source.name)
    dust = CACHE / "build/verified-params/ledger-9-zkir-321/dust"
    shutil.copytree(dust, params / "dust", dirs_exist_ok=True)
    revision = run("git", "rev-parse", "HEAD", capture=True).stdout.strip()
    for role, (entry, k, circuit_pin, plan_pin) in RELATIONS.items():
        circuit = artifacts / (entry + ".zkir")
        plan = artifacts / (entry + ".impact.json")
        assert digest(circuit) == circuit_pin and digest(plan) == plan_pin, role
        prover = work / (role + ".prover")
        verifier = work / (role + ".verifier")
        run(str(tool), "compile", str(circuit), str(prover), str(verifier), env=env)
        def part(kind, name, source):
            assert source.is_file(), source
            return {"role":kind,"name":name,"input":str(source)}
        files = [part("source", "examples/EligibilityEscrowComposition.lean", SOURCE),
                 part("circuit", entry + ".zkir", circuit),
                 part("plan", entry + ".impact.json", plan),
                 part("metadata", "noctium.json", artifacts / "noctium.json"),
                 part("abi", "noctium_runtime.h", ROOT / "runtime/include/noctium_runtime.h"),
                 part("profile", "target.json", ROOT / "profiles/midnight-ledger-9-zkir-3.2.1-target.json"),
                 part("ledgerParameters", "ledger.params", ROOT / "tests/deployment57-public/ledger.params"),
                 part("proverKey", "entrypoint.prover", prover),
                 part("verifierKey", "entrypoint.verifier", verifier),
                 part("toolchain", "native-zkir.json",
                      CACHE / "build/experiments/1608-zkir/build-manifest.json")]
        recipe = work / (role + ".json")
        recipe.write_text(json.dumps({"schemaVersion":1,"compilerRevision":revision,"files":files}))
        bundle = work / (role + "-bundle")
        assert not bundle.exists(), "use a fresh output directory"
        result = json.loads(run(str(bundle_tool), "assemble", str(recipe), str(bundle),
                                env=env, capture=True).stdout)
        pin = result["manifestSha256"]
        run(str(bundle_tool), "verify", str(bundle), pin, env=env, capture=True)
        env[f"NOCTIUM_ELIGIBILITY_{role.upper()}_SHA256"] = pin
        env[f"NOCTIUM_ELIGIBILITY_{role.upper()}_SRS_SHA256"] = SRS[k]
        env[f"NOCTIUM_ELIGIBILITY_{role.upper()}_VERIFIER_SHA256"] = digest(verifier)
    env["NOCTIUM_ELIGIBILITY_COMPILER_REVISION"] = revision
    env["NOCTIUM_ELIGIBILITY_BUNDLES"] = str(work)
    env["NOCTIUM_ELIGIBILITY_NODE"] = URL
    return env


def funded(env):
    docker("image", "inspect", NODE_IMAGE, "--format", "{{.Id}}")
    name = "noctium-escrow-" + secrets.token_hex(5)
    network = docker("network", "create", "--internal", name)
    node = relay = None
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
            "no-new-privileges", "-p", "127.0.0.1:29944:9944", "--entrypoint", "node",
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
        assert 0 < height < 100, height
        args = ["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                "runtime/Cargo.toml", "--no-default-features", "--features", "localnet,zkir-321",
                "--test", "eligibility_escrow_funded", "eligibility_registry_and_vault_fund_one_intent",
                "--", "--ignored", "--exact", "--nocapture"]
        public_path = Path(env["NOCTIUM_ELIGIBILITY_BUNDLES"]) / "public.json"
        expected_path = Path(env["NOCTIUM_ELIGIBILITY_BUNDLES"]) / "expected.json"
        env["NOCTIUM_ELIGIBILITY_PUBLIC_PATH"] = str(public_path)
        env["NOCTIUM_ELIGIBILITY_EXPECTED_PATH"] = str(expected_path)
        result = subprocess.run(args, cwd=ROOT, env=env, text=True,
                                capture_output=True, timeout=1200)
        (OUT / "funded.log").write_text(result.stdout + result.stderr)
        if result.returncode:
            raise RuntimeError("funded Rust test failed, see " + str(OUT / "funded.log")
                               + "\n" + (result.stdout + result.stderr)[-3000:])
        rows = [line.split("NOCTIUM_ESCROW_FUNDED=",1)[1] for line in result.stdout.splitlines()
                if "NOCTIUM_ESCROW_FUNDED=" in line]
        assert len(rows) == 1, "missing public receipt report"
        report = json.loads(rows[0])
        report["bundles"] = {
            role: {
                "manifestSha256": env[f"NOCTIUM_ELIGIBILITY_{role.upper()}_SHA256"],
                "verifierKeySha256": env[f"NOCTIUM_ELIGIBILITY_{role.upper()}_VERIFIER_SHA256"],
                "circuitSha256": relation[2],
                "impactSha256": relation[3],
                "srsSha256": SRS[relation[1]],
                "compilerRevision": env["NOCTIUM_ELIGIBILITY_COMPILER_REVISION"],
            }
            for role, relation in RELATIONS.items()
        }
        assert rpc("chain_getBlockHash", [report["inclusionHeight"]]) == "0x" + report["inclusionHash"]
        expected = {
            "chain": {"networkId":"undeployed", "genesis":GENESIS,
                      "profile":"midnight-ledger-9-zkir-3.2.1",
                      "specVersion":2001100, "transactionVersion":4},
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
        assert report["chain"] == expected["chain"]
        expected_path.write_text(json.dumps(expected, sort_keys=True, indent=2) + "\n")
        audit = subprocess.run(args[:args.index("eligibility_registry_and_vault_fund_one_intent")]
            + ["independently_audit_funded_public_run", "--", "--ignored", "--exact", "--nocapture"],
            cwd=ROOT, env=env, text=True, capture_output=True, timeout=1200)
        (OUT / "audit.log").write_text(audit.stdout + audit.stderr)
        if audit.returncode or "NOCTIUM_ESCROW_PUBLIC_AUDIT=passed" not in audit.stdout:
            raise RuntimeError("independent public audit failed, see " + str(OUT / "audit.log")
                               + "\n" + (audit.stdout + audit.stderr)[-3000:])
        (OUT / "public-bundle.json").write_text(public_path.read_text())
        (OUT / "receipt.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
        print("funded registry and vault independently audited", report["inclusionHash"])
    finally:
        active_error = sys.exc_info()[1]
        try:
            cleanup(relay, node, network)
        except Exception as error:
            if active_error is None:
                raise
            active_error.add_note(str(error))


if __name__ == "__main__":
    env = os.environ.copy()
    cargo = CACHE / "build/toolchains/cargo"
    env.update(CARGO_HOME=str(cargo), RUSTUP_HOME=str(CACHE / "build/toolchains/rustup"),
        CARGO_TARGET_DIR=str(CACHE / "runtime/target"), CARGO_NET_OFFLINE="true",
        CARGO_PROFILE_TEST_DEBUG="0", CARGO_INCREMENTAL="0",
        PATH=str(cargo / "bin") + os.pathsep + env.get("PATH", ""))
    OUT.mkdir(parents=True, exist_ok=True)
    for name in ("public-bundle.json", "receipt.json", "funded.log", "audit.log"):
        (OUT / name).unlink(missing_ok=True)
    work = OUT / ("run-" + secrets.token_hex(5))
    try:
        env = prepare(env, work)
        funded(env)
    finally:
        if work.exists():
            shutil.rmtree(work)
