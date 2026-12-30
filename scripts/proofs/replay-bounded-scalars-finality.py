#!/usr/bin/env python3
"""Replay one BoundedScalars.apply call with a separate public auditor."""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import secrets
import shutil
import subprocess
import sys
import time
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT.parents[2] if ROOT.parent.name == "worktrees" else ROOT
USE_CHECKOUT_TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"]
OUT = CACHE / "build/experiments/bounded-finality"
SOURCE = ROOT / "examples/BoundedScalars.lean"
PROFILE = ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
CHAIN = runpy.run_path(str(ROOT / "scripts/development_chain.py"))
GENESIS = CHAIN["GENESIS"]
NODE_IMAGE = CHAIN["NODE_IMAGE"]
RELAY_IMAGE = CHAIN["RELAY_IMAGE"]
URL = "http://127.0.0.1:39944"
PINS = {
    "sourceSha256":"5777e0bfef7818517c9f83e1c65212460066b05a9adac49335118026645d6e27",
    "profileSha256":"3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871",
    "compilerManifestSha256":"5a392ff56b83ecb396d2294d1b8f59d8bd734cb9c1819c2269524412c53d4e5a",
    "zkirSha256":"8aeb08d81940acc480c24f1fc0bb7a091217b4f4c93fdcf15852016a8005093f",
    "impactSha256":"cb80e401350591ef169db405d57ddd848485d226bb59b2d98d2066132638f53f",
    "srsSha256":"b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    "verifierKeySha256":"d7fb711d2985bbdcffd7159e8a73c185c81a6bccba7520f72018e67782834978",
}
committed_compiler = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["committed_compiler"]
PARAMETERS = runpy.run_path(str(ROOT / "scripts/proving_parameters.py"))
FUNDING_SRS = {k: PARAMETERS["SRS"][k] for k in (9, 10, 12, 15)}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(*args, env=None, capture=False):
    result = subprocess.run(args, cwd=ROOT, env=env, text=True,
                            capture_output=capture, timeout=1200)
    if result.returncode:
        raise RuntimeError(f"command failed: {args}\n{result.stdout}\n{result.stderr}")
    return result

def docker(*args):
    return subprocess.check_output(["docker", *args], text=True, timeout=40).strip()

def rpc(method, params=None, *, endpoint=URL):
    request = urllib.request.Request(endpoint, json.dumps({"jsonrpc":"2.0","id":1,
        "method":method,"params":params or []}).encode(), {"Content-Type":"application/json"})
    with urllib.request.urlopen(request, timeout=3) as response:
        return json.load(response)["result"]

def cleanup(relay, node, network, stopped, relay_network=None):
    first = None
    relay_cleanup = ("rm", "-f", "-v", relay) if relay_network else ("stop", "--time", "2", relay)
    for args in (relay_cleanup, ("stop","--time","10",None if stopped else node),
                 ("rm", "-v", node),
                 ("network","rm",network), ("network","rm",relay_network)):
        if args[-1] is None:
            continue
        try:
            docker(*args)
        except Exception as error:
            first = first or error
    if first:
        raise RuntimeError("owned Docker cleanup failed") from first

def publish(work):
    files = ("public-bundle.json","receipt.json","funded.log","audit.log")
    old = work/"previous-evidence"
    old.mkdir()
    for file in files:
        if (OUT/file).exists():
            shutil.copy2(OUT/file,old/file)
    try:
        for file in files:
            (work/file).replace(OUT/file)
    except BaseException as original:
        failures = []
        for file in files:
            try:
                if (old/file).exists():
                    os.replace(old/file,OUT/file)
                else:
                    (OUT/file).unlink(missing_ok=True)
            except OSError as error:
                failures.append(error)
        if failures:
            raise RuntimeError("public evidence rollback failed") from original
        raise

def prepare(env, work):
    work.mkdir()
    artifacts = work / "artifacts"
    artifacts.mkdir()
    run("lake","build","Noctium.Cli","Noctium.Compiler","Noctium.Frontend",
        "Noctium.Semantics","noctium",env=env)
    run("lake","env","lean","--run","NoctiumMain.lean","compile",str(SOURCE.relative_to(ROOT)),
        "--target",str(PROFILE),"--emit","ledger",
        "--output",str(artifacts),env=env)
    paths = {"sourceSha256":SOURCE,"profileSha256":PROFILE,
        "compilerManifestSha256":artifacts/"noctium.json",
        "zkirSha256":artifacts/"BoundedScalars.apply.zkir",
        "impactSha256":artifacts/"BoundedScalars.apply.impact.json"}
    for name,path in paths.items():
        if sha(path) != PINS[name]:
            runpy.run_path(str(Path(__file__).with_name("pin_review.py")))["review"](name, PINS[name], sha(path), after=path.read_bytes(), sources=(str(SOURCE), "Noctium"))
        assert sha(path) == PINS[name], (name,path,sha(path))
    params = work / "params"
    params.mkdir()
    env["MIDNIGHT_PP"] = str(params)
    for k,pin in FUNDING_SRS.items():
        source=CACHE/"build/verified-params"/f"bls_midnight_2p{k}"
        assert sha(source)==pin, (k,source)
        shutil.copyfile(source,params/source.name)
    shutil.copytree(CACHE/"build/verified-params/dust",params/"dust")
    tool = CACHE/"build/zkir/bin/zkir"
    prover, verifier = work/"entrypoint.prover", work/"entrypoint.verifier"
    run(str(tool),"compile",str(paths["zkirSha256"]),str(prover),str(verifier),env=env)
    assert sha(verifier) == PINS["verifierKeySha256"]
    compiler = committed_compiler(ROOT, SOURCE.relative_to(ROOT), PROFILE.relative_to(ROOT))
    def part(role,name,path):
        return {"role":role,"name":name,"input":str(path)}
    parts = [part("source","examples/BoundedScalars.lean",SOURCE),
        part("circuit","BoundedScalars.apply.zkir",paths["zkirSha256"]),
        part("plan","BoundedScalars.apply.impact.json",paths["impactSha256"]),
        part("metadata","noctium.json",paths["compilerManifestSha256"]),
        part("abi","noctium_native.h",compiler.header),
        part("profile","target.json",PROFILE),
        part("toolchain","native-zkir.json",CACHE/"build/zkir/build-manifest.json")]
    recipe = work/"recipe.json"
    recipe.write_text(json.dumps({"schemaVersion":2,"compilerDigest":compiler.digest,"files":parts}))
    bundle = work/"bundle"
    run("cargo","+1.100.0","build","--offline","--locked","--manifest-path","runtime/Cargo.toml",
        "--features","localnet","--bin","noctium-bundle",env=env)
    bundle_tool = Path(env["CARGO_TARGET_DIR"])/"debug/noctium-bundle"
    result = json.loads(run(str(bundle_tool),
        "assemble",str(recipe),str(bundle),env=env,capture=True).stdout)
    pin = result["manifestSha256"]
    run(str(bundle_tool),"verify",str(bundle),pin,
        env=env,capture=True)
    env.update(NOCTIUM_BOUNDED_BUNDLE_SHA=pin,NOCTIUM_BOUNDED_COMPILER_REVISION=compiler.commit,NOCTIUM_BOUNDED_ROOT=str(work),
        NOCTIUM_BOUNDED_NODE=URL,NOCTIUM_BOUNDED_PUBLIC=str(work/"public.json"),
        NOCTIUM_BOUNDED_EXPECTED=str(work/"expected.json"))
    return env

def test(env,name):
    args = ["cargo","+1.100.0","test","--offline","--locked","--manifest-path",
        "runtime/Cargo.toml","--features","localnet",
        "--test","bounded_scalars_finality",name,"--","--ignored","--exact","--nocapture"]
    result = subprocess.run(args,cwd=ROOT,env=env,text=True,capture_output=True,timeout=1200)
    if not result.returncode and result.stdout.splitlines().count(f"test {name} ... ok") != 1:
        raise RuntimeError(f"{name} did not pass")
    return result

def wait_for_genesis(endpoint=URL):
    for attempt in range(60):
        try:
            block = rpc("chain_getBlockHash", [0], endpoint=endpoint)
        except (OSError, KeyError, ValueError):
            block = None
        if block == "0x" + GENESIS:
            return
        if block is not None:
            found = block if re.fullmatch("0x[0-9a-f]{64}", str(block)) else "no block hash"
            raise RuntimeError("disposable node returned an unexpected genesis: "
                               f"received {found}, expected 0x{GENESIS}")
        # Substrate also returns JSON null before block zero becomes available.
        if attempt < 59:
            time.sleep(1)
    raise RuntimeError("disposable node unavailable: no genesis after 60 attempts")


@contextmanager
def disposable_node(prefix="noctium-bounded-", *, before_start=None, after_stop=None,
                    on_failure=None, separate_relay_bridge=False, port=39944):
    if type(port) is not int or not 1024 <= port <= 65535:
        raise ValueError("invalid local port")
    endpoint = f"http://127.0.0.1:{port}"
    docker("image","inspect",NODE_IMAGE,"--format","{{.Id}}")
    name = prefix + secrets.token_hex(5)
    network = docker("network","create","--internal",name)
    node = relay = relay_network = None
    stopped = False
    try:
        if separate_relay_bridge:
            relay_network_name = name + "-relay-bridge"
            relay_network = docker("network", "create", "--driver", "bridge", relay_network_name)
        node = docker("create","--pull","never","--network",name,
            "--name",name,"--cap-drop","ALL","--security-opt","no-new-privileges",
            "--cpus=2","--memory=3g","--pids-limit=512","--env","CFG_PRESET=dev",
            NODE_IMAGE,"--dev","--force-authoring","--base-path","/tmp/noctium-dev",
            "--no-telemetry","--reserved-only","--state-pruning","archive",
            "--blocks-pruning","archive","--rpc-external","--rpc-cors","all")
        if before_start:
            before_start(node)
        docker("start", node)
        forward = ("const net=require('net');net.createServer(s=>{const t=net.connect(9944,'"
                   +name+"');s.pipe(t);t.pipe(s);s.on('error',()=>t.destroy());"
                   "t.on('error',()=>s.destroy());}).listen(9944,'0.0.0.0');")
        relay_args = ("--read-only", "--name",name+"-relay","--cap-drop","ALL","--security-opt",
            "no-new-privileges","-p",f"127.0.0.1:{port}:9944","--entrypoint","node",
            RELAY_IMAGE,"-e",forward)
        if separate_relay_bridge:
            # Keep the created container ID so cleanup also covers a failed start.
            relay = docker("create", "--pull", "never", "--network", relay_network_name, *relay_args)
            docker("start", relay)
        else:
            relay = docker("run", "--pull", "never", "--rm", "-d", *relay_args)
        docker("network","connect",name,relay)
        wait_for_genesis(endpoint)
        time.sleep(20)
        yield endpoint
        if after_stop:
            docker("stop", "--time", "25", node)
            stopped = True
            after_stop(node)
    finally:
        active=sys.exc_info()[1]
        try:
            try:
                if active is not None and on_failure and node:
                    on_failure(node)
            finally:
                cleanup(relay, node, network, stopped, relay_network)
        except Exception as error:
            if active is None:
                raise
            active.add_note(str(error))

def funded(env):
    work = Path(env["NOCTIUM_BOUNDED_ROOT"])
    with disposable_node():
        result = test(env,"bounded_scalars_funded_finality")
        (work/"funded.log").write_text(result.stdout+result.stderr)
        if result.returncode:
            raise RuntimeError("funded test failed: "+(result.stdout+result.stderr)[-3000:])
        rows = [line.split("NOCTIUM_BOUNDED_FINALITY=",1)[1]
                for line in result.stdout.splitlines() if "NOCTIUM_BOUNDED_FINALITY=" in line]
        assert len(rows)==1, "missing public report"
        report=json.loads(rows[0])
        assert report["manifestSha256"]==env["NOCTIUM_BOUNDED_BUNDLE_SHA"]
        assert rpc("chain_getBlockHash",[report["inclusionHeight"]]) == "0x"+report["inclusionHash"]
        expected={key:report[key] for key in ("genesis","profile","manifestSha256","compilerDigest",
            "sourceSha256","compilerManifestSha256","zkirSha256","impactSha256",
            "srsSha256","verifierKeySha256","address","inclusionHash","inclusionHeight",
            "transactionId","intentId","stateSha256")}
        Path(env["NOCTIUM_BOUNDED_EXPECTED"]).write_text(json.dumps(expected,sort_keys=True))
        audit=test(env,"independently_audit_bounded_scalars_finality")
        (work/"audit.log").write_text(audit.stdout+audit.stderr)
        if audit.returncode or "NOCTIUM_BOUNDED_AUDIT=passed" not in audit.stdout:
            raise RuntimeError("public audit failed: "+(audit.stdout+audit.stderr)[-3000:])
        (work/"public-bundle.json").write_text(Path(env["NOCTIUM_BOUNDED_PUBLIC"]).read_text())
        report["compilerRevision"]=env["NOCTIUM_BOUNDED_COMPILER_REVISION"]
        (work/"receipt.json").write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
    publish(work)
    print("bounded apply public audit passed",report["inclusionHash"])

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    env=os.environ.copy()
    env.setdefault("CARGO_HOME",str(CACHE/"build/toolchains/cargo"))
    env.setdefault("RUSTUP_HOME",str(CACHE/"build/toolchains/rustup"))
    env.update(CARGO_NET_OFFLINE="true",
        CARGO_PROFILE_TEST_DEBUG="0",CARGO_INCREMENTAL="0",
        PATH=str(Path(env["CARGO_HOME"])/"bin")+os.pathsep+env.get("PATH",""))
    USE_CHECKOUT_TARGET(ROOT, env)
    OUT.mkdir(parents=True,exist_ok=True)
    work=OUT/("run-"+secrets.token_hex(5))
    try:
        funded(prepare(env,work))
    finally:
        if work.exists():
            shutil.rmtree(work)
