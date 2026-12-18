#!/usr/bin/env python3
"""Replay one BoundedScalars.apply call with a separate public auditor."""
import argparse
from contextlib import contextmanager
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
OUT = CACHE / "build/experiments/bounded-finality"
SOURCE = ROOT / "examples/BoundedScalars.lean"
PROFILE = ROOT / "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
GENESIS = "823383ec0302be8417cfcbcc62f21df08f4047bca37aaea89e3f54b550ebae1d"
NODE_IMAGE = "midnightntwrk/midnight-node@sha256:0c1ad548d523c1109aa1f16daab1bf72dcb78c7e17b8a8c6d97424ad0eba7b8a"
RELAY_IMAGE = "node@sha256:e67514e5d0f6c46656005e1b693b2ec9d52e80b641307de684d4a015ba7a4eaf"
URL = "http://127.0.0.1:39944"
PINS = {
    "sourceSha256":"e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e",
    "profileSha256":"02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093",
    "compilerManifestSha256":"3f33edf973b476d9cca7a8913b9aa41da24e7d9b8a085e501aca426471dde208",
    "zkirSha256":"42295d09dfeaf9420f607ea848875522a867dd6f34ce5e7c97c35b393b3c1364",
    "impactSha256":"e1d29e220ab016de0df7366381ae4c634a4fdad193e34a1387ff8d3d328d1f2c",
    "srsSha256":"e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
    "verifierKeySha256":"d8f9d926a3fd6b9edf6dcf59978727b9ea2b39d494f59e060840ce3fd9af4326",
}
FUNDING_SRS = {8:"909b707551eaaea79828e883cde6fc46ab15986c3b1d791bed462c9e2805c933",
    9:"b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    10:"46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42",
    13:"d3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803",
    15:"724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de"}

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

def rpc(method, params=None):
    request = urllib.request.Request(URL, json.dumps({"jsonrpc":"2.0","id":1,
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
        "Noctium.Semantics",env=env)
    run("lake","env","lean","--run","NoctiumMain.lean","compile",str(SOURCE),
        "--target",str(PROFILE),"--emit","ledger","--emit","witness",
        "--output",str(artifacts),env=env)
    paths = {"sourceSha256":SOURCE,"profileSha256":PROFILE,
        "compilerManifestSha256":artifacts/"noctium.json",
        "zkirSha256":artifacts/"BoundedScalars.apply.zkir",
        "impactSha256":artifacts/"BoundedScalars.apply.impact.json"}
    for name,path in paths.items():
        assert sha(path) == PINS[name], (name,path,sha(path))
    params = work / "params"
    params.mkdir()
    srs = CACHE / "build/verified-params/ledger-9-zkir-321/bls_midnight_2p7"
    assert sha(srs) == PINS["srsSha256"]
    shutil.copyfile(srs,params/srs.name)
    for k,pin in FUNDING_SRS.items():
        source=CACHE/"build/verified-params/ledger-9-zkir-321"/f"bls_midnight_2p{k}"
        if not source.is_file():
            source=CACHE/"build/experiments/mint-whole/funded/params"/f"bls_midnight_2p{k}"
        assert sha(source)==pin, (k,source)
        shutil.copyfile(source,params/source.name)
    shutil.copytree(CACHE/"build/verified-params/ledger-9-zkir-321/dust",params/"dust")
    tool = CACHE/"build/experiments/1608-zkir/bin/zkir"
    prover, verifier = work/"entrypoint.prover", work/"entrypoint.verifier"
    run(str(tool),"compile",str(paths["zkirSha256"]),str(prover),str(verifier),env=env)
    assert sha(verifier) == PINS["verifierKeySha256"]
    def part(role,name,path):
        return {"role":role,"name":name,"input":str(path)}
    parts = [part("source","examples/BoundedScalars.lean",SOURCE),
        part("circuit","BoundedScalars.apply.zkir",paths["zkirSha256"]),
        part("plan","BoundedScalars.apply.impact.json",paths["impactSha256"]),
        part("metadata","noctium.json",paths["compilerManifestSha256"]),
        part("abi","noctium_runtime.h",ROOT/"runtime/include/noctium_runtime.h"),
        part("profile","target.json",PROFILE),
        part("ledgerParameters","ledger.params",ROOT/"tests/deployment57-public/ledger.params"),
        part("proverKey","entrypoint.prover",prover),
        part("verifierKey","entrypoint.verifier",verifier),
        part("toolchain","native-zkir.json",CACHE/"build/experiments/1608-zkir/build-manifest.json")]
    revision = run("git","rev-parse","HEAD",capture=True).stdout.strip()
    recipe = work/"recipe.json"
    recipe.write_text(json.dumps({"schemaVersion":1,"compilerRevision":revision,"files":parts}))
    bundle = work/"bundle"
    result = json.loads(run(str(CACHE/"runtime/target/debug/noctium-bundle"),
        "assemble",str(recipe),str(bundle),env=env,capture=True).stdout)
    pin = result["manifestSha256"]
    run(str(CACHE/"runtime/target/debug/noctium-bundle"),"verify",str(bundle),pin,
        env=env,capture=True)
    env.update(NOCTIUM_BOUNDED_BUNDLE_SHA=pin,NOCTIUM_BOUNDED_ROOT=str(work),
        NOCTIUM_BOUNDED_NODE=URL,NOCTIUM_BOUNDED_PUBLIC=str(work/"public.json"),
        NOCTIUM_BOUNDED_EXPECTED=str(work/"expected.json"))
    return env

def test(env,name):
    args = ["cargo","+1.100.0","test","--offline","--locked","--manifest-path",
        "runtime/Cargo.toml","--no-default-features","--features","localnet,zkir-321",
        "--test","bounded_scalars_finality",name,"--","--ignored","--exact","--nocapture"]
    result = subprocess.run(args,cwd=ROOT,env=env,text=True,capture_output=True,timeout=1200)
    return result

def wait_for_genesis():
    for attempt in range(60):
        try:
            block = rpc("chain_getBlockHash", [0])
        except (OSError, KeyError, ValueError):
            block = None
        if block == "0x" + GENESIS:
            return
        if block is not None:
            raise RuntimeError("disposable node returned an unexpected genesis")
        # Substrate also returns JSON null before block zero becomes available.
        if attempt < 59:
            time.sleep(1)
    raise RuntimeError("disposable node unavailable: no genesis after 60 attempts")


@contextmanager
def disposable_node(prefix="noctium-bounded-", *, before_start=None, after_stop=None, separate_relay_bridge=False):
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
            "no-new-privileges","-p","127.0.0.1:39944:9944","--entrypoint","node",
            RELAY_IMAGE,"-e",forward)
        if separate_relay_bridge:
            # Keep the created container ID so cleanup also covers a failed start.
            relay = docker("create", "--pull", "never", "--network", relay_network_name, *relay_args)
            docker("start", relay)
        else:
            relay = docker("run", "--pull", "never", "--rm", "-d", *relay_args)
        docker("network","connect",name,relay)
        wait_for_genesis()
        time.sleep(20)
        yield URL
        if after_stop:
            docker("stop", "--time", "25", node)
            stopped = True
            after_stop(node)
    finally:
        active=sys.exc_info()[1]
        try:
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
        expected={key:report[key] for key in ("genesis","profile","manifestSha256","compilerRevision",
            "sourceSha256","compilerManifestSha256","zkirSha256","impactSha256",
            "srsSha256","verifierKeySha256","address","inclusionHash","inclusionHeight",
            "transactionId","intentId","stateSha256")}
        Path(env["NOCTIUM_BOUNDED_EXPECTED"]).write_text(json.dumps(expected,sort_keys=True))
        audit=test(env,"independently_audit_bounded_scalars_finality")
        (work/"audit.log").write_text(audit.stdout+audit.stderr)
        if audit.returncode or "NOCTIUM_BOUNDED_AUDIT=passed" not in audit.stdout:
            raise RuntimeError("public audit failed: "+(audit.stdout+audit.stderr)[-3000:])
        (work/"public-bundle.json").write_text(Path(env["NOCTIUM_BOUNDED_PUBLIC"]).read_text())
        (work/"receipt.json").write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
    publish(work)
    print("bounded apply public audit passed",report["inclusionHash"])

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    env=os.environ.copy()
    cargo=CACHE/"build/toolchains/cargo"
    env.update(CARGO_HOME=str(cargo),RUSTUP_HOME=str(CACHE/"build/toolchains/rustup"),
        CARGO_TARGET_DIR=str(CACHE/"runtime/target"),CARGO_NET_OFFLINE="true",
        CARGO_PROFILE_TEST_DEBUG="0",CARGO_INCREMENTAL="0",
        PATH=str(cargo/"bin")+os.pathsep+env.get("PATH",""))
    OUT.mkdir(parents=True,exist_ok=True)
    work=OUT/("run-"+secrets.token_hex(5))
    try:
        funded(prepare(env,work))
    finally:
        if work.exists():
            shutil.rmtree(work)
