import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from owned_offline import check_offline
from test_guide_examples import PARAMETER_COMMANDS

root = Path(__file__).resolve().parents[1]
common = Path(subprocess.check_output(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
                                      cwd=root, text=True).strip()).parent
policy = f'(version 1)(allow default)(deny network*)(deny file-read* file-write* (subpath "{root.parent}") (subpath "{common}"))'


def page(name):
    return re.findall(r"^```([^\n]*)\n(.*?)^```$", (root / f"docs/guide/{name}.md").read_text(), re.M | re.S)


def run(stage, cwd, script, *expected, reject=False, network=False, paste=False):
    options = [] if paste else ["-euo", "pipefail"]
    sandbox = policy.replace("(deny network*)", "") if network else policy
    start = time.monotonic()
    result = subprocess.run(["/usr/bin/sandbox-exec", "-p", sandbox, "/bin/bash", *options, "-c", script],
                            env={"HOME": str(home), "TMPDIR": str(tmp) + "/", "PATH": f"{kit}/bin:/usr/bin:/bin"},
                            cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    elapsed = time.monotonic() - start
    size = subprocess.check_output(["du", "-sk", cwd], text=True).split()[0]
    print(f"{stage} {elapsed:.2f}s {size} KiB {cwd.name}", flush=True)
    crashed = not 0 <= result.returncode < 128
    if crashed or (result.returncode != 0) != reject or any(line not in result.stdout for line in expected):
        raise RuntimeError(f"{stage} exit {result.returncode}, expected {expected}\n{result.stdout}")
    print(result.stdout, flush=True)
    return result.stdout


def walk(work, cache):
    faucet = work / "Faucet"
    run("create faucet", work, "noctium new Faucet", "Created Faucet")
    (faucet / "Contract.lean").write_text(page("checks")[0][1])
    run("faucet compile", faucet, page("checks")[2][1])
    (faucet / "Tests.lean").write_text(page("testing")[0][1])
    run("faucet cost", faucet, page("testing")[1][1], "Token.claim rows=", "PASS compiled circuit replay (6 calls)")
    project = work / "Owned"
    review = work / "OwnedReview"
    (_, new), (_, source), (_, suite), (_, check), (_, proof), (_, prove), (_, brief), (_, pack) = page("owner")
    run("new", work, new.removeprefix("cd ..\n"), "Created Owned")
    (project / "Tests.lean").write_text(suite)
    (project / "Contract.lean").write_text(source)
    shutil.copyfile(root / "examples/Owned/Proof.lean", project / "Proof.lean")
    proof = proof.removeprefix("cd ../Owned\n")
    setup = "\n".join(proof.splitlines()[:2]) + "\n"
    check = check.removesuffix("cd ../Faucet\n")
    counts = ("6 passed, 0 failed", "PASS compiled circuit replay (13 calls)",
              "Mine.mint compiled replay: 6 accepted, 2 refused", "Mine.transfer compiled replay: 2 accepted, 3 refused")
    run("test", project, check, *counts)
    run("proof", project, proof)
    (project / "Contract.lean").write_text(re.sub(r'^.*"wrong spender".*\n', '', source, flags=re.M))
    run("broken test", project, "noctium test", "expected refusal: wrong spender, actual: accepted", reject=True)
    run("broken proof", project, proof, "transfer.effectGuards = transferGuards", reject=True)
    (project / "Contract.lean").write_text(source)
    run("restored proof", project, proof)
    run("restored test", project, "noctium test", *counts)

    def check_damage():
        parameter = cache / "bls_midnight_2p13"
        original = parameter.read_bytes()
        parameter.write_bytes(bytes([original[0] ^ 1]) + original[1:])
        run("damaged cache", project, prove.splitlines()[-1], "digest mismatch for bls_midnight_2p13", reject=True)
        parameter.write_bytes(original)
        run("restored cache", project, check_cache, "Verified proving parameters")

    check_offline(run, project, source, setup + prove, check_damage)
    (project / "Brief.json").write_text(brief)
    create, verify = pack.split("cd ../OwnedReview\n")
    run("pack", project, create, *counts[2:], "localnetReceipt: missing")
    subprocess.run(["du", "-sk", review], check=True)
    report = json.loads((review / "report.json").read_text())
    if "Proof.Mine.Accounting.transferAuthorized" not in report["theoremAxioms"] or (review / "return.json").exists():
        raise RuntimeError("missing authorization proof or exposed proof input")
    start = time.monotonic()
    shutil.rmtree(project)
    print(f"removed original {time.monotonic() - start:.3f}s")
    run("check copy", review, verify, "Verification report matches local evidence.", *counts[2:])


with tempfile.TemporaryDirectory(prefix="Owned-TEST-", dir="/private/tmp") as folder:
    work = Path(folder)
    home, tmp, downloads = (work / name for name in ("home", "tmp", "downloads"))
    kit = home / "noctium-macos-arm64"
    for path in (home, tmp, downloads):
        path.mkdir()
    start = time.monotonic()
    archive, = (root / "build/release").glob("*-rehearsal-macos-arm64.tar.xz")
    subprocess.run(["cp", "-c", archive, downloads], check=True)
    key = work / "TEST-key"
    subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-C", "TEST", "-f", key], check=True)
    (work / "signers").write_text('noctium-release namespaces="noctium-release" ' + key.with_suffix(".pub").read_text())
    subprocess.run([root / "scripts/release/sign.sh", "--rehearsal", downloads, key], check=True)
    key.unlink()
    print(f"TEST signing {time.monotonic() - start:.2f}s {archive.stat().st_size} archive bytes", flush=True)
    run("install", home, 'cd ../downloads\nbash install.sh --rehearsal install . ../signers "$HOME/noctium-macos-arm64"', "INSTALLED")
    run("deny checkout", work, f'cat "{root}/lean-toolchain"', "Operation not permitted", reject=True)
    if (kit / "params").exists():
        raise RuntimeError("unexpected parameter directory")
    pins = json.loads((kit / "profiles/pins.json").read_text())["parameters"]
    if len(pins) != 6 or pins != json.loads((kit / "release.json").read_text())["parameters"]:
        raise RuntimeError("expected six matching signed pins")
    fetch, check_cache, offline_import = PARAMETER_COMMANDS
    source = os.environ.get("NOCTIUM_PARAMETER_SOURCE")
    for label in ("first", "offline"):
        trial = work / label
        home = trial / "home"
        home.mkdir(parents=True)
        (home / kit.name).symlink_to(kit)
        cache = home / "Library/Caches/noctium/parameters"
        run("empty cache", trial, "NOCTIUM_OFFLINE=1 " + fetch, "offline, missing dust/11/spend.bzkir", reject=True)
        if label == "first" and source:
            shutil.copytree(source, cache)
            print("Restored first-fetch cache for offline retry", flush=True)
        elif source:
            shutil.copytree(source, trial / "parameters")
            run("offline import", trial, offline_import.replace("/path/to/parameters", "parameters"),
                "Verified proving parameters")
        else:
            run("first fetch", trial, fetch, *(f"{name} ({pin['size']} bytes) from {pin['url']}"
                                             for name, pin in pins.items()), network=True)
        for name, pin in pins.items():
            content = (cache / name).read_bytes()
            if len(content) != pin["size"] or hashlib.sha256(content).hexdigest() != pin["sha256"]:
                raise RuntimeError(f"wrong cache file {name}")
        if label == "first" and (save := os.environ.get("NOCTIUM_SAVE_PARAMETERS")):
            shutil.copytree(cache, save)
        run("verified cache", trial, check_cache, "Verified proving parameters")
        source = cache
        walk(trial, cache)
        print(f"PASS {label} installed walk", flush=True)
