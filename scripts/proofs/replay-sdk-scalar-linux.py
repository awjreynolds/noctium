#!/usr/bin/env python3
"""Regenerate the reviewed scalar K9 verifier and both states on offline Linux ARM64."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
COLD = runpy.run_path(str(HERE / "rebuild-sdk-scalar.py"))
BUILD, VERIFY = COLD["BUILD"], COLD["VERIFY"]
require, digest = COLD["require"], COLD["digest"]
SUMMARY = "b70cb68217052fbd78b46a56b760c30d6299d93f57c2c0b96dce52045417ddc1"
IMAGE = "rust@sha256:75d26c23c24cc6ea1cdabf0714a6bff8fd7bf3248716043fd7ae86dac7f41b94"
INDEX = "index.crates.io-1949cf8c6b5b557f"
DATABASES = {"midnight-ledger": "midnight-ledger-b2f9c59d942dfdca",
             "midnight-zkir": "midnight-zkir-d3b0dbbf065d6ece",
             "midnight-zk": "midnight-zk-b91f4e86e00d7dd0",
             "sha3-circuit": "sha3-circuit-416d69310c68d095",
             "blake2b_halo2": "blake2b_halo2-b32e9f40ced4a324"}
CASE = "emitted_scalar_key_matches_both_retained_states"
RUST = "rustc 1.100.0 (0ef1bc386 2026-11-09)"
HOST = "host: aarch64-unknown-linux-gnu"
CARGO = "cargo 1.100.0 (3acc79c0c 2026-11-05)"
HEADER = [
    RUST, "binary: rustc", "commit-hash: 0ef1bc386059596dada8fb65b50425aab2ea637a",
    "commit-date: 2026-11-09", HOST, "release: 1.100.0", "LLVM version: 23.1.5", CARGO,
]


def sparse_entry(name):
    prefix = str(len(name)) if len(name) <= 2 else (
        f"3/{name[0]}" if len(name) == 3 else f"{name[:2]}/{name[2:4]}")
    return Path("registry/index") / INDEX / ".cache" / prefix / name


def dependencies(work, cache):
    """Stage public crates and Git objects only. Never mount a developer's Cargo home."""
    target = work / "cargo"
    lock = tomllib.loads((work / "source/runtime/Cargo.lock").read_text())
    git = {}
    crates = 0
    for package in lock["package"]:
        source = package.get("source")
        if not source:
            continue
        if source.startswith("git+https://github.com/"):
            url, commit = source.split("#")
            project = url.rsplit("/", 1)[1].split("?")[0]
            require(project in DATABASES and len(commit) == 40,
                    "unexpected Git dependency")
            git.setdefault(DATABASES[project], set()).add(commit)
            continue
        require(source == "registry+https://github.com/rust-lang/crates.io-index", "unexpected registry")
        name, version = package["name"], package["version"]
        crate = Path("registry/cache") / INDEX / f"{name}-{version}.crate"
        raw = (cache / crate).read_bytes()
        require(digest(raw) == package["checksum"], f"changed crate {name}-{version}")
        (target / crate).parent.mkdir(parents=True, exist_ok=True)
        (target / crate).write_bytes(raw)
        index = sparse_entry(name)
        (target / index).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(cache / index, target / index)
        crates += 1
    config = Path("registry/index") / INDEX / "config.json"
    (target / config).write_text('{"dl":"https://static.crates.io/crates","api":"https://crates.io"}')
    # Different repositories and revisions share crate names and versions.
    # Preserve Cargo's source identities with bare, commit-specific object packs.
    for name, commits in git.items():
        src = cache / "git/db" / name
        dst = target / "git/db" / name
        objects = subprocess.check_output(["git", "--git-dir", src, "pack-objects", "--stdout", "--revs"],
                                          input="".join(c + "\n" for c in sorted(commits)).encode())
        subprocess.run(["git", "init", "--bare", "--quiet", "--template=", dst], check=True)
        subprocess.run(["git", "--git-dir", dst, "index-pack", "--stdin"], input=objects,
                       stdout=subprocess.DEVNULL, check=True)
    return {"lockedCrates": crates, "gitCommits": sorted(c for commits in git.values() for c in commits)}


def key_checks(source, key):
    record = (source / COLD["STATE_RECORD"]).read_bytes()
    require(json.loads(record)["verifierKeySha256"] == key["verifierKeySha256"],
            "recorded verifier key differs from the macOS result")
    pins = {"runtime/tests/sdk_scalar_key.rs": key["testSourceSha256"], "runtime/Cargo.lock": key["cargoLockSha256"],
            COLD["STATE_RECORD"]: digest(record)}
    pins.update({COLD["STATE_FILES"][state]: pin for state, pin in key["stateSha256"].items()})
    return {f"source/{name}": pin for name, pin in pins.items()}


def inputs(work, args):
    summary = json.loads(VERIFY["checked"](args.summary, SUMMARY))
    registry = VERIFY["checked"](args.report / "sdk-registry.json", COLD["SDK"]["registry_pin"])
    reports = COLD["reviewed_reports"](args.report)
    require({name: digest(data) for name, data in reports.items()} == summary["reportSha256"],
            "macOS proof report mismatch")
    require(summary["releaseApproved"] is False and summary["registrySha256"] == digest(registry)
            and summary["keyRegeneration"]["test"] == CASE, "unexpected reference")
    source = work / "source"
    identity = BUILD["archive"](COLD["COMMIT"], source)
    require(identity["tree"] == COLD["TREE"] == summary["tree"] and identity["commit"] == summary["commit"]
            and identity["sha256"] == summary["sourceInventorySha256"], "changed source tree")
    roots = {"WitnessSource": args.witness, "ConstructorPreflight": args.constructor}
    checks = {}
    for name, pin in summary["emissionSha256"].items():
        group, path = name.split("/", 1)
        f = work / name
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(VERIFY["checked"](roots[group] / path, pin))
        checks[name] = pin
    require(COLD["verify_inventory"](registry, work / "WitnessSource", work / "ConstructorPreflight")
            == summary["emissionSha256"], "different SDK inventory")
    key = summary["keyRegeneration"]
    checks.update(key_checks(source, key))
    require(key["parametersSha256"] == COLD["SRS"], "changed K9 parameters")
    (work / "srs").write_bytes(VERIFY["checked"](args.srs, COLD["SRS"]))
    checks["srs"] = COLD["SRS"]
    (work / "checks").write_text("".join(f"{pin}  {name}\n" for name, pin in sorted(checks.items())))
    shutil.copytree(work / "WitnessSource", work / "crossed")
    for before, after in ((work / "srs", work / "wrong-srs"),
                          (work / "WitnessSource" / (COLD["OP"] + ".zkir"),
                           work / "crossed" / (COLD["OP"] + ".zkir"))):
        data = bytearray(before.read_bytes())
        data[-1] ^= 1
        after.write_bytes(data)
    return summary


RUN = r"""
set -eu
test "$(cat /sys/fs/cgroup/memory.max)" = 2147483648
test "$(cat /sys/fs/cgroup/memory.swap.max)" = 0
headroom() {
    awk '/^MemAvailable:/ { available=$2 } END { exit (available < 2097152) }' /proc/meminfo
}
if ! headroom; then
    echo "Linux builder needs 2 GiB available memory before starting" >&2
    exit 1
fi
owner=$$
(
    while sleep 2; do
        if ! headroom; then
            echo "Linux builder stopped below 2 GiB available memory" >&2
            kill -KILL "$owner"
            exit 1
        fi
    done
) &
watch=$!
trap 'kill "$watch" 2>/dev/null || true' EXIT
test ! -e "$CARGO_TARGET_DIR"
test ! -e "$CARGO_HOME"
cp -R cargo "$CARGO_HOME"
sha256sum --check --status checks
rustc -vV
cargo -V
run_test() {
    export NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS="/inputs/$1"
    export NOCTIUM_PAIR_WITNESS_PROOF_SRS="/inputs/$2"
    cargo test --locked --offline --jobs 1 --manifest-path source/runtime/Cargo.toml \
        --test sdk_scalar_key \
        -- --ignored --exact "$3" --color never --format pretty
}
echo 'BEGIN positive'
run_test WitnessSource srs "$1"
echo 'BEGIN circuit'
status=0
run_test crossed srs "$1" || status=$?
test "$status" = 101
echo 'BEGIN parameters'
status=0
run_test WitnessSource wrong-srs "$1" || status=$?
test "$status" = 101
sha256sum --check --status checks
echo 'END replay'
"""


def validate(output):
    lines = output.splitlines()
    markers = ["BEGIN positive", "BEGIN circuit", "BEGIN parameters", "END replay"]
    require([line for line in lines if line.startswith(("BEGIN ", "END "))] == markers
            and lines[-1] == markers[-1], "incomplete replay")
    cuts = [lines.index(m) for m in markers]
    require(lines[:cuts[0]] == HEADER, "wrong Linux Rust toolchain or unexpected preamble")
    cases = ("ok", "FAILED", "FAILED")
    reasons = (None, "Error: changed circuit", "Error: noctium_proof_InvalidParameters")
    for i, (status, reason) in enumerate(zip(cases, reasons)):
        part = lines[cuts[i] + 1:cuts[i + 1]]
        records = [s for s in part if s.startswith(("running ", "test ", "Error:"))]
        expected = ["running 1 test", f"test {CASE} ... {status}"]
        if reason:
            expected.append(reason)
        prefix = "ok. 1 passed; 0 failed" if not reason else "FAILED. 0 passed; 1 failed"
        outcome = f"test result: {prefix}; 0 ignored; 0 measured; 0 filtered out;"
        require(records[:-1] == expected and records[-1].startswith(outcome),
                f"unexpected outcome in {markers[i]}")


def replay(work):
    command = ["docker", "run", "--pull=never", "--rm", "--platform=linux/arm64", "--network=none",
               "--read-only", "--cap-drop=ALL", "--security-opt=no-new-privileges=true",
               "--cpus=1", "--memory=2g", "--memory-swap=2g", "--pids-limit=128",
               "--user", f"{os.getuid()}:{os.getgid()}",
               "--volume=/tmp",
               "--mount", f"type=bind,source={work},target=/inputs,readonly", "--workdir=/inputs",
               "-e", "HOME=/tmp", "-e", "CARGO_HOME=/tmp/cargo", "-e", "CARGO_TARGET_DIR=/tmp/target",
               "-e", "CARGO_INCREMENTAL=0", "-e", "CARGO_PROFILE_DEV_DEBUG=0", "-e", "CARGO_NET_OFFLINE=true",
               "-e", "RAYON_NUM_THREADS=1",
               "-e", "RUSTUP_AUTO_INSTALL=0", IMAGE, "timeout", "-k", "10s", "1200s",
               "sh", "-c", RUN, "replay", CASE]
    result = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, text=True)
    try:
        require(result.returncode == 0, "Linux replay failed")
        validate(result.stdout)
    except ValueError as error:
        raise ValueError(f"{error}\n{result.stdout[-3000:]}") from None


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("summary", "report", "witness", "constructor", "srs"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    require(__debug__, "run with Python assertions enabled")
    base = COLD["ROOT"] / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base, prefix="sdk-linux.") as directory:
        work = Path(directory)
        summary = inputs(work, args)
        prepared = dependencies(work, Path(os.environ.get("CARGO_HOME") or Path.home() / ".cargo"))
        with (work / "source/runtime/Cargo.toml").open("rb") as manifest:
            opt_level = tomllib.load(manifest)["profile"]["dev"]["opt-level"]
        replay(work)
    print(json.dumps({"schemaVersion": 1, "scope": "offline-linux-arm64-sdk-key",
                      "releaseApproved": False, "compilerRebuiltInContainer": False,
                      "memoryLimitBytes": 2147483648, "cargoDevOptLevel": opt_level,
                      "macSummarySha256": SUMMARY, "image": IMAGE, "rust": RUST, **prepared,
                      "commit": summary["commit"], "operation": summary["operation"],
                      "emissionFilesChecked": len(summary["emissionSha256"]),
                      "keyRegeneration": summary["keyRegeneration"],
                      "refused": ["changed-circuit", "changed-parameters"]}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
