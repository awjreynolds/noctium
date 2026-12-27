#!/usr/bin/env python3
"""Rerun the active local SDK hosts, replace the retained reports and compare them.

Set NOCTIUM_REPLAY_PARAMETERS and NOCTIUM_TYPED_WITNESS_BUNDLE as absolute paths. Hosts run
one at a time because they share ledger port 39944. They also share one Cargo target that
this command creates and removes, so no other worktree can replace a library in it. The browser needs the Linux workflow and
stays pending. The iOS simulator uses a temporary copy of the Rust toolchain, so
the shared one is unchanged.
"""

import argparse
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REPLAY = runpy.run_path(str(HERE / "replay-sdk-host-conformance.py"))
FORMAT = REPLAY["FORMAT"]
REPORTS = ROOT / "docs/development/host-conformance"
LOCAL = [host for host in FORMAT["HOSTS"] if host != "browser" and host not in FORMAT["PAUSED"]]
LLVM = Path("/opt/homebrew/opt/llvm/bin")
TARGET = "aarch64-apple-ios-sim"


def run(*command, **env):
    subprocess.run([str(part) for part in command], cwd=ROOT, env={**os.environ, **env}, check=True)


def pack(work):
    tools = Path(os.environ["NOCTIUM_CHECKOUT"]) / "build/toolchains/wasm-bindgen/bin"
    run("lake", "build", "noctium")
    if not (ROOT / "sdk/typescript/node_modules").is_dir():
        run("npm", "ci", "--prefix", "sdk/typescript", "--ignore-scripts", "--no-audit")
    run(
        "node",
        "sdk/typescript/pack.mjs",
        work / "package",
        PATH=f"{LLVM}:{tools}:{os.environ['PATH']}",
        CC_wasm32_unknown_unknown=str(LLVM / "clang"),
        AR_wasm32_unknown_unknown=str(LLVM / "llvm-ar"),
    )
    [archive] = (work / "package").glob("*.tgz")
    return archive


def apple_toolchain(work, target):
    """Clone the pinned toolchain on APFS and add one iOS target to the clone."""
    name = f"1.100.0-{platform.machine().replace('arm64', 'aarch64')}-apple-darwin"
    shared, private = Path(os.environ["RUSTUP_HOME"]), work / "rustup"
    if (shared / "toolchains" / name / "lib/rustlib" / target).is_dir():
        return {}
    (private / "toolchains").mkdir(parents=True)
    shutil.copyfile(shared / "settings.toml", private / "settings.toml")
    run("cp", "-Rc", shared / "toolchains" / name, private / "toolchains")
    run("rustup", "target", "add", target, "--toolchain", name, RUSTUP_HOME=str(private))
    return {"RUSTUP_HOME": str(private)}


def active_reports():
    return sorted(p for p in REPORTS.glob("*.json") if p.stem not in FORMAT["PAUSED"])


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--host", action="append", choices=LOCAL, help="run only this host")
    parser.add_argument("--skip", action="append", default=[], choices=LOCAL)
    parser.add_argument("--archive", type=Path, help="require the fresh Node package to match this archive")
    args = parser.parse_args()
    hosts = [host for host in args.host or LOCAL if host not in args.skip]
    needed = [name for host in hosts for name in REPLAY["PARAMETERS"][host]]
    try:
        REPLAY["AUDIT"]["parameters"](dict.fromkeys(needed))
        REPLAY["AUDIT"]["verified_bundle"]()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
    REPORTS.mkdir(parents=True, exist_ok=True)
    failed = []
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="sdk-hosts.", dir=scratch) as directory:
        work = Path(directory)
        target = REPLAY["private_target"](work)
        extra = []
        if "node" in hosts:
            archive = pack(work)
            if args.archive:
                if REPLAY["DIGEST"](archive) != REPLAY["DIGEST"](args.archive):
                    sys.exit("fresh Node SDK differs from the supplied archive")
                archive = args.archive.resolve(strict=True)
            extra = ["--archive", archive]
        for host in hosts:
            env = apple_toolchain(work, TARGET) if host == "swift-ios-simulator" else {}
            try:
                run(
                    sys.executable,
                    "-B",
                    HERE / "replay-sdk-host-conformance.py",
                    host,
                    work / f"{host}.json",
                    *("--target", target),
                    *(extra if host == "node" else []),
                    **env,
                )
                shutil.copyfile(work / f"{host}.json", REPORTS / f"{host}.json")
            except subprocess.CalledProcessError:
                failed.append(host)
    if failed:
        sys.exit("SDK hosts failed: " + ", ".join(failed))
    reports = active_reports()
    absent = FORMAT["HOSTS"].keys() - FORMAT["PAUSED"] - {path.stem for path in reports}
    pending = [part for host in sorted(absent) for part in ("--pending", host)]
    run(sys.executable, "-B", HERE / "sdk_host_conformance.py", *reports, *pending, "--table")


if __name__ == "__main__":
    main()
