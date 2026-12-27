#!/usr/bin/env python3
"""Run local assurance cases in an isolated copy of the pinned test driver."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import sys
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CACHE_ROOT = ROOT.parents[2] if ROOT.parent.name == "worktrees" else ROOT
USE_CHECKOUT_TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"]
local_cargo = CACHE_ROOT / "build/toolchains/cargo"
local_rustup = CACHE_ROOT / "build/toolchains/rustup"
if local_cargo.is_dir() and local_rustup.is_dir():
    os.environ.setdefault("CARGO_HOME", str(local_cargo))
    os.environ.setdefault("RUSTUP_HOME", str(local_rustup))
    os.environ["PATH"] = str(local_cargo / "bin") + os.pathsep + os.environ.get("PATH", "")
    os.environ.setdefault("CARGO_NET_OFFLINE", "true")
EXTENSIONS = ROOT / "scripts/proofs/native"
PINS = {
    "confidential_token": {
        "confidential_token.rs":
            "6f00be5976632c3d1fd8eb84053c6c5bc85b7f688574bd1fb214c7fcce5112a1",
        "common/refusal.rs":
            "748da538aa02819cd6fd0970bbcb624642aeb79788e21fbb62f3c53e4bda6752",
    },
}


def require_reviewed(root, suite):
    """Stop when the test driver of a suite or a helper that it loads has changed."""
    for name, pin in PINS[suite].items():
        if hashlib.sha256((root / "runtime/tests" / name).read_bytes()).hexdigest() != pin:
            raise SystemExit(f"Review changed test driver {Path(name).name} before replay")


def patch_driver(scratch):
    """Apply the harness patch to the driver copy under scratch. Every context line must match."""
    subprocess.run(["patch", "-s", "-F", "0", "-p1", "-i", EXTENSIONS / "harness.patch"],
                   cwd=scratch, check=True)


def run(scratch, suite, funded, args):
    runtime = scratch / "runtime"
    tests = runtime / "tests"
    tests.mkdir(parents=True)
    require_reviewed(ROOT, suite)
    shutil.copyfile(ROOT / "runtime/tests" / f"{suite}.rs", tests / f"{suite}.rs")
    # Only the test driver copies exist here. Never patch a live checkout.
    patch_driver(scratch)
    for file in EXTENSIONS.glob("*.rs"):
        shutil.copyfile(file, tests / file.name)
    for path in ("src", "web", "examples", "tests/fixtures", "tests/common"):
        (runtime / path).symlink_to(ROOT / "runtime" / path, target_is_directory=True)
    for file in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(ROOT / "runtime" / file, runtime / file)
    env = os.environ.copy()
    USE_CHECKOUT_TARGET(ROOT, env)
    features = ["--features", "localnet"] if funded else []
    return subprocess.run(["cargo", "+1.100.0", "test", "--manifest-path", runtime / "Cargo.toml",
                           "--locked", "--offline", *features, "--test", suite, *args], cwd=ROOT, env=env).returncode


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--localnet", action="store_true")
    parser.add_argument("suite", choices=PINS)
    parser.add_argument("case", nargs="?")
    parser.add_argument("--no-run", action="store_true")
    args = sys.argv[1:]
    split = args.index("--") if "--" in args else len(args)
    options = parser.parse_args(args[:split])
    forwarded = args[split:]
    if options.case:
        forwarded.insert(0, options.case)
    if options.no_run:
        forwarded.insert(0, "--no-run")
    base = ROOT / "build/experiments"
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="assurance.", dir=base) as tmp:
        raise SystemExit(run(Path(tmp), options.suite, options.localnet, forwarded))
