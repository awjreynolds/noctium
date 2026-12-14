#!/usr/bin/env python3
"""Run local assurance cases in an isolated copy of the two pinned test drivers."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import sys
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CACHE_ROOT = ROOT.parents[2] if ROOT.parent.name == "worktrees" else ROOT
local_cargo = CACHE_ROOT / "build/toolchains/cargo"
local_rustup = CACHE_ROOT / "build/toolchains/rustup"
if local_cargo.is_dir() and local_rustup.is_dir():
    os.environ.setdefault("CARGO_HOME", str(local_cargo))
    os.environ.setdefault("RUSTUP_HOME", str(local_rustup))
    os.environ["PATH"] = str(local_cargo / "bin") + os.pathsep + os.environ.get("PATH", "")
    os.environ.setdefault("CARGO_TARGET_DIR", str(CACHE_ROOT / "runtime/target"))
    os.environ.setdefault("CARGO_NET_OFFLINE", "true")
EXTENSIONS = ROOT / "scripts/proofs/native"
PINS = {
    "confidential_token": "d9168c3e8311640eaf8b75ebbe6a0c6cb617601fdaf20b075c4f511e45b7aacc",
    "host_protocol": "096c3855653aeb7cb2c1d1f467e8f5b12074ab5a528bf61de8e0c2722facefda",
}


def run(scratch, suite, funded, args):
    runtime = scratch / "runtime"
    tests = runtime / "tests"
    tests.mkdir(parents=True)
    for suite_name, pin in PINS.items():
        path = ROOT / "runtime/tests" / (suite_name + ".rs")
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != pin:
            raise SystemExit(f"Review changed test driver {path.name} before replay")
        (tests / path.name).write_bytes(data)
    # Only the test driver copies exist here. Never patch a live checkout.
    subprocess.run(["patch", "-s", "-F", "0", "-p1", "-i", EXTENSIONS / "harness.patch"],
                   cwd=scratch, check=True)
    for file in EXTENSIONS.glob("*.rs"):
        shutil.copyfile(file, tests / file.name)
    for path in ("src", "web", "examples", "vendor", "tests/fixtures", "tests/common"):
        (runtime / path).symlink_to(ROOT / "runtime" / path, target_is_directory=True)
    for file in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(ROOT / "runtime" / file, runtime / file)
    env = os.environ.copy()
    env.setdefault("CARGO_TARGET_DIR", str(CACHE_ROOT / "runtime/target"))
    features = "localnet,zkir-321" if funded else "zkir-321"
    return subprocess.run(["cargo", "+1.100.0", "test", "--manifest-path", runtime / "Cargo.toml",
                           "--locked", "--offline", "--no-default-features", "--features", features,
                           "--test", suite, *args], cwd=ROOT, env=env).returncode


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
