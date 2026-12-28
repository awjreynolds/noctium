import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

ROOT = Path(__file__).resolve().parents[1]
RUNTIME = ROOT / "runtime"
VERSION = "+1.100.0"
use_checkout_target = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"]


def inputs():
    manifests = ["Cargo.lock", "Cargo.toml", "web/Cargo.toml"]
    files = {name: hashlib.sha256((RUNTIME / name).read_bytes()).hexdigest() for name in manifests}
    home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    for directory in (home, *(p / ".cargo" for p in (RUNTIME, *RUNTIME.parents))):
        for name in ("config", "config.toml"):
            if (directory / name).exists():
                raise ValueError(f"custom Cargo configuration: {directory / name}")
    tools = [subprocess.check_output(command, text=True) for command in
             (["cargo", VERSION, "-Vv"], ["rustc", VERSION, "-vV"], ["cc", "--version"])]
    flags = {k: v for k, v in os.environ.items()
             if k.startswith(("CARGO_BUILD_", "CARGO_PROFILE_", "CARGO_TARGET_", "RUST",
                              "CC", "CXX", "AR_", "CFLAGS", "AWS_LC_"))
             or k in ("AR", "SDKROOT", "MACOSX_DEPLOYMENT_TARGET", "PATH", "LDFLAGS",
                      "CARGO_HOME", "CARGO_INCREMENTAL", "CARGO_ENCODED_RUSTFLAGS")}
    flags.pop("CARGO_TARGET_DIR", None)
    flags.pop("CARGO_BUILD_JOBS", None)
    return hashlib.sha256(json.dumps([files, tools, flags], sort_keys=True).encode()).hexdigest()


def fingerprint(folder, key):
    entries = []
    for path in sorted(folder.rglob("*")):
        mode = path.lstat().st_mode
        if path.name.startswith(("noctium", "libnoctium")) or not (
                stat.S_ISREG(mode) or stat.S_ISDIR(mode)):
            raise ValueError(f"unexpected seed entry: {path}")
        digest = None
        if stat.S_ISREG(mode):
            with path.open("rb") as stream:
                digest = hashlib.file_digest(stream, "sha256").hexdigest()
        entries.append((str(path.relative_to(folder)), mode, digest))
    return hashlib.sha256(json.dumps([key, entries]).encode()).hexdigest()


def clone(sources, destination):
    if sys.platform == "darwin":
        subprocess.run(["cp", "-cRp", *sources, destination], check=True)
    else:
        for source in sources:
            shutil.copytree(source, destination / source.name, symlinks=True)


def require_new(path):
    if os.path.lexists(path):
        raise ValueError(f"already exists: {path}")


def publish(target, seed, key):
    packages = tomllib.loads((RUNTIME / "Cargo.lock").read_text())["package"]
    local = {p["name"] for p in packages if "source" not in p}
    external = {p["name"] for p in packages if "source" in p} - local
    built = target / "debug/build"
    selected = [p for p in built.iterdir() if p.name in external]
    if external and not selected:
        raise ValueError("no locked dependencies in Cargo build directory")
    with TemporaryDirectory(dir=seed.parent) as temp:
        directory = Path(temp) / "seed"
        artifacts = directory / "debug/build"
        artifacts.mkdir(parents=True)
        if selected:
            clone(selected, artifacts)
        pin = fingerprint(directory, key)
        require_new(seed)
        directory.rename(seed)
        return pin


def restore(seed, target, key, pin):
    require_new(target)
    if seed.name in ("", "..") or seed.is_symlink() or not seed.is_dir():
        raise ValueError(f"expected a seed directory: {seed}")
    with TemporaryDirectory(dir=target.parent) as temp:
        clone([seed], Path(temp))
        staged = Path(temp) / seed.name
        if fingerprint(staged, key) != pin:
            raise ValueError("dependency seed digest mismatch")
        require_new(target)
        staged.rename(target)


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("make").add_argument("seed", type=Path)
    use = commands.add_parser("use")
    use.add_argument("seed", type=Path)
    use.add_argument("pin")
    args = parser.parse_args()
    if not (ROOT / ".git").exists() or RUNTIME.is_symlink():
        raise ValueError("expected a Git checkout with a local runtime directory")
    target = use_checkout_target(ROOT)
    if target != RUNTIME / "target" or "CARGO_BUILD_BUILD_DIR" in os.environ:
        raise ValueError("use the checkout default Cargo directories")
    require_new(target)
    key = inputs()
    if args.action == "use":
        restore(args.seed, target, key, args.pin)
        return
    require_new(args.seed)
    with TemporaryDirectory(dir=RUNTIME) as temp:
        built = Path(temp) / "target"
        subprocess.run(["cargo", VERSION, "build", "--offline", "--locked", "--lib",
                        "--manifest-path", "runtime/Cargo.toml", "--target-dir", built],
                       cwd=ROOT, check=True)
        if key != inputs():
            raise ValueError("build inputs changed")
        pin = publish(built, args.seed, key)
        require_new(target)
        built.rename(target)
        print(pin)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
