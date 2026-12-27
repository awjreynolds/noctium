"""Build and run the public PrivateClaim Rust SDK example offline."""
from hashlib import file_digest
import json
import os
from pathlib import Path
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / "runtime/Cargo.toml"
EXAMPLE = "sdk_private_claim_proof"
TARGET = "aarch64-apple-darwin"


def require(ok, reason):
    if not ok:
        raise ValueError(f"Rust PrivateClaim check failed: {reason}")


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def unique(pairs):
    row = dict(pairs)
    require(len(row) == len(pairs), "duplicate field")
    return row


def build(cargo):
    require(sys.platform == "darwin", "platform")
    require(platform.machine() == "arm64", "architecture")
    env = dict(os.environ, CARGO_TARGET_DIR=str(cargo), CARGO_NET_OFFLINE="true",
               RUSTUP_AUTO_INSTALL="0", MACOSX_DEPLOYMENT_TARGET="13.0")
    env.pop("CARGO_BUILD_BUILD_DIR", None)
    built = subprocess.run([
        "cargo", "+1.100.0", "build", "--locked", "--offline", "--target", TARGET,
        "--manifest-path", MANIFEST,
        "--example", EXAMPLE, "--message-format=json"],
        cwd=ROOT, env=env, check=True, capture_output=True, timeout=1200)
    rows = (json.loads(line) for line in built.stdout.splitlines())
    artifacts = {name: [] for name in ("rustTests", "rustRuntime")}
    for row in rows:
        if row.get("reason") != "compiler-artifact" or row["manifest_path"] != str(MANIFEST):
            continue
        target = row["target"]
        if target["name"] == EXAMPLE and target["kind"] == ["example"]:
            require(not row["features"], "example features")
            require(row["executable"], "example executable")
            artifacts["rustTests"].append(Path(row["executable"]))
        if target["name"] == "noctium_runtime" and target["kind"] == ["rlib"]:
            require(not row["features"], "runtime features")
            artifacts["rustRuntime"].extend(Path(path) for path in row["filenames"] if path.endswith(".rlib"))
    files = {}
    for name, paths in artifacts.items():
        require(len(paths) == 1, f"{name} artifact count")
        path = paths[0]
        require(path.is_file(), "artifact file")
        require(path.resolve(strict=True).is_relative_to(cargo.resolve() / TARGET), "artifact location")
        files[name] = path
    return files


def replay(work, fixture, cargo):
    files = build(cargo)
    pins = {name: digest(path) for name, path in files.items()}
    result = subprocess.run([files["rustTests"], fixture], cwd=work, env={"TMPDIR": str(work)},
                            capture_output=True, check=True, timeout=360)
    require(not result.stderr, "stderr")
    require(pins == {name: digest(path) for name, path in files.items()}, "binary pins")
    report = json.loads(result.stdout, object_pairs_hook=unique)
    require(type(report) is dict, "result object")
    require("binaries" not in report, "reserved binaries")
    return dict(report, binaries=pins)
