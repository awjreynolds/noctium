#!/usr/bin/env python3
"""Get and check the zkir program that Midnight publishes with compactc.

Usage: python3 scripts/zkir/published_tool.py DIRECTORY

Downloads the release archive for this machine, checks it against `midnight-releases.json` and
writes DIRECTORY/zkir-v4. Scripts that size circuits or make keys accept only this program.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import platform
import subprocess
import sys
import zipfile
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[2]
RELEASES = {r["name"]: r for r in json.loads((ROOT / "midnight-releases.json").read_text())["releases"]}
PROGRAM = "zkir-v4"
PLATFORMS = {
    ("Darwin", "arm64"): "aarch64-darwin",
    ("Darwin", "x86_64"): "x86_64-darwin",
    ("Linux", "aarch64"): "aarch64-unknown-linux-musl",
    ("Linux", "x86_64"): "x86_64-unknown-linux-musl",
}


def sha256(data: bytes) -> str:
    return "sha256:" + hashlib.sha256(data).hexdigest()


def release_platform(system: str | None = None, machine: str | None = None) -> str:
    host = (system or platform.system(), machine or platform.machine())
    if host not in PLATFORMS:
        raise ValueError(f"Midnight publishes no {PROGRAM} for {' '.join(host)}")
    return PLATFORMS[host]


def published_program(program: Path) -> tuple[Path, dict]:
    """Return the resolved program and its identity, or raise ValueError for any other file."""
    program, name = program.resolve(strict=True), release_platform()
    compactc, zkir = RELEASES["compactc"], RELEASES["zkir"]
    digest, expected = sha256(program.read_bytes()), compactc["programs"][name][PROGRAM]
    if digest != expected:
        raise ValueError(f"{program} is not the published {PROGRAM} for {name}: {digest}")
    version = subprocess.check_output([program, "--version"], text=True, timeout=10).strip()
    if version != f"midnight-zkir {zkir['version']}":
        raise ValueError(f"{program} reports another version: {version}")
    return program, {
        "program": PROGRAM,
        "platform": name,
        "sha256": digest.removeprefix("sha256:"),
        "release": compactc["tag"],
        "version": version,
    }


def asset_name(name: str) -> str:
    return f"compactc_v{RELEASES['compactc']['version']}_{name}.zip"


def asset_url(name: str) -> str:
    compactc = RELEASES["compactc"]
    return f"{compactc['repository']}/releases/download/{compactc['tag']}/{asset_name(name)}"


def checked_archive(archive: bytes, name: str) -> bytes:
    """Return the release archive for a platform, or raise ValueError for any other content."""
    asset = asset_name(name)
    if sha256(archive) != RELEASES["compactc"]["assets"][asset]:
        raise ValueError(f"{asset} is not the published archive: {sha256(archive)}")
    return archive


def unpack(archive: bytes, name: str, directory: Path) -> Path:
    data = zipfile.ZipFile(io.BytesIO(checked_archive(archive, name))).read(PROGRAM)
    if sha256(data) != RELEASES["compactc"]["programs"][name][PROGRAM]:
        raise ValueError(f"{asset_name(name)} holds another {PROGRAM}: {sha256(data)}")
    directory.mkdir(parents=True, exist_ok=True)
    program = directory / PROGRAM
    program.write_bytes(data)
    program.chmod(0o755)
    return program


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    directory = parser.parse_args().directory
    name = release_platform()
    with urlopen(asset_url(name), timeout=300) as response:
        program = unpack(response.read(), name, directory)
    print(json.dumps(published_program(program)[1], indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
