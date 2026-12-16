#!/usr/bin/env python3
"""Check the exact local source closure selected by the continuation target."""

import hashlib
import json
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
VENDOR = Path("runtime/vendor")
PROFILE = ROOT / "profiles/midnight-ledger-9-zkir-continuation-3.3.0-target.json"


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", *args], cwd=ROOT)


def main() -> int:
    source = json.loads(PROFILE.read_text())
    expected_hash = source.get("vendorSha256")
    expected_count = source.get("vendorFileCount")
    if not isinstance(expected_hash, str) or len(expected_hash) != 64:
        raise ValueError("continuation target has no vendor SHA-256 pin")
    if not isinstance(expected_count, int) or expected_count <= 0:
        raise ValueError("continuation target has no vendor file-count pin")
    if git("status", "--porcelain", "--untracked-files=all", "--ignored", "--", str(VENDOR)):
        raise ValueError("continuation vendor source is not a clean tracked closure")
    paths = sorted(p for p in git("ls-files", "-z", "--", str(VENDOR)).split(b"\0") if p)
    digest = hashlib.sha256()
    for raw in paths:
        path = ROOT / raw.decode("utf-8")
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"continuation vendor file is not regular: {path}")
        data = path.read_bytes()
        digest.update(len(raw).to_bytes(8, "big"))
        digest.update(raw)
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
    actual_hash = digest.hexdigest()
    if len(paths) != expected_count or actual_hash != expected_hash:
        raise ValueError(
            f"continuation vendor drift: {len(paths)} files, SHA-256 {actual_hash}"
        )
    print(f"continuation vendor verified: {len(paths)} files, SHA-256 {actual_hash}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (KeyError, OSError, subprocess.CalledProcessError, ValueError) as exc:
        sys.exit(str(exc))
