#!/usr/bin/env python3
"""Prune old, unreferenced entries from the shared generated Lake cache.

Run after Lean builds have stopped. The default is a read-only report. This
script never visits source trees, private state, or other build directories.
"""

import argparse
import json
import re
import subprocess
import time
from pathlib import Path


def check_roots(cache: Path) -> None:
    for path in (cache.parent, cache, cache / "outputs", cache / "artifacts"):
        if path.is_symlink() or not path.is_dir():
            raise RuntimeError(f"expected a real Lake cache directory: {path}")


def output_records(directory: Path) -> list[Path]:
    # An incomplete scan would leave some referenced blobs unprotected.
    records = []
    for path in directory.iterdir():
        if path.is_symlink():
            raise RuntimeError(f"unexpected link in Lake outputs: {path}")
        if path.is_dir():
            records.extend(output_records(path))
        elif path.suffix == ".json":
            records.append(path)
    return records


def shared_cache() -> Path:
    checkout = Path(__file__).resolve().parents[1]
    common_git = subprocess.check_output(
        ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
        cwd=checkout,
        text=True,
    ).strip()
    return Path(common_git).resolve().parent / ".lake" / "artifact-cache"


def artifact_references(value: object, names: set[str]) -> set[str]:
    if isinstance(value, str):
        return {value} if value in names else set()
    if isinstance(value, list):
        return set().union(*(artifact_references(item, names) for item in value))
    if isinstance(value, dict):
        return set().union(*(artifact_references(item, names) for item in value.values()))
    return set()


def unchanged(path: Path, size: int, mtime_ns: int) -> bool:
    try:
        current = path.lstat()
    except FileNotFoundError:
        return False
    return not path.is_symlink() and current.st_size == size and current.st_mtime_ns == mtime_ns


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--days", type=int, default=14, help="retain recent cache entries (default: 14)")
    parser.add_argument("--apply", action="store_true", help="delete eligible generated cache entries")
    args = parser.parse_args()
    if args.days < 1:
        parser.error("--days must be at least 1")

    cache = shared_cache()
    outputs = cache / "outputs"
    artifacts = cache / "artifacts"
    check_roots(cache)

    cutoff = time.time() - args.days * 86400
    blobs = {
        path.name: path for path in artifacts.iterdir()
        if re.fullmatch(r"[0-9a-f]{16}(?:\.(?:olean|ilean|c|o|dylib|so|dll|exe|a))?", path.name)
        and not path.is_symlink() and path.is_file()
    }
    manifests = output_records(outputs)
    old_manifests: list[tuple[Path, int, int]] = []
    retained_manifests: list[tuple[Path, int, int]] = []
    protected: set[str] = set()
    for path in manifests:
        stat = path.stat()
        owned = path.parent == outputs / "noctium" and re.fullmatch(r"[0-9a-f]{16}\.json", path.name)
        if owned and stat.st_mtime < cutoff:
            old_manifests.append((path, stat.st_size, stat.st_mtime_ns))
        else:
            retained_manifests.append((path, stat.st_size, stat.st_mtime_ns))
            # Parse every retained manifest before allowing any deletion.
            try:
                manifest = json.loads(path.read_text())
            except (json.JSONDecodeError, UnicodeDecodeError):
                raise ValueError("invalid retained Lake manifest JSON") from None
            protected.update(artifact_references(manifest, blobs.keys()))

    old_blobs: list[tuple[Path, int, int]] = []
    for name, path in blobs.items():
        stat = path.stat()
        if stat.st_mtime < cutoff and name not in protected:
            old_blobs.append((path, stat.st_size, stat.st_mtime_ns))

    bytes_to_unlink = sum(size for _, size, _ in old_blobs)
    mode = "apply" if args.apply else "dry run"
    print(f"{mode}: {cache}")
    print(f"retained manifests: {len(manifests) - len(old_manifests)}")
    print(f"old manifests: {len(old_manifests)}")
    print(f"old unreferenced artifacts: {len(old_blobs)} ({bytes_to_unlink / 1e9:.2f} GB logical)")
    if not args.apply:
        return 0

    # A changed manifest or artifact means a build touched the cache during
    # the scan. Fail before removing anything. Run only after Lean is idle.
    check_roots(cache)
    if set(output_records(outputs)) != set(manifests):
        raise RuntimeError("Lake outputs changed during scan; retry when builds are idle")
    for path, size, mtime_ns in old_manifests + retained_manifests + old_blobs:
        if not unchanged(path, size, mtime_ns):
            raise RuntimeError(f"cache entry changed during scan: {path}")
    for path, _, _ in old_manifests:
        path.unlink()
    for path, _, _ in old_blobs:
        path.unlink()
    print("pruned generated cache entries")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
