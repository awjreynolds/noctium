"""Stage complete Cargo profiles before ledger replay, within the runner cache limit."""
from pathlib import Path
import os
import shutil
import subprocess
import sys

# Both halves of the cross-build are needed for WebAssembly dependency reuse.
GROUPS = (("debug",), ("wasm", "wasm32-unknown-unknown/wasm"), ("zkir",))


def stage(target, snapshot, limit_mib=2500):
    snapshot.mkdir(mode=0o700)
    selected = []
    for group in GROUPS:
        paths = [target / name for name in group]
        if not all(path.is_dir() and not path.is_symlink() for path in paths):
            continue
        sizes = subprocess.check_output(["du", "-sm", *paths], text=True)
        size = sum(int(line.split()[0]) for line in sizes.splitlines())
        if size > limit_mib:
            continue
        for name in group:
            shutil.copytree(target / name, snapshot / name, copy_function=os.link, symlinks=True)
            selected.append(name)
        limit_mib -= size
    return selected


if __name__ == "__main__":
    profiles = stage(Path(os.environ["CARGO_TARGET_DIR"]), Path(sys.argv[1]))
    print("Selected Cargo outputs:", ", ".join(profiles) or "none")
    if profiles:
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            print("save=true", file=output)
