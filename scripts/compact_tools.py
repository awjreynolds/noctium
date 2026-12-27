#!/usr/bin/env python3
"""Find the pinned Compact compiler and runtime package, or install them.

  compact_tools.py            print the path of the compiler, then the path of the runtime
  compact_tools.py --install  download both into build/native-220/compact and print the paths

COMPACTC and COMPACT_RUNTIME name other copies. Every copy must have the digests that
docs/compatibility/native-220-recipes.json pins. The download is the release that
midnight-releases.json names, and the runtime comes from the lock file of scripts/compact-reference.
"""

import argparse
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from urllib.request import urlopen
import zipfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
NATIVE = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))
PUBLISHED = NATIVE["PUBLISHED"]
REFERENCE = ROOT / "scripts/compact-reference"
PLACE = "build/native-220"


class ToolError(Exception):
    """A Compact tool is missing or is not the pinned one."""


def main_checkout():
    """Return the checkout that shares its downloads with its worktrees."""
    if given := os.environ.get("NOCTIUM_CHECKOUT"):
        return Path(given)
    common = subprocess.run(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
                            cwd=ROOT, capture_output=True, text=True, check=False)
    return Path(common.stdout.strip()).parent if common.returncode == 0 else ROOT


def pinned_tool(name):
    """Return the path of a Compact tool after a check of its pinned digest."""
    item = json.loads(NATIVE["RECIPES"].read_bytes())["external"][name]
    if given := os.environ.get(name):
        if not NATIVE["is_pinned"](Path(given), item):
            raise ToolError(f"{given} is missing or is not the pinned {name}")
        return Path(given).resolve()
    found = NATIVE["find_pinned"](item, main_checkout())
    if found is None:
        raise ToolError(f"no pinned {name} in {PLACE}. "
                        "Run python3 scripts/compact_tools.py --install")
    return found.resolve()


def compact_tools():
    """Return the pinned compiler and the pinned runtime package."""
    return pinned_tool("COMPACTC"), pinned_tool("COMPACT_RUNTIME")


def install():
    """Download the compiler release and install the locked runtime package."""
    release, platform = PUBLISHED["RELEASES"]["compactc"], PUBLISHED["release_platform"]()
    with urlopen(PUBLISHED["asset_url"](platform), timeout=300) as response:
        archive = PUBLISHED["checked_archive"](response.read(), platform)
    compiler = ROOT / PLACE / "compact" / release["version"]
    with zipfile.ZipFile(io.BytesIO(archive)) as programs:
        programs.extractall(compiler)
        for name in programs.namelist():
            (compiler / name).chmod(0o755)
    runtime = ROOT / PLACE / "compact/runtime"
    runtime.mkdir(parents=True, exist_ok=True)
    for name in ("package.json", "package-lock.json"):
        shutil.copyfile(REFERENCE / name, runtime / name)
    subprocess.run(["npm", "ci", "--prefix", str(runtime), "--ignore-scripts", "--no-audit",
                    "--no-fund"], check=True, stdout=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__.partition("\n")[0])
    parser.add_argument("--install", action="store_true")
    if parser.parse_args().install:
        install()
    try:
        print(*compact_tools(), sep="\n")
    except ToolError as error:
        raise SystemExit(str(error)) from error


if __name__ == "__main__":
    main()
