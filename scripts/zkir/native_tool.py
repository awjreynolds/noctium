import argparse
import hashlib
import json
from pathlib import Path
import platform
import sys

ROOT = Path(__file__).resolve().parents[2]
REVIEWED = ROOT / "tests/fixtures/caller-artifact/native-zkir.json"
PROCESSORS = {"aarch64": "arm64", "AMD64": "x64", "x86_64": "x64"}


class ToolError(ValueError):
    pass


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def machine_host():
    """Name this machine as bootstrap-native.mjs does."""
    processor = platform.machine()
    return f"{sys.platform}-{PROCESSORS.get(processor, processor)}"


def verified_tool(directory):
    """Return the key tool of a build directory, or raise ToolError.

    On the reviewed host the program must have the reviewed digest. On another host a notice
    on stderr says that its digest was not reviewed.
    """
    build = json.loads((directory / "build-manifest.json").read_bytes())
    reviewed = json.loads(REVIEWED.read_bytes())
    for field in sorted(reviewed.keys() - {"host", "binarySha256"}):
        if build.get(field) != reviewed[field]:
            raise ToolError(f"the key tool in {directory} has another {field}: rebuild it with "
                            f"node scripts/zkir/bootstrap-native.mjs {directory}")
    binary = directory / "bin/zkir"
    if digest(binary) != build["binarySha256"]:
        raise ToolError(f"{binary} is not the program that its build manifest names")
    host = machine_host()
    if build.get("host") != host:
        raise ToolError(f"the key tool in {directory} was built on {build.get('host')}, "
                        f"but this machine is {host}")
    if host != reviewed["host"]:
        print(f"notice: {REVIEWED.name} has no reviewed digest for {host}, so {binary} was "
              "compared only with its own build manifest", file=sys.stderr)
    elif build["binarySha256"] != reviewed["binarySha256"]:
        raise ToolError(f"{binary} is not the reviewed program for {host}. "
                        f"Compare the build toolchain and request a digest review for "
                        f"{build['binarySha256']} before using this build.")
    return binary


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    print(verified_tool(parser.parse_args().directory.resolve()))
