"""Name the Noctium compiler of a checkout by the content of its sources."""
import argparse
from collections import namedtuple
import hashlib
import json
from pathlib import Path
import re
import subprocess

SOURCES = ("Noctium", "Noctium.lean", "NoctiumMain.lean", "lakefile.lean", "lake-manifest.json",
           "lean-toolchain")
HEADER = "runtime/include/noctium_native.h"
Compiler = namedtuple("Compiler", "digest commit header")


def git(root, *arguments):
    return subprocess.run(["git", *arguments], cwd=root, check=True, capture_output=True).stdout


def compiler_digest(root, commit):
    """Digest the sorted paths and blob hashes of the compiler sources at a commit."""
    entries = git(root, "ls-tree", "-r", "-z", "--full-tree", "--format=%(path)%x09%(objectname)",
                  commit, "--", *SOURCES).split(b"\0")[:-1]
    missing = [source for source in SOURCES
               if not any(entry.startswith((f"{source}\t".encode(), f"{source}/".encode()))
                          for entry in entries)]
    if missing:
        raise SystemExit(f"{commit} has no compiler source {', '.join(missing)}")
    return hashlib.sha256(b"".join(entry + b"\0" for entry in sorted(entries))).hexdigest()


def committed_compiler(root, *packed):
    """Identify the built compiler by its digest and the last commit that changed it or its header.

    Refuse if a source, the header or a packed file has uncommitted changes, or if the built
    compiler is older than its sources.
    """
    inputs = [*SOURCES, HEADER, *map(str, packed)]
    changed = git(root, "status", "--porcelain", "--untracked-files=all", "--", *inputs).decode()
    if changed:
        raise SystemExit(f"commit these bundle inputs first:\n{changed.rstrip()}")
    built = subprocess.run(["lake", "build", "--no-build", "noctium"], cwd=root,
                           capture_output=True, text=True)
    if built.returncode:
        raise SystemExit("noctium is missing or older than its sources: run lake build noctium")
    commit = git(root, "log", "-1", "--format=%H", "--", *SOURCES, HEADER).decode().strip()
    return Compiler(compiler_digest(root, commit), commit, Path(root) / HEADER)


def is_digest(value):
    return type(value) is str and re.fullmatch("[0-9a-f]{64}", value) is not None


def manifest_compiler(manifests):
    """Return the one compiler digest that all named bundle manifests carry."""
    digests = {name: manifest.get("compiler", {}).get("sourceDigest")
               for name, manifest in manifests.items()}
    for name, digest in digests.items():
        if not is_digest(digest):
            raise ValueError(f"{name} names no compiler digest")
    first, expected = next(iter(digests.items()))
    for name, digest in digests.items():
        if digest != expected:
            raise ValueError(f"{name} and {first} name different compilers")
    return expected


def bundled_compiler(root, bundles):
    """Return the compiler digest of the named bundles, which must be the one of the checkout."""
    compiler = manifest_compiler({name: json.loads((Path(bundle) / "manifest.json").read_bytes())
                                  for name, bundle in bundles.items()})
    commit = git(root, "rev-parse", "HEAD").decode().strip()
    current = compiler_digest(root, commit)
    if compiler != current:
        raise ValueError(f"the bundles name compiler {compiler}, "
                         f"but commit {commit} has compiler {current}")
    return compiler


def check_compiler(record, expected=None):
    """Refuse a record without a compiler digest, or with another one than its evidence names."""
    if not is_digest(record.get("compilerDigest")):
        raise ValueError("the record names no compiler digest")
    if expected is not None and record["compilerDigest"] != expected:
        raise ValueError("the record names another compiler digest than its bundles")


if __name__ == "__main__":
    checkout = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    modes.add_parser("at", help="print the digest at a Git commit").add_argument("commit")
    built = modes.add_parser("built", help="print the digest and commit of the built compiler")
    built.add_argument("packed", nargs="*", help="a file that the bundle also packs")
    bundled = modes.add_parser("bundled", help="print the digest that proof bundles name")
    bundled.add_argument("bundles", nargs="+", help="a bundle folder")
    arguments = parser.parse_args()
    if arguments.mode == "at":
        print(compiler_digest(checkout, arguments.commit))
    elif arguments.mode == "bundled":
        try:
            print(bundled_compiler(checkout, {name: name for name in arguments.bundles}))
        except ValueError as error:
            raise SystemExit(str(error)) from None
    else:
        compiler = committed_compiler(checkout, *arguments.packed)
        print(json.dumps({"compilerDigest": compiler.digest, "compilerRevision": compiler.commit}))
