"""Name the Noctium compiler of a checkout by the content of its sources."""
import argparse
from collections import namedtuple
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess

check_runtime_profile = runpy.run_path(str(Path(__file__).with_name("cargo_target.py")))["check_runtime_profile"]
CONFIG = ("lakefile.lean", "lake-manifest.json", "lean-toolchain")
FLAGS = ("LEAN_CC", "LEAN_AR", "LEAN_OPTS", "LEANC_OPTS", "CFLAGS", "CXXFLAGS", "LDFLAGS")
SOURCES = ("Noctium", "Noctium.lean", "NoctiumMain.lean", *CONFIG)
HEADER = "runtime/include/noctium_native.h"
Compiler = namedtuple("Compiler", "digest commit header")


def git(root, *arguments):
    return subprocess.run(["git", *arguments], cwd=root, check=True, capture_output=True).stdout


def source_tree(root, commit, *paths):
    rows = git(root, "ls-tree", "-rz", "--full-tree", commit, "--", *paths).split(b"\0")[:-1]
    files = {}
    for row in rows:
        meta, path = row.split(b"\t", 1)
        name = path.decode()
        if name.endswith(".lean") or name in CONFIG or name.startswith("Noctium/"):
            mode, _, blob = meta.split()
            if mode not in (b"100644", b"100755"):
                raise ValueError(f"not a regular compiler input: {name}")
            files[name] = blob.decode()
    for source in SOURCES:
        if source not in files and not any(name.startswith(source + "/") for name in files):
            raise SystemExit(f"{commit} has no compiler source {source}")
    return files


def read_blob(reader, blob):
    reader.stdin.write(blob.encode() + b"\n")
    reader.stdin.flush()
    key, kind, size = reader.stdout.readline().split()
    if key.decode() != blob or kind != b"blob":
        raise ValueError(f"missing compiler input {blob}")
    data = reader.stdout.read(int(size))
    if reader.stdout.read(1) != b"\n":
        raise ValueError(f"incomplete compiler input {blob}")
    return data.decode()


def resolve_module(files, path, parts, builtin, staged=()):
    if not parts or any(p in ("", ".", "..") or "/" in p or "\\" in p for p in parts):
        raise ValueError(f"invalid import in {path}")
    name = "/".join(parts) + ".lean"
    sibling = str(Path(path).parent / name)
    candidates = {name, sibling} & files.keys() if len(parts) == 1 else {name} & files.keys()
    if len(parts) == 1:
        candidates.update(p for p in staged if Path(p).name == name and p in files)
    if (builtin / name).with_suffix(".olean").is_file():
        if candidates:
            raise ValueError(f"shadowed toolchain import {name}")
        return None
    if len(candidates) != 1:
        raise ValueError(f"unresolved or ambiguous import {name} in {path}")
    return candidates.pop()


def imports(parser, path, source):
    parser.stdin.write(json.dumps([path, source], ensure_ascii=False) + "\n")
    parser.stdin.flush()
    line = parser.stdout.readline()
    if not line:
        raise ValueError(f"cannot read imports of {path}")
    return json.loads(line)


def output_modules(root, files, contracts, staged=()):
    if json.loads(git(root, "cat-file", "blob", files["lake-manifest.json"]))["packages"]:
        raise ValueError("compiler identity requires review of external Lake packages")
    builtin = Path(subprocess.check_output(["lean", "--print-libdir"], cwd=root, text=True).strip())
    pending = [(name, True) for name in contracts]
    found, visited = set(), set()
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=root, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as reader, subprocess.Popen(
            ["lake", "script", "run", "compilerInputs"], cwd=root, stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, text=True, encoding="utf-8") as parser:
        header = parser.stdout.readline()
        if not header:
            raise ValueError("Lake refused compiler inputs")
        roots, options = json.loads(header)
        if not roots:
            raise ValueError("missing Lake compiler roots")
        for parts in roots:
            pending.append((resolve_module(files, "", parts, builtin), False))
        while pending:
            path, contract = pending.pop()
            if (path, contract) in visited:
                continue
            visited.add((path, contract))
            if not contract:
                found.add(path)
            if path not in files:
                raise ValueError(f"missing committed Lean source {path}")
            source = read_blob(reader, files[path])
            if contract:
                source = "import Noctium.Compiler " + source
            for parts in imports(parser, path, source):
                if name := resolve_module(files, path, parts, builtin, staged):
                    pending.append((name, False))
    if parser.returncode or reader.returncode:
        raise ValueError("compiler import discovery failed")
    return found, options


def identity(files, paths, scope, options=()):
    flags = {name: os.environ.get(name) for name in FLAGS} if scope == "emission" else {}
    entries = [(name, files[name]) for name in sorted(paths)]
    return hashlib.sha256(json.dumps([scope, options, flags, entries], sort_keys=True).encode()).hexdigest()


def check_lean_environment():
    for name in ("LEAN_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN", "NOCTIUM_USE_LEAN_PATH"):
        if name in os.environ:
            raise ValueError(f"unset {name} before identifying live compiler inputs")


def emission_inputs(root, files, contracts, staged=()):
    check_lean_environment()
    for name in CONFIG:
        if (Path(root) / name).read_bytes() != git(root, "cat-file", "blob", files[name]):
            raise ValueError(f"use a checkout with the requested {name}")
    modules, options = output_modules(root, files, contracts, staged)
    return modules.union(CONFIG), options


def compiler_digest(root, commit, *contracts):
    files = source_tree(root, commit, *(() if contracts else SOURCES))
    if contracts:
        paths, options = emission_inputs(root, files, set(map(str, contracts)))
        return identity(files, paths, "emission", options)
    return identity(files, files, "proof")


def committed_compiler(root, *packed, proof=False, proof_imports=()):
    """Identify a built compiler and the commit supplying its inputs.

    Refuse if a source, the header or a packed file has uncommitted changes, or if the built
    compiler is older than its sources.
    """
    check_runtime_profile()
    if proof_imports and not proof:
        raise ValueError("staged imports require a proof record")
    inputs = [*SOURCES, HEADER, *map(str, packed), *proof_imports]
    changed = git(root, "status", "--porcelain", "--untracked-files=all", "--", *inputs).decode()
    if changed:
        raise SystemExit(f"commit these bundle inputs first:\n{changed.rstrip()}")
    contracts = set()
    for name in packed:
        path = Path(root) / name
        if path.suffix == ".lean":
            contracts.add(str(path.relative_to(root)))
        elif path.is_dir():
            contracts.update(str(p.relative_to(root)) for p in path.rglob("*.lean"))
    commit = git(root, "rev-parse", "HEAD").decode().strip()
    modules = []
    if contracts:
        files = source_tree(root, commit)
        paths, options = emission_inputs(root, files, contracts, proof_imports)
        changed = git(root, "status", "--porcelain", "--", *sorted(paths)).decode()
        if changed:
            raise SystemExit(f"commit these bundle inputs first:\n{changed.rstrip()}")
        modules = ["+" + path[:-5].replace("/", ".") for path in sorted(paths)
                   if path.endswith(".lean") and (path.startswith("Noctium/") or path == "Noctium.lean")]
    if contracts and not proof:
        digest = identity(files, paths, "emission", options)
    else:
        digest = compiler_digest(root, commit)
    built = subprocess.run(["lake", "build", "--no-build", "noctium", *modules], cwd=root,
                           capture_output=True, text=True)
    if built.returncode:
        raise SystemExit("noctium is missing or older than its sources: run lake build noctium and the imported modules")
    return Compiler(digest, commit, Path(root) / HEADER)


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
    check_runtime_profile()
    manifests = {name: json.loads((Path(bundle) / "manifest.json").read_bytes())
                 for name, bundle in bundles.items()}
    compiler = manifest_compiler(manifests)
    contracts = set()
    for name, manifest in manifests.items():
        sources = {item["name"] for item in manifest.get("entries", []) if item["role"] == "source"}
        if not sources:
            raise ValueError(f"{name} names no contract source")
        contracts.update(sources)
    commit = git(root, "rev-parse", "HEAD").decode().strip()
    current = compiler_digest(root, commit, *contracts)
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
    at = modes.add_parser("at", help="print the proof digest or the digest for listed contracts")
    at.add_argument("commit")
    at.add_argument("contracts", nargs="*")
    built = modes.add_parser("built", help="print the digest and commit of the built compiler")
    built.add_argument("packed", nargs="*", help="a file that the bundle also packs")
    bundled = modes.add_parser("bundled", help="print the digest that proof bundles name")
    bundled.add_argument("bundles", nargs="+", help="a bundle folder")
    arguments = parser.parse_args()
    if arguments.mode == "at":
        print(compiler_digest(checkout, arguments.commit, *arguments.contracts))
    elif arguments.mode == "bundled":
        try:
            print(bundled_compiler(checkout, {name: name for name in arguments.bundles}))
        except ValueError as error:
            raise SystemExit(str(error)) from None
    else:
        compiler = committed_compiler(checkout, *arguments.packed)
        print(json.dumps({"compilerDigest": compiler.digest, "compilerRevision": compiler.commit}))
