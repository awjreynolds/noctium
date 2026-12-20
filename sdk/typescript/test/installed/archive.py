"""Compare the installed SDK and served WASM files with the packed archive, without extracting it."""
from contextlib import ExitStack
import gzip
import hashlib
import json
from pathlib import Path
import re
import stat
import tarfile
import zlib

FILES = frozenset(json.loads(Path(__file__).with_name("files.json").read_bytes()))
HISTORICAL_FILES = FILES - {"typescript/dist/transaction-host.d.ts", "typescript/dist/transaction-host.js"}
WASM = {name for name in FILES if name.startswith("web/noctium_witness")}
BLOCK = tarfile.BLOCKSIZE
CHUNK = 128 * 1024


def require(ok):
    if not ok:
        raise ValueError("invalid SDK archive or installed files")


def validate_archive_pins(pins, *, historical=False):
    """Validate the closed digest map selected by the reviewed corpus context."""
    require(type(historical) is bool)
    files, size = (HISTORICAL_FILES, 24) if historical else (FILES, 26)
    require(type(pins) is dict and pins.keys() == files and len(pins) == size)
    require(all(type(value) is str and re.fullmatch("[0-9a-f]{64}", value) for value in pins.values()))
    return pins


def check_tree(work, package):
    # Inspect each directory before descending. Reject links and unexpected
    # directories even if no file below them belongs to the public inventory.
    for path in (work, work / "node_modules", package.parent, work / "web"):
        require(stat.S_ISDIR(path.lstat().st_mode))
    directories = {parent for name in FILES for parent in Path(name).parents}
    for parent in sorted(directories, key=lambda p: len(p.parts)):
        directory = package / parent
        require(stat.S_ISDIR(directory.lstat().st_mode))
        expected = {Path(name).name for name in FILES if Path(name).parent == parent}
        expected.update(child.name for child in directories if child != parent and child.parent == parent)
        require({child.name for child in directory.iterdir()} == expected)
    served = {p.name for p in (work / "web").iterdir() if p.name.startswith("noctium_witness")}
    require(served == {Path(name).name for name in WASM})


def compare_member(stream, size, paths):
    digest = hashlib.sha256()
    with ExitStack() as stack:
        copies = []
        for path in paths:
            info = path.lstat()
            require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and info.st_size == size)
            copies.append(stack.enter_context(path.open("rb")))
        remaining = size
        while remaining:
            data = stream.read(min(CHUNK, remaining))
            require(data and all(file.read(len(data)) == data for file in copies))
            digest.update(data)
            remaining -= len(data)
        require(all(file.read(1) == b"" for file in copies))
    padding = -size % BLOCK
    require(stream.read(padding) == bytes(padding))
    return digest.hexdigest()


def verify_archive(work, tarball):
    """Return only reviewed relative names and SHA-256 values. Redact filesystem and archive errors."""
    try:
        work, tarball = Path(work), Path(tarball)
        package = work / "node_modules/@noctium/sdk"
        check_tree(work, package)
        require(stat.S_ISREG(tarball.lstat().st_mode))
        remaining = {"package/" + name: name for name in FILES}
        pins = {}
        # npm emits short, ordinary tar members. Read one header at a time so
        # extended paths, links and duplicate entries cannot replace a member.
        with gzip.open(tarball, "rb") as stream:
            while remaining:
                member = tarfile.TarInfo.frombuf(stream.read(BLOCK), "utf-8", "strict")
                require(member.type in (tarfile.REGTYPE, tarfile.AREGTYPE) and not member.linkname)
                require(member.name in remaining and member.size >= 0)
                name = remaining.pop(member.name)
                require(member.mode == (0o755 if name == "node/noctium_node.node" else 0o644))
                paths = [package / name]
                if name in WASM:
                    paths.append(work / name)
                pins[name] = compare_member(stream, member.size, paths)
            # Read through gzip's checksum. Reject further members, even after
            # the end marker or inside a concatenated gzip stream.
            require(stream.read(2 * BLOCK) == bytes(2 * BLOCK))
            while tail := stream.read(CHUNK):
                require(len(tail) % BLOCK == 0 and not any(tail))
        return validate_archive_pins(pins)
    except (OSError, EOFError, ValueError, tarfile.TarError, zlib.error):
        raise ValueError("invalid SDK archive or installed files") from None
