"""Copy only the stopped dev node database. Exclude keystore and network keys."""
import hashlib
import re
import subprocess
import tarfile
from pathlib import PurePosixPath

DATABASE = re.compile(r"noctium-dev/chains/[a-zA-Z0-9_-]+/(?:paritydb|db)/full")


def save_database(node, path):
    logs = subprocess.check_output(["docker", "logs", node], stderr=subprocess.STDOUT,
                                   timeout=30).decode(errors="replace")
    matches = set(re.findall(r"/tmp/(" + DATABASE.pattern + r")(?=\s|$)", logs))
    if len(matches) != 1:
        raise RuntimeError("Expected one development database path in node log")
    base = matches.pop()
    # The Substrate archive contains headers and extrinsics. Midnight
    # stores ledger-root objects separately. Both must come from one stop.
    with path.open("xb") as raw, tarfile.open(fileobj=raw, mode="w|") as target:
        copy_database(node, base, target)
        copy_database(node, "noctium-dev/ledger_storage", target)


def copy_database(node, base, target):
    leaf = PurePosixPath(base).name
    with subprocess.Popen(["docker", "cp", f"{node}:/tmp/{base}", "-"],
                          stdout=subprocess.PIPE) as copy:
        with tarfile.open(fileobj=copy.stdout, mode="r|") as source:
            for entry in source:
                name = PurePosixPath(entry.name)
                if not name.parts or name.parts[0] != leaf or ".." in name.parts:
                    raise ValueError("Unexpected database path")
                if not (entry.isdir() or entry.isreg()):
                    raise ValueError("Expected regular database entries")
                if leaf == "full" and entry.name.rstrip("/") == leaf:
                    for parent in reversed(PurePosixPath(base).parents):
                        if parent.parts:
                            folder = tarfile.TarInfo(str(parent))
                            folder.type, folder.mode = tarfile.DIRTYPE, 0o700
                            folder.uid, folder.gid = entry.uid, entry.gid
                            target.addfile(folder)
                data = source.extractfile(entry) if entry.isreg() else None
                entry.name = str(PurePosixPath(base).parent / name)
                entry.pax_headers.clear()
                target.addfile(entry, data)
        copy.stdout.read()
        if copy.wait(timeout=60):
            raise RuntimeError("Failed to retain stopped database")


def restore_database(node, path, expected):
    with path.open("rb") as raw:
        if hashlib.file_digest(raw, "sha256").hexdigest() != expected:
            raise ValueError("Unexpected database digest")
        raw.seek(0)
        subprocess.run(["docker", "cp", "-a", "-", f"{node}:/tmp"], stdin=raw,
                       timeout=120, check=True)
