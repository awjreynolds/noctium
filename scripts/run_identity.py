"""Name the commit, the compiler and the target of a run, so that a record can join several runs.

  run_identity.py MANIFEST                  print the identity of a run that uses the artifacts of a noctium.json
  run_identity.py --commit                  print the commit, or refuse uncommitted changes outside docs
  run_identity.py --repeated NEW CURRENT    compare the record of a new run with the current one
"""
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
IDENTITY = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))


def read(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"expected regular readback file: {path}")
    with path.open("rb") as stream:
        data = stream.read(2**20 + 1)
    if len(data) > 2**20:
        raise ValueError(f"oversized evidence file {path}")
    return data


def digest(path):
    return hashlib.sha256(read(path)).hexdigest()


def render(report):
    return (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()


def changed_sources(root, *paths):
    """List the uncommitted changes. Generated reports in docs are not inputs of a run."""
    return IDENTITY["git"](root, "status", "--porcelain", "--untracked-files=all", "--",
                           *(paths or (".", ":(exclude)docs"))).decode().rstrip()


def head(root):
    return IDENTITY["git"](root, "rev-parse", "HEAD").decode().strip()


def committed_head(root):
    """Return the commit of this checkout. Refuse uncommitted changes outside docs."""
    IDENTITY["check_runtime_profile"]()
    changed = changed_sources(root)
    if changed:
        raise ValueError(f"uncommitted source changes, commit them and run again:\n{changed}")
    return head(root)


def check_commit(path, report):
    commit = report.get("commit")
    if type(commit) is not str or not re.fullmatch("[0-9a-f]{40}", commit):
        raise ValueError(f"no commit: {path} names {commit}")


def same_values(path, actual, expected, own=("commit",)):
    """Compare two records by field. Each has its own value in the fields named by `own`."""
    for key in sorted(actual.keys() | expected.keys()):
        if key not in actual or key not in expected or (
                key not in own and render(actual[key]) != render(expected[key])):
            raise ValueError(f"changed value: {path} has another {key} than the current record")


def repeated(path, current):
    """Compare the record of a new run with the current one. Only the commit may differ."""
    raw = read(path)
    report = json.loads(raw)
    if raw != render(report):
        raise ValueError(f"unexpected bytes: {path} is not in the form that the run writes")
    check_commit(path, report)
    same_values(path, report, json.loads(read(current)))
    return report


def checkout(root):
    """Name the commit and its built compiler, or the changes that make them unusable."""
    IDENTITY["check_runtime_profile"]()
    changes = IDENTITY["git"](root, "status", "--porcelain").decode().splitlines()
    return {"commit": head(root),
            "uncommittedChanges": changes,
            "compilerDigest": None if changes else IDENTITY["committed_compiler"](root).digest}


def run_identity(root, manifest):
    return {**checkout(root), "target": json.loads(Path(manifest).read_bytes())["target"]}


def main(arguments):
    match arguments:
        case ["--commit"]:
            print(committed_head(ROOT))
        case ["--repeated", new, current]:
            repeated(Path(new), Path(current))
        case [manifest] if not manifest.startswith("-"):
            print(json.dumps(run_identity(ROOT, manifest)))
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except ValueError as error:
        sys.exit(str(error))
