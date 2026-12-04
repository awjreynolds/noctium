#!/usr/bin/env python3
"""Find exact sourceSha256 consumers in tracked JSON at a pinned Git commit.

Run from the root of an ordinary checkout:
  python3 scripts/list-source-pin-consumers.py --base FULL_COMMIT_SHA PATH [PATH ...]

Only top-level sourceSha256 maps in JSON under tests/ and docs/development/
are searched. Other receipt schemas and plain text mentions are outside scope.
"""

import argparse
import json
import re
import subprocess
import sys


COMMIT = re.compile(r"[0-9a-fA-F]{40}\Z")
DIGEST = re.compile(r"[0-9a-fA-F]{64}\Z")


def git(root, *args):
    result = subprocess.run(
        ["git", *args], cwd=root, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        check=False,
    )
    if result.returncode:
        detail = result.stderr.decode("utf-8", errors="replace").strip()
        raise ValueError(f"git {' '.join(args[:2])}: {detail}")
    return result.stdout


def changed_path(value):
    parts = value.split("/")
    if (not value or value.startswith("/") or "\\" in value
            or any(part in ("", ".", "..") for part in parts)
            or any(char in value for char in "\t\r\n")):
        raise ValueError(f"expected a repository-relative path: {value!r}")
    return value


def tracked_json(root, base):
    tree = git(root, "ls-tree", "-rz", "--full-tree", base, "--", "tests", "docs/development")
    for record in tree.split(b"\0"):
        if not record:
            continue
        metadata, path_bytes = record.split(b"\t", 1)
        mode, kind, oid = metadata.split(b" ")
        path = path_bytes.decode("utf-8")
        if (kind == b"blob" and mode in (b"100644", b"100755")
                and path.endswith(".json")
                and (path.startswith("tests/") or path.startswith("docs/development/"))):
            yield path, oid.decode("ascii")


def tracked_changed_paths(root, base, paths):
    names = git(
        root, "--literal-pathspecs", "ls-tree", "-rz", "--name-only", "--full-tree", base, "--", *paths,
    )
    tracked = {name.decode("utf-8") for name in names.split(b"\0") if name}
    return [path for path in paths if path in tracked]


def pointer(key):
    return "/sourceSha256/" + key.replace("~", "~0").replace("/", "~1")


def find_consumers(root, base, paths):
    rows = []
    for consumer, oid in tracked_json(root, base):
        try:
            document = json.loads(git(root, "cat-file", "blob", oid))
        except (UnicodeError, json.JSONDecodeError) as error:
            raise ValueError(f"{consumer} at {base}: invalid JSON: {error}") from error
        if not isinstance(document, dict):
            continue
        pins = document.get("sourceSha256")
        if not isinstance(pins, dict):
            continue
        for path in paths:
            digest = pins.get(path)
            if isinstance(digest, str) and DIGEST.fullmatch(digest):
                rows.append((path, consumer, pointer(path), digest))
    return sorted(rows)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", required=True, help="full 40-character Git commit ID")
    parser.add_argument("paths", nargs="+", metavar="PATH", help="exact repository-relative changed path")
    args = parser.parse_args(argv)
    try:
        if not COMMIT.fullmatch(args.base):
            raise ValueError("--base must be a full 40-character Git commit ID")
        paths = sorted({changed_path(path) for path in args.paths})
        root = git(None, "rev-parse", "--show-toplevel").decode("utf-8").strip()
        if git(root, "cat-file", "-t", args.base).strip() != b"commit":
            raise ValueError("--base must name a commit")
        rows = find_consumers(root, args.base, tracked_changed_paths(root, args.base, paths))
    except ValueError as error:
        parser.error(str(error))
    print("changed_path\tconsumer_path\tjson_pointer\tsha256")
    for row in rows:
        print("\t".join(row))
    return 0


if __name__ == "__main__":
    sys.exit(main())
