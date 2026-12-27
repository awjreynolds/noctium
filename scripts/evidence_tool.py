#!/usr/bin/env python3
import fcntl
import json
import os
from pathlib import Path
import sys

INDEPENDENT = {"cat-file", "check-ignore", "clone", "config", "hash-object", "ls-files", "remote"}
NAMED_COMMIT = {"archive", "ls-tree", "merge-base", "show"}


def git_command(arguments, folder):
    rest = list(arguments)
    while rest and rest[0].startswith("-"):
        option = rest.pop(0)
        if option in ("-C", "-c", "--git-dir", "--work-tree") and rest:
            value = rest.pop(0)
            folder = folder / value if option == "-C" else folder
    return folder.resolve(), rest


def repository(folder):
    return next((parent for parent in (folder, *folder.parents) if (parent / ".git").exists()), None)


def holds_output(path, outputs):
    plain = path.rstrip("/").removeprefix("./")
    return plain in ("", ".") or any(c in plain for c in ":*?[") or any(
        name == plain or name.startswith(plain + "/") for name in outputs)


def reads_tree(arguments, folder, root, outputs):
    folder, rest = git_command(arguments, folder)
    if not rest or repository(folder) != root:
        return False
    command, *rest = rest
    if command in INDEPENDENT:
        return False
    if command == "rev-parse":
        return any("HEAD" in word for word in rest)
    if "--" in rest:
        paths = rest[rest.index("--") + 1:]
        if paths and not any(holds_output(path, outputs) for path in paths):
            return False
    named = [word for word in rest if not word.startswith("-")]
    return command not in NAMED_COMMIT or not named or any("HEAD" in word for word in named)


def main():
    program = Path(sys.argv[0])
    settings = json.loads((program.parent / "settings.json").read_bytes())
    real, arguments = settings["programs"][program.name], sys.argv[1:]
    if program.name == "git" and reads_tree(
            arguments, Path.cwd(), Path(settings["root"]), settings["outputs"]):
        with (program.parent / "tree-reads").open("a") as log:
            print(json.dumps(arguments), file=log)
    if program.name == "lake" and arguments[:1] in (["build"], ["exe"]) and (
            "NOCTIUM_LAKE_LOCKED" not in os.environ):
        handle = os.open(settings["lock"], os.O_RDWR | os.O_CREAT, 0o600)
        fcntl.flock(handle, fcntl.LOCK_EX)
        os.set_inheritable(handle, True)
        os.environ["NOCTIUM_LAKE_LOCKED"] = "1"
    if program.name == "lake" and (recorder := os.environ.get("NOCTIUM_PROOF_RECORDER")):
        if Path(recorder).parent == program.parent.parent and Path(recorder).suffix == ".dylib":
            os.environ["DYLD_INSERT_LIBRARIES"] = recorder
    os.execv(real, [real, *arguments])


if __name__ == "__main__":
    main()
