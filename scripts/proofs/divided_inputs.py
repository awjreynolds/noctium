"""Refuse a list of pinned Lean files that names a divided file without all of its parts."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import lean_imports


def imported_parts(root, name):
    """Return the files in the folder of a Lean file that it imports, directly or not."""
    folder = name.removesuffix(".lean") + "/"
    if not (root / folder).is_dir():
        return set()
    waiting, found = {name}, set()
    while waiting:
        imports = lean_imports.read(root, sorted(waiting)).values()
        waiting = {module.replace(".", "/") + ".lean" for modules in imports for module in modules
                   if module.startswith("Noctium.")} - found
        found |= waiting
    return {source for source in found if source.startswith(folder)}


def check_parts(root, listed):
    """Refuse a list that leaves out a part of one of its divided files."""
    for name in sorted(listed):
        if name.startswith("Noctium/") and name.endswith(".lean"):
            if missing := sorted(imported_parts(root, name) - set(listed)):
                raise ValueError(f"{name} is divided. Its parts have no pin: {missing}")
