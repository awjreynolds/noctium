"""Refuse an import or a name that reaches into the internal modules of another folder."""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from dataclasses import dataclass
import json
from pathlib import Path
import re

from code_rules.hits import Hit
from code_rules.lean_coupling import NAME, PART, REST, imports, module_name, plain
from code_rules.sources import ToolError

RULE = "internal-reach"
STALE = "stale-internal-user"
LISTED = "scripts/code_rules/internal-modules.json"
NAMES = re.compile(rf"(?<![{REST}.]){NAME}")
DECLARED = re.compile(
    rf"(?<![{REST}.])(?:(?P<space>namespace)|abbrev|axiom|class|def|inductive|instance|opaque"
    rf"|structure|theorem)\s+(?P<name>{NAME})"
)
EXPORT = re.compile(rf"(?<![{REST}.])export\s+(?P<names>{NAME}\s*\((?:\s*{NAME})*\s*\))")


@dataclass(frozen=True)
class Folder:
    """A folder of modules, the namespace that they share, its other users and its public modules."""

    module: str
    namespace: str
    users: frozenset[str]
    public: frozenset[str]

    def holds(self, module: str) -> bool:
        """Say whether a module stands in the folder."""
        return module.startswith(f"{self.module}.")

    def hides(self, module: str) -> bool:
        """Say whether only the folder and its users may import a module."""
        return self.holds(module) and module not in self.public

    def admits(self, module: str) -> bool:
        """Say whether a module may use the internal modules."""
        return module == self.module or self.holds(module) or module in self.users


def folders(root: Path) -> list[Folder]:
    """Read the list of internal folders. Refuse a namespace that does not say Internal."""
    path = root / LISTED
    found = []
    for module, entry in (json.loads(path.read_text()) if path.is_file() else {}).items():
        if set(entry) - {"public"} != {"namespace", "users"} or not entry["namespace"].endswith(
            ".Internal"
        ):
            raise ToolError(
                f"{LISTED}: {module} needs users and a namespace that ends in .Internal"
            )
        lists = (frozenset(entry["users"]), frozenset(entry.get("public", ())))
        found.append(Folder(module, entry["namespace"], *lists))
    return found


def internal_names(code: str) -> Iterator[tuple[int, str]]:
    """Yield the offset of each name with a part Internal, and what stands before that part."""
    for found in NAMES.finditer(code):
        parts = [part.strip("«»") for part in re.findall(PART, found[0])]
        if "Internal" in parts:
            before = parts[: parts.index("Internal")]
            yield found.start(), "".join(f"{part}." for part in before if part != "_root_")


def declares_internal(code: str) -> int:
    """Return the line of the first declaration in a namespace Internal, or 0."""
    for found in DECLARED.finditer(code):
        parts = [part.strip("«»") for part in re.findall(PART, found["name"])]
        if "Internal" in (parts if found["space"] else parts[:-1]):
            return code.count("\n", 0, found.start("name")) + 1
    return 0


def names_folder(prefix: str, folder: Folder) -> bool:
    """Say whether a name that stands before Internal can mean the namespace of a folder."""
    owner = folder.namespace.removesuffix("Internal")
    return f".{owner}".endswith(f".{prefix}")


def internal_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each reach into an internal folder from outside, and each listed user without one."""
    listed = folders(root)
    codes, reached = {}, {}
    for name in files:
        if name.endswith(".lean"):
            text = (root / name).read_text()
            codes[name] = plain(text) if "Internal" in text else ""
            reached[name] = imports(name, text)
    used: set[tuple[str, str]] = set()
    for name, code in codes.items():
        module = module_name(name)
        for line, target in reached[name]:
            for folder in listed:
                if folder.hides(target):
                    used.add((folder.module, module))
                    if not folder.admits(module):
                        yield Hit(RULE, name, line, f"import {target}")
        for found in EXPORT.finditer(code):
            if any(internal_names(found["names"])):
                line = code.count("\n", 0, found.start()) + 1
                yield Hit(RULE, name, line, " ".join(found[0].split()))
        for start, prefix in internal_names(code):
            owners = [folder for folder in listed if names_folder(prefix, folder)]
            used.update((folder.module, module) for folder in owners)
            if not any(folder.admits(module) for folder in owners):
                yield Hit(RULE, name, code.count("\n", 0, start) + 1, f"{prefix}Internal")
    for folder in listed:
        if f"{folder.module.replace('.', '/')}.lean" not in codes:
            yield Hit(STALE, LISTED, 1, f"{folder.module} is no module")
        for module in sorted(folder.public):
            path = f"{module.replace('.', '/')}.lean"
            if not folder.holds(module) or path not in codes:
                yield Hit(STALE, LISTED, 1, f"{module} is no module of {folder.module}")
            elif line := declares_internal(codes[path]):
                yield Hit(RULE, path, line, "a public module declares an internal name")
        for user in sorted(folder.users):
            if (folder.module, user) not in used:
                yield Hit(STALE, LISTED, 1, f"{user} uses nothing internal of {folder.module}")


def widened(
    before: Mapping[str, Mapping[str, list[str]]],
    now: Mapping[str, Mapping[str, list[str]]],
    divided: set[str],
) -> list[str]:
    """Describe each folder that lost its entry or gained a user since the merge base.

    The first division of a folder may name its users. Later that list may only shrink.
    """
    problems = []
    for module in sorted(divided & before.keys()):
        if module not in now:
            problems.append(f"{LISTED}: {module} still has internal modules. Keep its entry.")
            continue
        problems += [
            f"{LISTED}: {user} is a new user of {module}. The list may only shrink."
            for user in sorted(set(now[module]["users"]) - set(before[module]["users"]))
        ]
    return problems
