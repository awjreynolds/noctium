"""Refuse an import or a name that reaches into the internal modules of another folder."""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from dataclasses import dataclass
import json
from pathlib import Path
import re

from code_rules.hits import Hit
from code_rules.lean_coupling import (
    COMMAND_WORDS,
    NAME,
    PART,
    REST,
    imports,
    module_name,
    opened_names,
    plain,
)
from code_rules.sources import ToolError

RULE = "internal-reach"
STALE = "stale-internal-user"
LISTED = "scripts/code_rules/internal-modules.json"
NAMES = re.compile(rf"(?<![{REST}.]){NAME}")
DECLARED = re.compile(
    rf"(?<![{REST}.])(?:(?P<space>namespace)|abbrev|axiom|builtin_initialize"
    rf"|class(?:\s+(?:inductive|abbrev))?|declare_syntax_cat|def|inductive|initialize|instance"
    rf"|opaque|register_builtin_option|register_option|register_simp_attr|structure|theorem)"
    rf"(?:\s*\(priority\s*:=[^)]*\))?\s+(?P<name>{NAME})"
    rf"|\(name\s*:=\s*(?P<named>{NAME})"
)
CLOSED = re.compile(rf"(?<![{REST}.])end\s+(?P<name>{NAME})")
EXPORT = re.compile(rf"(?<![{REST}.])export\s+(?P<names>{NAME}\s*\((?:\s*{NAME})*\s*\))")


@dataclass(frozen=True)
class Folder:
    """A folder of modules, the namespace that they share, its other users and its public modules."""

    module: str
    namespace: str
    users: frozenset[str]
    public: frozenset[str]

    @property
    def owner(self) -> tuple[str, ...]:
        """Return the parts of the namespace before Internal."""
        return tuple(self.namespace.split(".")[:-1])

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


def name_parts(name: str) -> list[str]:
    """Return the parts of a name without their quotes."""
    return [part.strip("«»") for part in re.findall(PART, name)]


def internal_names(code: str) -> Iterator[tuple[int, tuple[str, ...]]]:
    """Yield the offset of each name with a part Internal, and the parts before that one."""
    for found in NAMES.finditer(code):
        parts = name_parts(found[0])
        if "Internal" in parts:
            yield found.start(), tuple(parts[: parts.index("Internal")])


def declared_names(code: str) -> Iterator[tuple[int, list[str], bool]]:
    """Yield the offset and the parts of each declared name, and whether it is a namespace."""
    for found in DECLARED.finditer(code):
        group = "name" if found["name"] else "named"
        yield found.start(group), name_parts(found[group]), bool(found["space"])


def declares_internal(code: str) -> int:
    """Return the line of the first declaration in a namespace Internal, or 0."""
    for start, parts, space in declared_names(code):
        if "Internal" in (parts if space else parts[:-1]):
            return code.count("\n", 0, start) + 1
    return 0


def places(names: list[tuple[str, ...]], owners: set[tuple[str, ...]]) -> set[tuple[str, ...]]:
    """Return each owner of internal names, or part of its path, that the given names can enter.

    The scopes of a file are not followed. A name counts for the whole file, so a reference can
    only get more possible meanings from this, never fewer.
    """
    known = {owner[:length] for owner in owners for length in range(len(owner) + 1)}
    entered = {()}
    while more := {place + name for place in entered for name in names} & known - entered:
        entered |= more
    return entered


def meanings(
    prefix: tuple[str, ...], entered: set[tuple[str, ...]], listed: list[Folder]
) -> list[Folder]:
    """Return every folder whose internal namespace a name can mean.

    Without a namespace or an open that explains the name, each folder with that ending counts.
    """
    prefix = prefix[1:] if prefix[:1] == ("_root_",) else prefix
    found = [
        folder for folder in listed if any(place + prefix == folder.owner for place in entered)
    ]
    return found or [
        folder for folder in listed if folder.owner[len(folder.owner) - len(prefix) :] == prefix
    ]


def reaches(code: str, listed: list[Folder]) -> Iterator[tuple[int, str, list[Folder]]]:
    """Yield each internal name of a file with every folder that it can mean.

    A declaration and an end belong to the namespace around them, whatever the file opens.
    """
    owners = {folder.owner for folder in listed}
    declared = list(declared_names(code))
    spaces = [
        tuple(parts[:length])
        for _, parts, space in declared
        if space
        for length in range(1, len(parts) + 1)
    ]
    opened = [tuple(name_parts(name)) for _, name in opened_names(code, "open", "+", COMMAND_WORDS)]
    around, seen = places(spaces, owners), places([*spaces, *opened], owners)
    own = {start for start, _, _ in declared} | {end.start("name") for end in CLOSED.finditer(code)}
    for start, prefix in internal_names(code):
        text = "".join(f"{part}." for part in prefix) + "Internal"
        yield start, text, meanings(prefix, around if start in own else seen, listed)


def internal_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each reach into an internal folder from outside, and each listed user without one."""
    listed = folders(root)
    codes, reached = {}, {}
    for name in files:
        if name.endswith(".lean"):
            text = (root / name).read_text()
            codes[name] = plain(text) if "Internal" in text else ""
            reached[name] = []
    for name, line, target in imports(root, list(codes)):
        reached[name].append((line, target))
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
        for start, text, owners in reaches(code, listed):
            used.update((folder.module, module) for folder in owners)
            if not owners or not all(folder.admits(module) for folder in owners):
                yield Hit(RULE, name, code.count("\n", 0, start) + 1, text)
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
