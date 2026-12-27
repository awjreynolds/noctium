"""Find theorems that assume a reader accepts compiler output without a check on fresh output.

A theorem about emitted bytes often assumes that a decoder or a comparison accepts them. When the
compiler changes its output and the reader refuses it, the theorem still holds and says nothing.
ReaderAssumptions.lean lists the readers that each theorem assumes, also inside a definition or a
structure, and the readers that each checker runs. A theorem counts when a document or a record
names it.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess

ANALYSIS = "scripts/proofs/ReaderAssumptions.lean"
FOLDERS = ("docs", "profiles", "tests")
NAME = re.compile(r"[A-Za-z_][\w'?!]*(?:\.[\w'?!]+)*")
THEOREM = re.compile(r"^(?:@\[[^\]]*\] )?(?:protected )?(?:theorem|lemma) ([^\s:({\[]+)", re.MULTILINE)
SHARED = ("Noctium.Verification.", "Noctium.Backend.", "Noctium.Witness.")
PRIVATE = re.compile(r"^_private\..*?\.0\.")
NAMESPACE = re.compile(r"^namespace (\S+)", re.MULTILINE)


def named_words(root: Path) -> set[str]:
    """Every name in the documents and records that can cite a theorem."""
    files = [path for folder in FOLDERS for path in (root / folder).rglob("*")
             if path.suffix in (".json", ".md") and "node_modules" not in path.parts]
    return {word for path in [*files, root / "README.md"]
            for word in NAME.findall(path.read_text(errors="replace"))
            if "." in word or "_" in word}


def named_sources(root: Path, sources: list[str], words: set[str]) -> set[str]:
    """The proof files that can hold a cited theorem."""
    found = set()
    for source in sources:
        text = (root / source).read_text()
        spaces = {part for name in NAMESPACE.findall(text) for part in (name, name.split(".")[-1])}
        names = {name.split(".")[-1] for name in THEOREM.findall(text)}
        if any(name in words and "_" in name or
               any(f"{space}.{name}" in words for space in spaces) for name in names):
            found.add(source)
    return found


def analyse(lean: list[str], root: Path, *arguments: str) -> list[tuple[str, str, set[str]]]:
    """Return the name, the module and the readers of each row of the Lean analysis."""
    result = subprocess.run([*lean, "--run", ANALYSIS, *arguments], cwd=root, capture_output=True,
                            text=True, check=False)
    if result.returncode:
        raise RuntimeError(f"{ANALYSIS} failed: {(result.stdout + result.stderr)[-2000:]}")
    rows = [line.split("\t") for line in result.stdout.splitlines()]
    return [(name, module, set(readers)) for name, module, *readers in rows]


def driver_readers(lean: list[str], root: Path, modules: list[str],
                   workers: int) -> dict[str, set[str]]:
    """Map each checker module to the readers that it runs, in processes of six modules."""
    groups = [modules[start:start + 6] for start in range(0, len(modules), 6)]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        rows = pool.map(lambda group: analyse(lean, root, "drivers", *group), groups)
        return {module: readers for group in rows for _, module, readers in group}


def cited_theorems(lean: list[str], root: Path, sources: set[str], words: set[str],
                   scratch: Path) -> list[tuple[str, str, set[str]]]:
    """Return the cited theorems of these files with the readers that each one assumes.

    Two example contracts can define the same name. Such files need separate environments.
    """
    word_file, module_file = scratch / "cited-words", scratch / "cited-modules"
    word_file.write_text("\n".join(sorted(words)) + "\n")
    found, pending = {}, [sorted(sources)]
    while pending:
        group = pending.pop()
        module_file.write_text("".join(f"{source[:-5].replace('/', '.')}\n" for source in group))
        try:
            rows = analyse(lean, root, "theorems", str(word_file), str(module_file))
        except RuntimeError as error:
            if "environment already contains" not in str(error) or len(group) < 2:
                raise
            half = len(group) // 2
            pending += [group[:half], group[half:]]
            continue
        found.update((name, (name, module, readers)) for name, module, readers in rows)
    return list(found.values())


def checker_modules(root: Path, driver: str, imported: set[str]) -> set[str]:
    """The build graph omits prebuilt Noctium modules. Count explicit library imports too."""
    direct = re.findall(r"^import (Noctium\.[\w.]+)\s*$", (root / driver).read_text(), re.MULTILINE)
    return {source[:-5].replace("/", ".") for source in imported} | set(direct)


def is_shared(reader: str) -> bool:
    """Tell a reader of any contract from one written for a single contract in proofs/."""
    return PRIVATE.sub("", reader).startswith(SHARED)


def unsupported(theorems: list[tuple[str, str, set[str]]],
                checkers: list[tuple[set[str], set[str]]]) -> list[str]:
    """Name each assumption that no checker tests.

    A checker is the set of modules that it imports and the set of readers that it runs. For a
    shared reader it must import the theorem's module, else it can test another contract.
    """
    return sorted(f"{name}: no checker shows that {reader} accepts fresh compiler output"
                  for name, module, readers in theorems for reader in readers
                  if not any(reader in run and (module in modules or not is_shared(reader)) for modules, run in checkers))


def add_unknown_field(directory: Path) -> None:
    """Add one field to each compiled ledger plan."""
    for path in directory.rglob("*.impact.json"):
        path.write_text(json.dumps(json.loads(path.read_text()) | {"unknownField": None}))


def change_entrypoint(path: Path) -> None:
    """Change the entrypoint without changing the serialization of any other field."""
    text = path.read_text()
    plan = json.loads(text)
    name = plan["entrypoint"]
    replacement = name + "_changed"
    changed = text.replace(f'"entrypoint":"{name}"', f'"entrypoint":"{replacement}"', 1)
    if json.loads(changed) != plan | {"entrypoint": replacement}:
        raise ValueError(f"failed to change the entrypoint in {path}")
    path.write_text(changed)
