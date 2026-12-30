"""Read the imports of Lean files with Lean's own parser."""

from collections.abc import Iterable
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
WORD = re.compile(r"(?:«[^»\n]*»|(?!--|/-)[^\s«»])+")
SETTINGS = ("lakefile.lean", "lake-manifest.json", "lean-toolchain")
MODIFIERS = {"module", "prelude", "public", "private", "meta"}


class UnreadImports(ValueError):
    """Lean could not read the header of a file."""


def words(text: str) -> Iterable[str]:
    """Yield the words of a Lean source without its comments, up to the first word it cannot split."""
    position = 0
    while position < len(text):
        if text[position].isspace():
            position += 1
        elif text.startswith("--", position):
            position = (text.find("\n", position) + 1) or len(text)
        elif text.startswith("/-", position):
            depth, position = 1, position + 2
            while depth and (edge := re.compile(r"/-|-/").search(text, position)):
                depth, position = depth + (1 if edge[0] == "/-" else -1), edge.end()
            if depth:
                return
        elif word := WORD.match(text, position):
            yield word[0]
            position = word.end()
        else:
            return


def header(text: str) -> tuple[str, ...]:
    """Return every module that the header of a Lean source names, whatever white space it uses."""
    found = []
    source = iter(words(text))
    for word in source:
        if word in MODIFIERS:
            continue
        if word != "import":
            break
        module = next(source, "")
        found.append(next(source, "") if module == "all" else module)
    names = (module.replace("«", "").replace("»", "") for module in found)
    return tuple(dict.fromkeys(module for module in names if module != "Init"))


def read(root: Path, files: Iterable[str]) -> dict[str, tuple[str, ...]]:
    """Map each file, given relative to root, to the modules that it imports, in order.

    The implicit import of Init is left out. A header that Lean refuses or reads only in part
    raises UnreadImports. Lean stops at a tab, for example, and reports no error.
    """
    names = list(files)
    if not names:
        return {}
    run = subprocess.run(["lean", "--deps-json", "--stdin"], cwd=ROOT, capture_output=True,
                         input="".join(f"{root / name}\n" for name in names), text=True)
    if run.returncode:
        raise UnreadImports(f"Lean gave no imports, exit code {run.returncode}\n{run.stderr}")
    answers = json.loads(run.stdout)["imports"]
    if len(answers) != len(names):
        raise UnreadImports(f"Lean answered for {len(answers)} of {len(names)} files")
    if problems := [problem for answer in answers for problem in answer["errors"]]:
        raise UnreadImports("\n".join(problems))
    found = {}
    for name, answer in zip(names, answers, strict=True):
        modules = (row["module"].replace("«", "").replace("»", "")
                   for row in answer["result"]["imports"])
        found[name] = tuple(dict.fromkeys(module for module in modules if module != "Init"))
        if found[name] != (named := header((root / name).read_text())):
            raise UnreadImports(f"{name}: Lean read {len(found[name])} of {len(named)} imports. "
                                "Use spaces and no tab in the header.")
    return found


def below(root: Path, source: str) -> list[str]:
    """Name a Lean file and every file here that it imports, directly or through others."""
    found, waiting = set(), [source]
    while waiting:
        name = waiting.pop()
        if name in found or not (root / name).is_file():
            continue
        found.add(name)
        waiting += [module.replace(".", "/") + ".lean" for module in header((root / name).read_text())]
    return sorted(found)


def local_source(source: str, module: str, files: set[str]) -> str | None:
    path = module.replace(".", "/") + ".lean"
    for candidate in (path, "tests/" + path, str(Path(source).parent / path)):
        if candidate in files:
            return candidate
    return None
