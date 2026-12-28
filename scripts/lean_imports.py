"""Read the imports of Lean files with Lean's own parser."""

from collections.abc import Iterable
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


class UnreadImports(ValueError):
    """Lean could not read the header of a file."""


def read(root: Path, files: Iterable[str]) -> dict[str, tuple[str, ...]]:
    """Map each file, given relative to root, to the modules that it imports, in order.

    The implicit import of Init is left out. A header that Lean refuses raises UnreadImports.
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
    return found


def local_source(source: str, module: str, files: set[str]) -> str | None:
    path = module.replace(".", "/") + ".lean"
    for candidate in (path, "tests/" + path, str(Path(source).parent / path)):
        if candidate in files:
            return candidate
    return None
