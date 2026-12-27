"""List the file types that the rules read, and refuse a file that no rule can read."""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path
import re

from code_rules.hits import Hit

PARSED = (
    *(".c", ".cc", ".cpp", ".h", ".hpp", ".html", ".js", ".jsx", ".kt", ".mjs", ".mts"),
    *(".py", ".rb", ".rs", ".sh", ".swift", ".ts", ".yml"),
)
CODE = (*PARSED, ".lean")
DATA = (".json", ".toml")
NOT_READ = (
    *(".bin", ".compact", ".hex", ".license", ".lock", ".md", ".modulemap", ".params", ".patch"),
    *(".pbxproj", ".png", ".sha256", ".state", ".svg", ".txt", ".verifier", ".xcscheme", ".zkir"),
)
NAMES_NOT_READ = {".gitattributes", ".gitignore", "CODEOWNERS", "LICENSE", "lean-toolchain"}
SWITCH_OFF = re.compile(r"^.*ast-grep[-]ignore.*$", re.MULTILINE)


class ToolError(Exception):
    """A tool that did not run to its end, so that its silence proves nothing."""


def refuse_unread(root: Path, files: list[str]) -> None:
    """Stop when a file has an unknown type, or is no UTF-8 text although a rule reads it."""
    unknown, broken = [], []
    for name in files:
        path = root / name
        if path.suffix in (*CODE, *DATA):
            try:
                path.read_bytes().decode()
            except UnicodeDecodeError as error:
                broken.append(f"{name}: no UTF-8 text at byte {error.start}")
        elif path.name not in NAMES_NOT_READ and path.suffix not in NOT_READ:
            unknown.append(f"{name}: no rule reads this type of file")
    if unknown:
        unknown.append("Write rules for it, or list it as not read in code_rules/sources.py.")
    if broken or unknown:
        raise ToolError("\n".join([*broken, *unknown]))


def switched_off_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each mark that switches off the ast-grep rules, because ast-grep does not."""
    for name in files:
        if name.endswith(CODE):
            text = (root / name).read_text()
            for found in SWITCH_OFF.finditer(text):
                line = text.count("\n", 0, found.start()) + 1
                yield Hit("suppressed-check", name, line, found[0])
