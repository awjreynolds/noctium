"""Find Cargo features that no crate has and Cargo commands that name no Rust version."""

from __future__ import annotations

from collections.abc import Iterator
from pathlib import Path
import re
import tomllib

from code_rules.hits import Hit

PLACES = (".github/", "scripts/", "sdk/", "runtime/")
COMMANDS = (".yml", ".yaml", ".sh", ".py", ".js", ".mjs", ".ts", ".kts", ".swift")
NAMES = r"(\w[\w/-]*(?:,\w[\w/-]*)*)"
OPTION = re.compile(rf"""--features(?:["'],\s*["']|[=\s]\s*["']?){NAMES}""")
VALUE = re.compile(rf"""\bfeatures\s*=\s*["']{NAMES}["']""", re.IGNORECASE)
SHELL_VALUE = re.compile(rf"^\s*features={NAMES}", re.IGNORECASE | re.MULTILINE)
BARE_CARGO = re.compile(r"(?<![\w./~-])cargo[ \t]+(?:build|check|install|run|rustc|test)\b")
OTHER_CRATE = re.compile(r"--package\b.*--features")


def crate_features(root: Path, files: list[str]) -> set[str]:
    """Return the features and optional dependencies of every crate."""
    found = {"default"}
    for name in files:
        if Path(name).name == "Cargo.toml":
            manifest = tomllib.loads((root / name).read_text())
            found |= manifest.get("features", {}).keys()
            for crate, wanted in manifest.get("dependencies", {}).items():
                if isinstance(wanted, dict) and wanted.get("optional"):
                    found.add(crate)
    return found


def named_features(name: str, text: str) -> Iterator[tuple[int, str]]:
    """Yield the line and the names of each feature list that a file gives to Cargo."""
    lines = text.splitlines()
    for form in (OPTION, VALUE, SHELL_VALUE) if name.endswith(".sh") else (OPTION, VALUE):
        for found in form.finditer(text):
            line = text.count("\n", 0, found.start(1)) + 1
            if not OTHER_CRATE.search(lines[line - 1]):
                yield line, found[1]


def feature_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each feature that a workflow or a script passes and no crate has."""
    known = crate_features(root, files)
    for name in files:
        if name == "runtime/Cargo.toml":
            text = (root / name).read_text()
            dependencies = tomllib.loads(text).get("dependencies", {})
            if "scale-value" in dependencies:
                spec = dependencies["scale-value"]
                if not isinstance(spec, dict) or spec.get("default-features") is not False or spec.get("features"):
                    line = text[:text.rindex("scale-value")].count("\n") + 1
                    yield Hit("scale-parser", name, line, "scale-value")
        if name == "runtime/Cargo.lock":
            text = (root / name).read_text()
            if any(package["name"] == "base58" for package in tomllib.loads(text)["package"]):
                yield Hit("scale-parser", name, text[:text.index("base58")].count("\n") + 1, "base58")
        if name.startswith(PLACES) and name.endswith(COMMANDS):
            for line, names in named_features(name, (root / name).read_text()):
                for feature in sorted(set(names.split(",")) - known):
                    yield Hit("unknown-feature", name, line, f"--features {feature}")


def toolchain_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each workflow or release command that leaves the Rust version to the machine."""
    for name in files:
        if name.startswith((".github/", "scripts/release/")) and name.endswith((".yml", ".yaml", ".sh")):
            text = (root / name).read_text()
            for found in BARE_CARGO.finditer(text):
                yield Hit("unpinned-rust", name, text.count("\n", 0, found.start()) + 1, found[0])
