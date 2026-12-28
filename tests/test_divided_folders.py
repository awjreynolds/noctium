"""Check that each part of a divided folder is described once.

python3 -B tests/test_divided_folders.py
"""

from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import re
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
LISTED = "scripts/code_rules/internal-modules.json"
NAMED = re.compile(r"`((?:\.\./)?(?:\w+/)*\w+\.lean)`")


def source(root: Path, module: str) -> Path:
    """Return the file of a module."""
    return root / f"{module.replace('.', '/')}.lean"


def problems(root: Path) -> list[str]:
    """Name each part without a line in the README and each wrong line."""
    listed, found = json.loads((root / LISTED).read_text()), []
    for folder in listed:
        place = source(root, folder).with_suffix("")
        if not place.is_dir():
            continue
        named = Counter(NAMED.findall((place / "README.md").read_text()))
        inner = [source(root, other).with_suffix("") for other in listed if other.startswith(f"{folder}.")]
        files = [path for path in place.rglob("*.lean") if not set(path.parents) & set(inner)]
        parts = {str(path.relative_to(place)) for path in files} | {f"../{place.name}.lean"}
        found += [
            f"{folder}: {name} is named {named[name]} times"
            for name in sorted(parts)
            if named[name] != 1
        ]
        found += [f"{folder}: {name} is no part" for name in sorted(named.keys() - parts)]
    return found


class DividedFolders(unittest.TestCase):
    """The tree has no such fault, and each kind of fault is found."""

    def test_every_part_is_named_once(self):
        self.assertEqual(problems(ROOT), [])

    def test_each_fault_is_found(self):
        listed = {name: {} for name in ("Noctium.Core", "Noctium.Core.Deep", "Noctium.Later")}
        top, deep = "Noctium/Core/README.md", "Noctium/Core/Deep/README.md"
        tree = {
            LISTED: json.dumps(listed),
            "Noctium/Core.lean": "",
            "Noctium/Core/Row.lean": "",
            "Noctium/Core/Form/Byte.lean": "",
            "Noctium/Core/Deep.lean": "",
            "Noctium/Core/Deep/Leaf.lean": "",
            top: "| `Row.lean`, `Deep.lean`, `Form/Byte.lean` |\n| `../Core.lean` |\n",
            deep: "| `Leaf.lean` |\n| `../Deep.lean` |\n",
        }
        self.assertEqual(self.found(tree), [])
        for name, old, new, expected in (
            (top, "`Row.lean`, ", "", ["Noctium.Core: Row.lean is named 0 times"]),
            (top, "`../Core.lean`", "", ["Noctium.Core: ../Core.lean is named 0 times"]),
            (top, "`Form/Byte.lean`", "", ["Noctium.Core: Form/Byte.lean is named 0 times"]),
            (
                top,
                "`Row.lean`",
                "`Row.lean` `Row.lean`",
                ["Noctium.Core: Row.lean is named 2 times"],
            ),
            (
                deep,
                "`Leaf.lean`",
                "`Leaf.lean` `Gone.lean`",
                ["Noctium.Core.Deep: Gone.lean is no part"],
            ),
        ):
            with self.subTest(expected):
                self.assertEqual(self.found({**tree, name: tree[name].replace(old, new)}), expected)

    def found(self, tree: dict[str, str]) -> list[str]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in tree.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text)
            return problems(root)


if __name__ == "__main__":
    unittest.main()
