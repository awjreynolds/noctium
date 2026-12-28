"""Check that each part of a divided folder is described once and built with the library.

python3 -B tests/test_divided_folders.py
"""

from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import re
import runpy
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
imports = runpy.run_path(str(ROOT / "scripts/code_rules/lean_coupling.py"))["imports"]

LISTED = "scripts/code_rules/internal-modules.json"
NAMED = re.compile(r"`((?:\.\./)?(?:\w+/)*\w+\.lean)`")


def source(root: Path, module: str) -> Path:
    """Return the file of a module."""
    return root / f"{module.replace('.', '/')}.lean"


def reached(root: Path) -> set[str]:
    """Return every module that the library builds from its root file."""
    files = [str(path.relative_to(root)) for path in [*root.glob("Noctium/**/*.lean"), root / "Noctium.lean"]]
    edges = {name: [] for name in files}
    for name, _, module in imports(root, files):
        edges[name].append(module)
    found, waiting = {"Noctium"}, ["Noctium"]
    while waiting:
        for module in edges.get(str(source(root, waiting.pop()).relative_to(root)), []):
            if module.split(".")[0] == "Noctium" and module not in found:
                found.add(module)
                waiting.append(module)
    return found


def problems(root: Path) -> list[str]:
    """Name each part without a line in the README, each wrong line and each part left out."""
    built, listed, found = reached(root), json.loads((root / LISTED).read_text()), []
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
        modules = [str(path.relative_to(root))[:-5].replace("/", ".") for path in files]
        found += [f"{module} is not built" for module in sorted({folder, *modules} - built)]
    return found


class DividedFolders(unittest.TestCase):
    """The tree has no such fault, and each kind of fault is found."""

    def test_every_part_is_named_once_and_built(self):
        self.assertEqual(problems(ROOT), [])

    def test_each_fault_is_found(self):
        listed = {name: {} for name in ("Noctium.Core", "Noctium.Core.Deep", "Noctium.Later")}
        top, deep = "Noctium/Core/README.md", "Noctium/Core/Deep/README.md"
        tree = {
            LISTED: json.dumps(listed),
            "Noctium.lean": "import Noctium.Core\n",
            "Noctium/Core.lean": "import Noctium.Core.Row\nimport Noctium.Core.Deep\n",
            "Noctium/Core/Row.lean": "import Noctium.Core.Form.Byte\n",
            "Noctium/Core/Form/Byte.lean": "",
            "Noctium/Core/Deep.lean": "import Noctium.Core.Deep.Leaf\n",
            "Noctium/Core/Deep/Leaf.lean": "",
            top: "| `Row.lean`, `Deep.lean`, `Form/Byte.lean` |\n| `../Core.lean` |\n",
            deep: "| `Leaf.lean` |\n| `../Deep.lean` |\n",
        }
        self.assertEqual(self.found(tree), [])
        for name, old, new, expected in (
            (top, "`Row.lean`, ", "", ["Noctium.Core: Row.lean is named 0 times"]),
            (top, "`../Core.lean`", "", ["Noctium.Core: ../Core.lean is named 0 times"]),
            (top, "`Form/Byte.lean`", "", ["Noctium.Core: Form/Byte.lean is named 0 times"]),
            ("Noctium/Core/Row.lean", "import Noctium.Core.Form.Byte\n", "", ["Noctium.Core.Form.Byte is not built"]),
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
            (
                "Noctium/Core.lean",
                "import Noctium.Core.Row\n",
                "",
                ["Noctium.Core.Form.Byte is not built", "Noctium.Core.Row is not built"],
            ),
            (
                "Noctium/Core.lean",
                "import Noctium.Core.Row\nimport Noctium.Core.Deep\n",
                "import Noctium.Core.Deep\n/-\nimport Noctium.Core.Row\n-/\n",
                ["Noctium.Core.Form.Byte is not built", "Noctium.Core.Row is not built"],
            ),
            (
                "Noctium/Core/Deep.lean",
                "import Noctium.Core.Deep.Leaf\n",
                "",
                ["Noctium.Core.Deep.Leaf is not built"],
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
