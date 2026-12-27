"""Check that only the pinned Compact compiler and runtime are used."""

import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
TOOLS = runpy.run_path(str(ROOT / "scripts/compact_tools.py"))
SCOPE = TOOLS["pinned_tool"].__globals__
NATIVE = TOOLS["NATIVE"]
FINDER = NATIVE["find_pinned"].__globals__
COMPACT = "compact/0.38.0/compactc"


class CompactTools(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name).resolve()
        self.worktree, self.main = self.directory / "worktree", self.directory / "main"
        self.given = self.compiler(self.directory / "given/compactc")
        recipes = self.directory / "recipes.json"
        recipes.write_text(json.dumps({"external": {"COMPACTC": {
            "path": COMPACT, "sha256": NATIVE["sha256"](self.given.read_bytes()),
            "starts": {"file": "compactc.bin",
                       "sha256": {sys.platform: NATIVE["sha256"](b"compiler")}}}}}))
        for change in (patch.dict(NATIVE, RECIPES=recipes), patch.dict(FINDER, ROOT=self.worktree,
                                  DOWNLOADS=self.worktree / "build/native-220"),
                       patch.dict("os.environ", {"NOCTIUM_CHECKOUT": str(self.main)})):
            change.start()
            self.addCleanup(change.stop)
        for name in ("COMPACTC", "COMPACT_RUNTIME"):
            SCOPE["os"].environ.pop(name, None)

    def compiler(self, path, program=b"compiler"):
        path.parent.mkdir(parents=True)
        path.write_text("#!/bin/sh\necho 0.38.0\n")
        path.with_name("compactc.bin").write_bytes(program)
        return path

    def refused(self, message):
        self.assertRaisesRegex(TOOLS["ToolError"], message, TOOLS["pinned_tool"], "COMPACTC")

    def test_a_missing_tool_is_refused_with_the_install_command(self):
        self.refused(r"no pinned COMPACTC in build/native-220\. "
                     r"Run python3 scripts/compact_tools\.py --install")

    def test_a_worktree_uses_its_own_copy_before_the_main_checkout(self):
        main = self.compiler(self.main / "build/native-220" / COMPACT)
        self.assertEqual(TOOLS["pinned_tool"]("COMPACTC"), main)
        own = self.compiler(self.worktree / "build/native-220" / COMPACT)
        self.assertEqual(TOOLS["pinned_tool"]("COMPACTC"), own)

    def test_a_named_copy_must_exist_and_be_the_pinned_one(self):
        self.compiler(self.main / "build/native-220" / COMPACT)
        with patch.dict("os.environ", COMPACTC=str(self.given)):
            self.assertEqual(TOOLS["pinned_tool"]("COMPACTC"), self.given)
            self.given.write_text("#!/bin/sh\necho 0.36.1\n")
            self.refused("given/compactc is missing or is not the pinned COMPACTC")
        with patch.dict("os.environ", COMPACTC=str(self.directory / "none")):
            self.refused("none is missing or is not the pinned COMPACTC")

    def test_the_program_that_the_compiler_starts_must_be_the_pinned_one(self):
        self.compiler(self.main / "build/native-220" / COMPACT, b"another")
        self.refused("no pinned COMPACTC")
        self.given.with_name("compactc.bin").write_bytes(b"another")
        with patch.dict("os.environ", COMPACTC=str(self.given)):
            self.refused("is not the pinned COMPACTC")

    def test_the_pinned_paths_name_the_listed_releases(self):
        release = TOOLS["PUBLISHED"]["RELEASES"]["compactc"]
        external = json.loads((ROOT / "docs/compatibility/native-220-recipes.json")
                              .read_text())["external"]
        self.assertEqual(external["COMPACTC"]["path"], f"compact/{release['version']}/compactc")
        lock = json.loads((ROOT / "scripts/compact-reference/package-lock.json").read_text())
        for name, package in release["npm"].items():
            self.assertTrue(external["COMPACT_RUNTIME"]["path"].endswith(name))
            locked = lock["packages"][f"node_modules/{name}"]
            self.assertEqual({key: locked[key] for key in package}, package)


if __name__ == "__main__":
    unittest.main()
