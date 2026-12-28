import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/release"))
import notices


class Notices(unittest.TestCase):
    def test_placeholder(self):
        with TemporaryDirectory() as work:
            folder = Path(work)
            (folder / "LICENSE").write_text("MIT License\nCopyright (c) <year> <copyright holders>")
            package = dict(id="x", name="x", version="1", license="MIT", authors=[],
                           source=None, manifest_path=str(folder / "Cargo.toml"))
            metadata = {"packages": [package], "resolve": {"root": "app", "nodes": [
                {"id": "app", "deps": [{"pkg": "x", "dep_kinds": [{"kind": None}]}]},
                {"id": "x", "deps": []}]}}
            self.assertIn("placeholder copyright for x 1", notices.crates(metadata, folder)[1])

    def test_missing_gmp_materials(self):
        with TemporaryDirectory() as work:
            toolchain = Path(work) / "toolchain"
            (toolchain / "lib").mkdir(parents=True)
            for name in ("LICENSE", "LICENSES", "lib/libgmp.a"):
                (toolchain / name).write_text(name)
            problems = notices.lean_problems(toolchain, "libuv project contributors")
            self.assertTrue(any("GMP" in problem for problem in problems), problems)


if __name__ == "__main__":
    unittest.main()
