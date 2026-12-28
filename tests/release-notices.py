import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/release"))
import notices


class Notices(unittest.TestCase):
    def test_link_maps(self):
        with TemporaryDirectory() as work:
            folder = Path(work)
            found = [notices.Crate(name, "1", "MIT", "", "", "", ()) for name in
                     sorted(notices.INCOMPLETE | {"other"})]
            programs = ["replay", "bundle", "client"]
            listing = ("# Object files:\n[ 1] libnoctium_runtime-a.rlib(x.o)\n"
                       "# Sections:\n# Symbols:\n0x1 0x2 [ 1] _main\n")
            for name in programs:
                (folder / f"{name}.map").write_text(listing)

            def shipped():
                return {crate.name for crate in notices.shipped_crates(found, programs, folder)}

            self.assertEqual(shipped(), {"other"})
            for name in notices.INCOMPLETE:
                stem = name.replace("-", "_")
                (folder / "client.map").write_text(f"[ 2] lib{stem}-abc.rlib(x.o)\n" + listing)
                self.assertIn(name, shipped())
                (folder / "client.map").write_text(listing + f"0x3 0x4 [ 1] _{stem}Fn\n")
                self.assertIn(name, shipped())
            (folder / "client.map").write_text("truncated")
            self.assertEqual(shipped(), notices.INCOMPLETE | {"other"})
            (folder / "client.map").unlink()
            self.assertEqual(shipped(), notices.INCOMPLETE | {"other"})
            self.assertEqual(len(notices.public_problems(found)), 6)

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
