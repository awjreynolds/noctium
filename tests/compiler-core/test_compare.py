from pathlib import Path
import runpy
import tempfile
import unittest


script = runpy.run_path(str(Path(__file__).resolve().parents[2] / "scripts/compare-compiler.py"))
compare = script["compare"]
digests = script["digests"]


class Comparison(unittest.TestCase):
    def test_all_differences(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            first = root / "A.lean" / "same.zkir"
            second = root / "B.lean" / "same.zkir"
            for path in (first, second):
                path.parent.mkdir()
                path.write_bytes(b"123\n")
            expected = digests(root)
            first.write_bytes(b"124\n")
            with self.assertRaisesRegex(SystemExit, r"^changed A.lean/same.zkir\nFAIL 1 differences$"):
                compare(expected, digests(root))
            first.write_bytes(b"123\n")
            second.unlink()
            with self.assertRaisesRegex(SystemExit, r"^missing B.lean/same.zkir\nFAIL 1 differences$"):
                compare(expected, digests(root))
            first.write_bytes(b"123")
            (root / "stray.zkir").touch()
            with self.assertRaises(SystemExit) as result:
                compare(expected, digests(root))
            self.assertEqual(str(result.exception).splitlines(), [
                "changed A.lean/same.zkir", "missing B.lean/same.zkir",
                "extra stray.zkir", "FAIL 3 differences",
            ])

    def test_incomplete_baseline(self):
        with self.assertRaisesRegex(SystemExit, "expected 267 files, found 0"):
            compare({}, {})


if __name__ == "__main__":
    unittest.main()
