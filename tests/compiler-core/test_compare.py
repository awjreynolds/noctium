import json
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

    def test_every_artifact(self):
        baseline = json.loads(script["BASELINE"].read_text())
        self.assertEqual(len(baseline), 267)
        self.assertEqual({name.split(".lean/")[0] + ".lean" for name in baseline}, set(script["SOURCES"]))
        for name, digest in baseline.items():
            missing = baseline.copy()
            del missing[name]
            for kind, actual in [
                ("changed", {**baseline, name: ("0" if digest[0] != "0" else "1") + digest[1:]}),
                ("missing", missing),
                ("extra", {**baseline, name + ".extra": digest}),
            ]:
                with self.subTest(name=name, kind=kind):
                    with self.assertRaises(SystemExit) as failure:
                        compare(baseline, actual)
                    path = name + ".extra" if kind == "extra" else name
                    self.assertEqual(str(failure.exception), f"{kind} {path}\nFAIL 1 differences")

    def test_incomplete_baseline(self):
        with self.assertRaisesRegex(SystemExit, "expected 267 files, found 0"):
            compare({}, {})


if __name__ == "__main__":
    unittest.main()
