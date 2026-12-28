import json
from pathlib import Path
import runpy
import subprocess
import sys
from unittest.mock import patch
import tempfile
import unittest


script = runpy.run_path(str(Path(__file__).resolve().parents[2] / "scripts/compare-compiler.py"))
compare = script["compare"]
digests = script["digests"]


class Comparison(unittest.TestCase):
    def test_compile_failures_and_differences(self):
        def run(args, **kwargs):
            if args[0] == "lean":
                return subprocess.CompletedProcess(args, 0)
            source, output = args[2], args[-1]
            if source != "C.lean":
                return subprocess.CompletedProcess(args, 1, "", f"error in {source}")
            output.mkdir(parents=True)
            for index in range(267):
                (output / f"{index}.zkir").write_bytes(b"changed")
            return subprocess.CompletedProcess(args, 0, "", "")

        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch)
            baseline = root / "baseline.json"
            baseline.write_text(json.dumps({"C.lean/0.zkir": "before"}))
            record = root / "record.json"
            record.write_text("preserve")
            main = script["main"]
            with patch.dict(main.__globals__, ROOT=root, SOURCES=["A.lean", "B.lean", "C.lean"]), \
                    patch("os.chdir"), patch("subprocess.check_output", return_value=""), \
                    patch("subprocess.run", side_effect=run):
                for option, path in [("--against", baseline), ("--record", record)]:
                    with self.subTest(option=option), patch.object(sys, "argv", ["compare", option, str(path)]):
                        with self.assertRaises(SystemExit) as failure:
                            main()
                        report = str(failure.exception)
                        self.assertIn("A.lean failed", report)
                        self.assertIn("B.lean failed", report)
                        if option == "--against":
                            self.assertIn("changed C.lean/0.zkir", report)
                            self.assertIn("extra C.lean/266.zkir", report)
                        self.assertEqual(record.read_text(), "preserve")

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
