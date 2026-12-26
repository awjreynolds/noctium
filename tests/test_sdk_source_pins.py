"""Check the comparison of all source pins that the SDK replay makes before its builds."""
import hashlib
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-source-pins.py"))
FIRST = '''import runpy
from pathlib import Path
SHARED = runpy.run_path(str(Path(__file__).with_name("shared.py")))
SUPPORT = {"proofs/A.lean": "%s", "bindings/typescript/a.ts": "%s"}
PROFILES = {"one": {"SOURCE": "proofs/B.lean", "SOURCE_SHA256": "%s"}}
'''
SHARED = 'RETAINED, REPORT = "docs/report.json", "%s"\n'
SECOND = 'INPUTS = {"proofs/A.lean": "%s"}\n'


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


class SourcePins(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for folder in ("scripts/proofs", "proofs", "docs"):
            (self.root / folder).mkdir(parents=True)
        right = {"proofs/A.lean": "a", "proofs/B.lean": "b", "docs/report.json": "{}"}
        for name, text in right.items():
            (self.root / name).write_text(text)
        a, b, report = map(digest, right.values())
        self.write("replay-sdk-scalar.sh", "python3 scripts/proofs/check-first.py\nbash scripts/proofs/step.sh\n")
        self.write("step.sh", "python3 scripts/proofs/check-second.py\n")
        self.write("check-first.py", FIRST % (a, "0" * 64, b))
        self.write("shared.py", SHARED % report)
        self.write("check-second.py", SECOND % a)

    def write(self, name, text):
        (self.root / "scripts/proofs" / name).write_text(text)

    def wrong(self):
        return CHECK["wrong"](self.root, CHECK["checkers"](self.root))

    def test_right_pins_are_counted_and_artifact_digests_are_not(self):
        self.assertEqual(self.wrong(), ([], 4))

    def test_every_wrong_pin_is_named_at_once_with_its_program(self):
        (self.root / "proofs/A.lean").write_text("changed")
        (self.root / "proofs/B.lean").unlink()
        (self.root / "docs/report.json").write_text("changed")
        lines, count = self.wrong()
        self.assertEqual([line.split(" pins ")[0] for line in lines], [
            "docs/report.json: shared.py", "proofs/A.lean: check-first.py", "proofs/A.lean: check-second.py",
            "proofs/B.lean: check-first.py"])
        self.assertTrue(lines[-1].endswith("the file is missing"))
        self.assertIn(digest("changed"), lines[0])
        self.assertEqual(count, 4)

    def test_a_wrong_pin_is_an_error(self):
        main = CHECK["main"]
        with patch.dict(main.__globals__, ROOT=self.root):
            main()
            (self.root / "proofs/A.lean").write_text("changed")
            with self.assertRaisesRegex(SystemExit, "(?s)proofs/A.lean: check-first.py.*2 wrong source pins"):
                main()

    def test_the_replay_names_the_checkers_and_their_tables(self):
        names = CHECK["checkers"](ROOT)
        self.assertLessEqual({f"scripts/proofs/check-sdk-{name}.py" for name in (
            "scalar-body", "deployment-corpus", "operation-registry", "rewrite-modes")}, set(names))
        checker = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-body.py"))
        folders = {path.name for path in ROOT.iterdir() if path.is_dir()}
        found = {(path, pin) for _, path, pin in CHECK["pins"](checker, folders, set())}
        self.assertLessEqual({*checker["SUPPORT"].items(), (checker["SOURCE"], checker["SOURCE_SHA256"]),
                              (checker["RETAINED"], checker["REPORT"])}, found)


if __name__ == "__main__":
    unittest.main()
