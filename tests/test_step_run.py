"""Check the record of an evidence step that ran as a long check, and the line that ends the core comparison."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from evidence_overlap import commands

RUN = runpy.run_path(str(ROOT / "scripts/proofs/step-run.py"))
CORE = ROOT / "scripts/proofs/check-core-promises.py"
COMPILER = "c" * 64
STEP = "R6-core"


class Record(unittest.TestCase):
    """A small repository holds the files that a step compares its result with."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        for name in ("one.json", "two.json", "other.md"):
            (self.root / name).write_text("text\n")
        self.git("init", "-q")
        self.commit()
        replaced = {"ROOT": self.root, "COMPARED": {STEP: ("one.json", "two.json"), "R6-i0": ("two.json",)},
                    "Pins": lambda _: self.pins,
                    "compiler_digest": lambda: COMPILER}
        self.pins = SimpleNamespace(unfit=lambda step: [], state=lambda step: "a" * 64)
        known = patch.dict(RUN["check"].__globals__, replaced)
        known.start()
        self.addCleanup(known.stop)
        self.target = self.root / "record"
        RUN["record"](STEP, self.target)
        self.live = json.loads(self.target.read_text())

    def git(self, *arguments):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *arguments], cwd=self.root,
                       check=True, capture_output=True)

    def commit(self):
        self.git("add", "one.json", "two.json", "other.md")
        self.git("commit", "-qm", "state")

    def called(self, *arguments):
        with patch.object(sys, "argv", ["step-run.py", *arguments]), redirect_stdout(io.StringIO()) as output:
            RUN["main"]()
        return output.getvalue()

    def test_the_record_of_this_checkout_passes(self):
        RUN["check"](self.live, COMPILER)
        self.assertIn(f"PASS the record of {STEP} has the compiler and the 2 judged files",
                      self.called("try", STEP, str(self.target)))
        self.assertIn("PASS", self.called("write", str(self.target)))
        self.assertEqual(RUN["RECEIPTS"], {})

    def test_one_wrong_byte_in_each_compared_file_is_refused(self):
        for name in ("one.json", "two.json"):
            with self.subTest(name=name):
                (self.root / name).write_text("tezt\n")
                with self.assertRaisesRegex(SystemExit, rf"{STEP}\.files\.{name} has another text"):
                    RUN["check"](self.live, COMPILER)
                (self.root / name).write_text("text\n")

    def test_another_step_compiler_commit_or_list_is_refused(self):
        files = self.live["files"]
        for changed, reason in (({"step": "R1"}, "no suite records"), ({"step": None}, "no suite records"),
                                ({"step": "R6-i0"}, "another entry: one.json"), ({"pins": "a"}, "pins has another"), ({"compiler": "d" * 64}, "compiler has another"),
                                ({"commit": "short"}, "commit has another"), ({"files": {}}, "one.json is missing"),
                                ({"files": files | {"more": "0" * 64}}, "another entry: more"), ({"more": 1}, "another entry: more")):
            with self.subTest(changed=changed), self.assertRaisesRegex(SystemExit, reason):
                RUN["check"](self.live | changed, COMPILER)
        for value in ([], {}, None):
            with self.subTest(value=value), self.assertRaisesRegex(SystemExit, "no suite records"):
                RUN["check"](value, COMPILER)
        with self.assertRaisesRegex(SystemExit, f"the record is of {STEP}, not of R6-i0"):
            self.called("try", "R6-i0", str(self.target))

    def test_a_step_that_changed_a_tracked_file_gets_no_record(self):
        self.target.unlink()
        (self.root / "other.md").write_text("changed\n")
        with self.assertRaisesRegex(SystemExit, r"R6-core changed tracked files: \['other.md'\]"):
            RUN["record"](STEP, self.target)
        self.assertFalse(self.target.exists())

    def test_the_record_has_the_pins_of_its_checkout(self):
        self.assertEqual(self.live["pins"], "a" * 64)
        self.pins.state = lambda step: "b" * 64
        with self.assertRaisesRegex(SystemExit, f"other pins of {STEP} than this checkout"):
            self.called("try", STEP, str(self.target))

    def test_a_step_with_a_pin_that_does_not_fit_gets_no_record(self):
        self.target.unlink()
        self.pins.unfit = lambda step: ["one.json: a pin", "two.json: a pin"] if step == STEP else []
        with self.assertRaisesRegex(SystemExit, r"2 pins of R6-core do not fit their files. First: \['one.json: a pin'\]"):
            RUN["record"](STEP, self.target)
        self.assertFalse(self.target.exists())

    def test_an_unknown_call_names_the_right_ones(self):
        for arguments in ((), ("write",), ("try", str(self.target)), ("record", "R1", str(self.target)),
                          ("write", STEP, str(self.target))):
            with self.subTest(arguments=arguments), self.assertRaisesRegex(SystemExit, "step-run.py record STEP RECORD"):
                self.called(*arguments)


class Compared(unittest.TestCase):
    def test_the_scalar_review_records_its_own_part_and_each_signed_source(self):
        review = runpy.run_path(str(ROOT / "sdk/typescript/test/scalar_review.py"))
        source = review["FILES"]["source"]
        signed = json.loads((ROOT / source).read_text())["sourceSha256"]
        self.assertEqual(len(signed), 9)
        self.assertEqual(set(RUN["COMPARED"]["R6-i0"]), {source, *signed})

    def test_every_file_that_a_step_judges_is_recorded(self):
        compared = RUN["COMPARED"]
        core = {path.relative_to(ROOT).as_posix() for path in (ROOT / "docs/review/core").iterdir()}
        self.assertEqual(set(compared["R6-core"]), core - {"docs/review/core/README.md"})
        graph = json.loads((ROOT / "scripts/evidence-graph.json").read_text())
        self.assertEqual([graph[step]["outputs"] for step in ("R6-core", "R6-i0")], [[], []])

    def test_the_step_knows_the_last_line_of_the_core_comparison(self):
        body = commands((ROOT / "scripts/evidence-steps.sh").read_text())[STEP]
        pattern = re.search(r"measure '(.+?)' proof check-core-promises", body)[1]
        core = runpy.run_path(str(CORE))
        output = io.StringIO()
        with patch.dict(core["main"].__globals__, prepare=lambda project: None), redirect_stdout(output), \
                patch.object(core["subprocess"], "run"), patch.object(sys, "argv", [str(CORE)]):
            core["main"]()
        self.assertRegex(output.getvalue().splitlines()[-1], pattern)


if __name__ == "__main__":
    unittest.main()
