"""Check how a record names the commit of its run, and how a new record is compared with the current one."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
RUN = runpy.run_path(str(ROOT / "scripts/run_identity.py"))
ELABORATION = runpy.run_path(str(ROOT / "scripts/proofs/check-foundation-elaboration.py"))
CORPUS = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-deployment-corpus.py"))
OLD, NEW = "1" * 40, "2" * 40
REPORT = {"status": "checked", "count": 1, "axioms": {"proof": ["propext"]}}


class CommittedHead(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.git("init", "-q")
        self.write("scripts/a.py", "a")
        self.write("docs/record.json", "{}")
        self.commit()
        self.enterContext(patch.dict(RUN["main"].__globals__, ROOT=self.root))

    def git(self, *arguments):
        return subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@example.invalid",
                               "-c", "commit.gpgsign=false", *arguments],
                              cwd=self.root, check=True, capture_output=True, text=True).stdout.strip()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "change")

    def test_only_a_clean_checkout_has_a_commit(self):
        head = RUN["committed_head"]
        self.assertEqual(head(self.root), self.git("rev-parse", "HEAD"))
        self.write("docs/record.json", "[]")
        self.write("docs/new.json", "[]")
        self.assertEqual(head(self.root), self.git("rev-parse", "HEAD"))
        for name in ("scripts/a.py", "tests/new.py"):
            with self.subTest(name=name):
                self.write(name, "changed")
                with self.assertRaisesRegex(ValueError, f"(?s)^uncommitted source changes.*{name}"):
                    head(self.root)
                self.commit()
                self.assertEqual(head(self.root), self.git("rev-parse", "HEAD"))

    def test_the_command_prints_the_commit(self):
        with redirect_stdout(io.StringIO()) as printed:
            RUN["main"](["--commit"])
        self.assertEqual(printed.getvalue(), self.git("rev-parse", "HEAD") + "\n")
        self.write("scripts/a.py", "changed")
        with self.assertRaisesRegex(ValueError, "uncommitted"):
            RUN["main"](["--commit"])
        for arguments in ([], ["--other"], ["--commit", "a"], ["--repeated", "a"]):
            with self.subTest(arguments=arguments), \
                    self.assertRaisesRegex(SystemExit, "print the commit, or refuse"):
                RUN["main"](arguments)


class Repeated(unittest.TestCase):
    def setUp(self):
        self.work = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.new, self.current = self.work / "new.json", self.work / "current.json"
        self.current.write_text(json.dumps({**REPORT, "commit": OLD}))

    def compare(self, report):
        self.new.write_bytes(RUN["render"](report))
        RUN["main"](["--repeated", str(self.new), str(self.current)])

    def test_only_the_commit_may_differ(self):
        self.compare({**REPORT, "commit": NEW})
        for key, value in (("status", "other"), ("count", 2), ("count", True), ("axioms", {}), ("extra", None)):
            with self.subTest(key=key, value=value), self.assertRaisesRegex(ValueError, f"another {key} "):
                self.compare({**REPORT, "commit": NEW, key: value})
        with self.assertRaisesRegex(ValueError, "another status "):
            self.compare({"count": 1, "axioms": REPORT["axioms"], "commit": NEW})

    def test_a_new_record_needs_a_well_formed_commit(self):
        for commit in (None, 1, "", "uncommitted", "1" * 39, "1" * 41, "A" * 40, NEW + "\n"):
            with self.subTest(commit=commit), self.assertRaisesRegex(ValueError, "^no commit"):
                self.compare({**REPORT, "commit": commit})
        with self.assertRaisesRegex(ValueError, "^no commit"):
            self.compare(REPORT)

    def test_a_current_record_without_a_commit_must_be_made_again(self):
        self.current.write_text(json.dumps(REPORT))
        with self.assertRaisesRegex(ValueError, "another commit "):
            self.compare({**REPORT, "commit": NEW})

    def test_other_bytes_and_links_are_refused(self):
        self.new.write_text(json.dumps({**REPORT, "commit": NEW}))
        with self.assertRaisesRegex(ValueError, "^unexpected bytes"):
            RUN["repeated"](self.new, self.current)
        self.new.unlink()
        self.new.symlink_to(self.current)
        with self.assertRaisesRegex(ValueError, "^expected regular"):
            RUN["repeated"](self.new, self.current)


class Writers(unittest.TestCase):
    def heads(self, program, *commits):
        return patch.dict(program["RUN"], committed_head=Mock(side_effect=commits))

    def elaborate(self, *commits):
        with self.heads(ELABORATION, *commits), \
                patch.dict(ELABORATION["recorded"].__globals__, replay=lambda operation: {**REPORT, "operation": operation}):
            return json.loads(ELABORATION["recorded"]("PrivateClaim.claim"))

    def test_an_elaboration_record_names_its_commit(self):
        self.assertEqual(self.elaborate(NEW, NEW), {**REPORT, "operation": "PrivateClaim.claim", "commit": NEW})
        with self.assertRaisesRegex(ValueError, "checkout changed"):
            self.elaborate(NEW, OLD)
        with self.assertRaisesRegex(ValueError, "uncommitted"):
            self.elaborate(ValueError("uncommitted"))

    def test_an_export_for_review_needs_no_commit(self):
        main = ELABORATION["main"]
        with self.heads(ELABORATION), redirect_stdout(io.StringIO()) as printed, \
                patch.dict(main.__globals__, replay=lambda _, export_path: {"file": export_path.name}), \
                patch("sys.argv", ["check", "PrivateClaim.claim", "--export-proof", "new.ndjson"]):
            main()
        self.assertEqual(json.loads(printed.getvalue()), {"file": "new.ndjson"})

    def corpus(self, retained, *commits, corpus="3" * 64, new_sample=None):
        frames = {"sha256": "4" * 64}
        sample = json.dumps({"typescriptFrames": frames, "operation": "constructor"}).encode()
        directory = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        (directory / "sample.json").write_bytes(sample)
        (directory / "retained.json").write_text(json.dumps(retained))
        output = directory / "new.json"
        options = []
        if new_sample is not None:
            (directory / "new-sample.json").write_bytes(sample + new_sample)
            options = ["--sample-report", str(directory / "new-sample.json")]
        changes = {"SAMPLE_REPORT": directory / "sample.json", "SAMPLE_REPORT_SHA256": CORPUS["digest"](sample),
                   "check_samples": lambda *_: {}, "check_corpus": lambda *_: {"corpusSha256": corpus}}
        with self.heads(CORPUS, *commits), patch.dict(CORPUS["SAMPLE"], check_frames=lambda _: frames), \
                patch.dict(CORPUS["main"].__globals__, changes), \
                patch("sys.argv", ["check", "a", "b", "c", "--output", str(output),
                                   "--verify", str(directory / "retained.json"), *options]), \
                redirect_stderr(io.StringIO()) as errors:
            try:
                CORPUS["main"]()
            except SystemExit as stopped:
                self.assertEqual(stopped.code, 2)
        return json.loads(output.read_bytes()) if output.exists() else None, errors.getvalue()

    def test_a_deployment_corpus_names_its_commit_and_stays_for_review(self):
        first, errors = self.corpus({}, OLD, OLD)
        self.assertEqual(first["commit"], OLD)
        self.assertIn("changed value", errors)
        self.assertEqual(self.corpus(first, NEW, NEW), ({**first, "commit": NEW}, ""))
        changed, errors = self.corpus(first, NEW, NEW, corpus="5" * 64)
        self.assertEqual(changed["corpusSha256"], "5" * 64)
        self.assertIn("another corpusSha256", errors)
        for commits, text in (([NEW, OLD], "checkout changed"), ([ValueError("uncommitted")], "uncommitted")):
            with self.subTest(text=text):
                written, errors = self.corpus(first, *commits)
                self.assertIsNone(written)
                self.assertIn(text, errors)

    def test_a_corpus_names_the_new_deployment_report_and_refuses_another_one(self):
        first, _ = self.corpus({}, OLD, OLD)
        self.assertEqual(self.corpus(first, NEW, NEW, new_sample=b""), ({**first, "commit": NEW}, ""))
        changed, errors = self.corpus(first, NEW, NEW, new_sample=b"\n")
        self.assertNotEqual(changed["sampleReportSha256"], first["sampleReportSha256"])
        self.assertIn("Pinned SDK sample deployment report differs", errors)
        changed, errors = self.corpus(changed, NEW, NEW, new_sample=b"\n")
        self.assertIn("Pinned SDK sample deployment report differs", errors)

    def test_a_refused_deployment_report_stays_for_review(self):
        main = CORPUS["SAMPLE"]["main"]
        directory = Path(self.enterContext(tempfile.TemporaryDirectory()))
        retained, output = directory / "retained.json", directory / "new.json"
        retained.write_text("{}\n")
        with patch.dict(main.__globals__, report=lambda *_: {"changed": 1}), \
                patch("sys.argv", ["check", "a", "b", "c", "d", "--output", str(output), "--verify", str(retained)]), \
                redirect_stderr(io.StringIO()) as errors, self.assertRaises(SystemExit) as stopped:
            main()
        self.assertEqual((stopped.exception.code, json.loads(output.read_bytes())), (2, {"changed": 1}))
        self.assertIn("Retained SDK initializer deployment evidence differs", errors.getvalue())


if __name__ == "__main__":
    unittest.main()
