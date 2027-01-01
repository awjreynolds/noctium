"""Check that only a hosted run that GitHub names, with unchanged inputs, stands for the run of an evidence step."""
import hashlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import zipfile

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import evidence_hosted as hosted
import evidence_pins
import pending_evidence
import review_foundation_profiles as profiles

REFRESH = hosted.runpy.run_path(str(ROOT / "scripts/refresh-evidence.py"))

STEP, SUITE, RUN, ARTIFACT = "R9d-Bounded", "bounded-network", 77, 99
RECEIPT = "docs/development/receipt.json"
CHECKER = """import json, sys
from pathlib import Path
RECEIPTS = {"scalars": "docs/development/receipt.json"}
def compiler_digest():
    return "one"
def join(target):
    target.write_text("made")
def check(live, compiler):
    wanted = {"plan": "p", "compiler": compiler, "compilerRevision": live["commit"]}
    if live["node"] != "node one" or live["scalars"] != wanted:
        raise SystemExit("the record names another node, plan or compiler")
if __name__ == "__main__":
    Path(RECEIPTS["scalars"]).write_text(json.dumps(json.loads(Path(sys.argv[2]).read_text())["scalars"]))
"""
FILES = {
    "scripts/evidence-graph.json": json.dumps({STEP: {"outputs": [RECEIPT]}, "R5": {"outputs": ["runtime/tests/fixtures/plan.json"]}}),
    "scripts/checker.py": CHECKER,
    "scripts/proofs/replay-bounded-localnet.sh": "python3 -B scripts/proofs/replay.py\npython3 -B scripts/checker.py\ncargo test --test finality\n",
    "scripts/proofs/replay.py": f'import helper\nSOURCE = "examples/A.lean"\nOUT = "{RECEIPT}"\n',
    "scripts/helper.py": "VALUE = 1\n",
    "scripts/other.py": "VALUE = 1\n",
    "scripts/zkir/published_tool.py": "VERSION = 1\n",
    "examples/A.lean": "import proofs.B\n",
    "proofs/B.lean": "def b := 1\n",
    "proofs/Other.lean": "def c := 1\n",
    "runtime/tests/finality.rs": 'mod common;\nmod sibling;\nconst PLAN: &str = include_str!("fixtures/plan.json");\n',
    "runtime/tests/common/mod.rs": "fn a() {}\n",
    "runtime/tests/sibling.rs": "fn a() {}\n",
    "runtime/tests/finality/part.rs": "fn a() {}\n",
    "runtime/tests/other.rs": "fn a() {}\n",
    "runtime/tests/fixtures/plan.json": "{}",
    "runtime/src/lib.rs": "fn a() {}\n",
    "Noctium/Core.lean": "def a := 1\n",
    "lean-toolchain": "one\n",
    "docs/page.md": "text\n",
    RECEIPT: "{}",
}
READ = ("scripts/proofs/replay-bounded-localnet.sh", "scripts/proofs/replay.py", "scripts/helper.py",
        "scripts/zkir/published_tool.py", "examples/A.lean", "proofs/B.lean", "runtime/tests/finality.rs",
        "runtime/tests/common/mod.rs", "runtime/tests/sibling.rs", "runtime/tests/finality/part.rs",
        "runtime/tests/fixtures/plan.json", "runtime/src/lib.rs", "Noctium/Core.lean", "lean-toolchain")
UNREAD = ("scripts/other.py", "proofs/Other.lean", "runtime/tests/other.rs", "docs/page.md")


class HostedRepository(unittest.TestCase):
    """A small repository with one hosted run, and what GitHub answers about it."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        for name, text in FILES.items():
            self.write(name, text)
        shutil.copy(ROOT / hosted.CHECKS, self.root / hosted.CHECKS)
        self.git("init", "-q")
        self.commit()
        self.base = self.head()
        self.git("update-ref", "refs/remotes/origin/work", self.base)
        self.checks = hosted.runpy.run_path(str(self.root / hosted.CHECKS))
        steps = patch.dict(hosted.STEPS, {STEP: hosted.Hosted(SUITE, "scripts/checker.py", "join")}, clear=True)
        steps.start()
        self.addCleanup(steps.stop)
        here = patch.object(hosted, "github", side_effect=self.github)
        here.start()
        self.addCleanup(here.stop)
        self.parts = self.artifact()
        self.publish()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def git(self, *arguments):
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *arguments],
                              cwd=self.root, check=True, capture_output=True, text=True).stdout.strip()

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "state")

    def head(self):
        return self.git("rev-parse", "HEAD")

    def artifact(self):
        """Return the three files that the hosted run uploads."""
        rows = [{"command": command, "exitCode": 0, "minutes": 1.0} for command in self.checks["commands_of"](SUITE, 1)]
        return {
            "result.json": {"commit": self.base, "suite": SUITE, "part": 1, "parts": 1, "commands": rows,
                            "minutes": 1.0, "peakMemoryMiB": 1},
            "details.json": {"workflowCommit": self.base, "processors": 4, "largestProcessMiB": 1, "seeds": None,
                             "counts": None, "failing": None},
            "bounded-live.json": {"commit": self.base, "node": "node one", "scalars": {"plan": "p", "compiler": "one", "compilerRevision": self.base}}}

    def packed(self):
        stream = io.BytesIO()
        with zipfile.ZipFile(stream, "w") as archive:
            for name, value in self.parts.items():
                archive.writestr(name, json.dumps(value))
        return stream.getvalue()

    def publish(self):
        """Let GitHub hold the present parts as the artifact of the run."""
        self.data = self.packed()
        sha = hashlib.sha256(self.data).hexdigest()
        self.run_row = {"id": RUN, "path": hosted.WORKFLOW, "event": "workflow_dispatch", "status": "completed",
                        "conclusion": "success", "display_title": f"long-checks {SUITE} {self.base}", "run_attempt": 1,
                        "head_sha": self.base, "repository": {"id": 1}, "head_repository": {"id": 1}}
        self.artifacts = [{"id": ARTIFACT, "name": f"long-checks-{SUITE}-1-of-1", "digest": f"sha256:{sha}",
                           "workflow_run": {"id": RUN}}]
        self.log = (f"x SHA256 digest of uploaded artifact is {sha}\n"
                    f"x successfully uploaded! Final size is 9 bytes. Artifact ID is {ARTIFACT}\n")

    def github(self, _root, path):
        run = f"repos/{{owner}}/{{repo}}/actions/runs/{RUN}"
        return {run: json.dumps(self.run_row).encode(),
                f"{run}/artifacts?per_page=100": json.dumps({"artifacts": self.artifacts}).encode(),
                f"{run}/jobs?per_page=100": json.dumps({"jobs": [{"id": 5, "name": f"{SUITE} 1 of 1"}]}).encode(),
                "repos/{owner}/{repo}/actions/jobs/5/logs": self.log.encode(),
                f"repos/{{owner}}/{{repo}}/actions/artifacts/{ARTIFACT}/zip": self.data}[path]

    def take(self):
        row = hosted.take(self.root, STEP, RUN)
        self.write(hosted.RUNS, json.dumps({STEP: row}))
        self.commit()
        return row

    def problem(self, row=None):
        return hosted.problem(self.root, STEP, row or hosted.row_of(self.root, STEP))

    def judged(self, row=None):
        return hosted.judge(self.root, STEP, row or hosted.row_of(self.root, STEP))


class Taken(HostedRepository):
    """The command fetches the artifact itself and refuses a run that did not pass this suite here."""

    def test_a_passed_run_is_kept_with_its_receipts(self):
        row = self.take()
        self.assertEqual(row["commit"], self.base)
        self.assertEqual((row["hosted"]["run"], row["hosted"]["artifact"]), (RUN, ARTIFACT))
        self.assertEqual(hosted.kept(self.root, STEP).read_bytes(), self.data)
        self.assertEqual(json.loads((self.root / RECEIPT).read_text()), self.parts["bounded-live.json"]["scalars"])
        self.assertEqual(self.problem(), "")

    def test_a_run_with_the_number_of_its_request_is_taken(self):
        self.run_row["display_title"] += " 0123456789abcdef"
        self.assertEqual(self.take()["commit"], self.base)

    def test_another_run_is_refused(self):
        for field, value, reason in (
                ("path", ".github/workflows/ci.yml", "not a run of"), ("id", 78, "not a run of"),
                ("event", "push", "not started"), ("head_repository", {"id": 2}, "not started"),
                ("status", "in_progress", "did not pass"), ("conclusion", "failure", "did not pass"),
                ("display_title", f"long-checks stop-network {self.base}", "did not run"),
                ("display_title", f"long-checks {SUITE} {self.base} more", "did not run")):
            self.publish()
            self.run_row[field] = value
            with self.subTest(field=field, value=value), self.assertRaisesRegex(ValueError, reason):
                hosted.take(self.root, STEP, RUN)
        self.assertFalse(hosted.kept(self.root, STEP).exists())

    def test_a_commit_outside_the_branches_or_the_history_is_refused(self):
        self.git("update-ref", "-d", "refs/remotes/origin/work")
        with self.assertRaisesRegex(ValueError, "on no branch"):
            hosted.take(self.root, STEP, RUN)
        self.git("update-ref", "refs/remotes/origin/work", self.base)
        self.git("checkout", "-q", "--orphan", "apart")
        self.write("docs/page.md", "apart")
        self.commit()
        with self.assertRaisesRegex(ValueError, "not in the history"):
            hosted.take(self.root, STEP, RUN)

    def test_a_file_that_the_run_wrote_down_cannot_change_before_the_renewal(self):
        self.parts["bounded-live.json"]["files"] = {"proofs/Other.lean": hashlib.sha256(b"def c := 1\n").hexdigest()}
        self.publish()
        self.write("proofs/Other.lean", "def c := 2\n")
        with self.assertRaisesRegex(ValueError, "changed after the run: proofs/Other.lean"):
            hosted.take(self.root, STEP, RUN)
        self.assertFalse(hosted.kept(self.root, STEP).exists())

    def test_bytes_that_github_does_not_name_are_refused(self):
        self.data = self.data + b" "
        with self.assertRaisesRegex(ValueError, "another digest than the run"):
            hosted.take(self.root, STEP, RUN)
        self.publish()
        self.artifacts[0]["workflow_run"]["id"] = 78
        with self.assertRaisesRegex(ValueError, "no single artifact"):
            hosted.take(self.root, STEP, RUN)

    def test_what_the_artifact_says_is_compared(self):
        def failed(parts):
            parts["result.json"]["commands"][-1]["exitCode"] = 1

        def shorter(parts):
            parts["result.json"]["commands"].pop()

        def other_workflow(parts):
            parts["details.json"]["workflowCommit"] = "f" * 40

        def other_commit(parts):
            parts["bounded-live.json"]["commit"] = "f" * 40

        def tested_other(parts):
            parts["result.json"]["commit"] = "f" * 40

        def node(parts):
            parts["bounded-live.json"]["node"] = "node two"

        def plan(parts):
            parts["bounded-live.json"]["scalars"]["plan"] = "q"

        def compiler(parts):
            parts["bounded-live.json"]["scalars"]["compiler"] = "two"

        def more(parts):
            parts["more.json"] = {}

        for change, reason in ((failed, "exit code 1"), (shorter, "other commands"), (other_workflow, "commit of the workflow"),
                               (other_commit, "record is of another commit"), (tested_other, "commit is 'ffff"),
                               (node, "another node"), (plan, "another node, plan"), (compiler, "compiler"),
                               (more, "other files")):
            self.parts = self.artifact()
            change(self.parts)
            self.publish()
            with self.subTest(change=change.__name__), self.assertRaisesRegex(ValueError, reason):
                hosted.take(self.root, STEP, RUN)

    def test_the_log_names_an_artifact_that_expired(self):
        row = self.take()
        self.artifacts = []
        self.assertEqual(hosted.run_on_github(self.root, STEP, RUN), (row["commit"], row["hosted"]))
        for log in ("", self.log * 2):
            self.log = log
            with self.subTest(log=log), self.assertRaisesRegex(ValueError, "no single artifact"):
                hosted.run_on_github(self.root, STEP, RUN)


class Written(HostedRepository):
    """What the run wrote down is compared on each later check, without a guess which files it read."""

    def setUp(self):
        super().setUp()
        self.parts["bounded-live.json"] |= {
            "pins": "tested", "files": {name: hashlib.sha256(FILES[name].encode()).hexdigest()
                                        for name in ("proofs/Other.lean", "docs/page.md")}}
        self.publish()
        self.row = self.take() | {"pins": "tested"}

    def test_a_changed_or_missing_file_of_the_record_opens_the_step(self):
        self.assertEqual(self.judged(self.row), hosted.Judged())
        self.write("proofs/Other.lean", "def c := 2\n")
        (self.root / "docs/page.md").unlink()
        self.assertEqual(self.judged(self.row), hosted.Judged(changed=("docs/page.md", "proofs/Other.lean")))
        self.assertIn("first changed input docs/page.md", self.problem(self.row))

    def test_a_row_with_other_pins_than_the_artifact_is_a_fault(self):
        for pins in ("", "present"):
            with self.subTest(pins=pins):
                self.assertIn("other pins than the artifact", self.judged(self.row | {"pins": pins}).fault)


class Kept(HostedRepository):
    """The kept record is read again without a network."""

    def setUp(self):
        super().setUp()
        self.before = self.head()
        self.row = self.take()

    def changed(self):
        commands = self.checks["commands_of"](SUITE, 1)
        return hosted.changed_inputs(self.root, self.base, commands, [RECEIPT])

    def test_each_later_change_of_an_input_makes_it_stale(self):
        self.assertEqual(self.changed(), [])
        for name in (*READ, *UNREAD):
            self.write(name, FILES[name] + "\n")
        self.assertEqual(self.changed(), sorted(READ))
        self.assertIn("since a change that is not committed, first changed input Noctium/Core.lean", self.problem())
        self.commit()
        self.assertEqual(self.changed(), sorted(READ))
        with self.assertRaisesRegex(ValueError, f"after the run: Noctium/Core.lean, .* and {len(READ) - 5} more"):
            hosted.take(self.root, STEP, RUN)

    def test_the_first_changed_input_and_its_commit_are_named(self):
        self.write("docs/page.md", "changed")
        self.commit()
        self.write("examples/A.lean", "changed")
        self.commit()
        first = self.head()
        self.write("Noctium/Core.lean", "changed")
        self.commit()
        self.assertIn(f"open again since commit {first}, first changed input examples/A.lean", self.problem())

    def test_a_changed_input_hides_no_fault(self):
        text = (self.root / hosted.CHECKS).read_text()
        self.write("Noctium/Core.lean", "changed")
        self.write("scripts/checker.py", CHECKER.replace('return "one"', 'return "two"'))
        self.assertEqual(self.judged(), hosted.Judged(changed=("Noctium/Core.lean",)))
        self.write(hosted.CHECKS, text.replace("midnight-node@sha256:966c", "midnight-node@sha256:0000"))
        self.assertEqual(self.judged(), hosted.Judged(changed=("Noctium/Core.lean", hosted.CHECKS)))
        self.write(RECEIPT, "{}")
        self.assertIn("is not the record of the run", self.judged().fault)
        self.write(RECEIPT, json.dumps(self.parts["bounded-live.json"]["scalars"]))
        self.write("scripts/checker.py", CHECKER.replace('write_text("made")', 'write_text("other")'))
        self.assertIn("join of scripts/checker.py changed", self.judged().fault)
        self.write("scripts/checker.py", CHECKER)
        source = self.row["hosted"]
        for changed, reason in (({"suite": "stop-network"}, "workflow or suite"), ({"sha256": "0" * 64}, "another digest"),
                                ({"workflowCommit": "f" * 40}, "not in the history")):
            with self.subTest(changed=changed):
                self.assertIn(reason, self.judged({**self.row, "hosted": {**source, **changed}}).fault)
        hosted.kept(self.root, STEP).write_bytes(self.data + b" ")
        self.assertIn("another digest", self.judged().fault)

    def test_an_input_that_is_gone_makes_it_stale(self):
        for name in ("examples/A.lean", "runtime/src/lib.rs"):
            (self.root / name).unlink()
        self.assertEqual(self.changed(), ["examples/A.lean", "runtime/src/lib.rs"])

    def test_a_file_that_the_run_does_not_read_changes_nothing(self):
        for name in UNREAD:
            self.write(name, "changed")
        self.commit()
        self.assertEqual(self.problem(), "")

    def test_a_changed_command_opens_the_step_and_a_changed_receipt_is_refused(self):
        text = (self.root / hosted.CHECKS).read_text()
        self.write(hosted.CHECKS, text.replace("midnight-node@sha256:966c", "midnight-node@sha256:0000"))
        self.assertIn(f"first changed input {hosted.CHECKS}", self.problem())
        self.write(hosted.CHECKS, text)
        self.write(RECEIPT, "{}")
        self.assertIn("is not the record of the run", self.problem())

    def test_a_changed_check_judges_the_kept_record_again_and_a_changed_join_is_refused(self):
        self.write("scripts/checker.py", CHECKER + "MORE = 1\n")
        self.assertEqual(self.changed(), ["scripts/checker.py"])
        self.assertEqual(self.problem(), "")
        self.write("scripts/checker.py", CHECKER.replace('!= "node one"', '!= "node two"'))
        self.assertIn("names another node", self.problem())
        self.write("scripts/checker.py", CHECKER.replace('write_text("made")', 'write_text("other")'))
        self.assertIn("join of scripts/checker.py changed after the run", self.problem())
        self.write("scripts/checker.py", CHECKER.replace("def join", "def unite"))
        self.assertIn("no single function join", self.problem())

    def test_kept_bytes_and_fields_cannot_be_edited(self):
        path = hosted.kept(self.root, STEP)
        self.parts["bounded-live.json"]["scalars"]["plan"] = "q"
        path.write_bytes(self.packed())
        self.assertIn("another digest", self.problem())
        path.unlink()
        self.assertNotEqual(self.problem(), "")
        path.write_bytes(self.data)
        source = self.row["hosted"]
        for changed in ({**self.row, "log": "x"}, {**self.row, "commit": "short"}, {**self.row, "commit": "f" * 40},
                        {**self.row, "hosted": {**source, "suite": "stop-network"}},
                        {**self.row, "hosted": {**source, "workflow": ".github/workflows/ci.yml"}},
                        {**self.row, "hosted": {**source, "run": "77"}},
                        {**self.row, "hosted": {**source, "sha256": "0" * 64}},
                        {**self.row, "hosted": {**source, "workflowCommit": "f" * 40}},
                        {**self.row, "hosted": {name: value for name, value in source.items() if name != "run"}}):
            with self.subTest(changed=changed):
                self.assertNotEqual(self.problem(changed), "")

    def test_a_record_written_by_hand_is_refused_when_it_is_new(self):
        hosted.check_new(self.root, self.before)
        self.parts["bounded-live.json"]["more"] = "invented"
        invented = self.packed()
        hosted.kept(self.root, STEP).write_bytes(invented)
        row = json.loads(json.dumps(self.row))
        row["hosted"]["sha256"] = hashlib.sha256(invented).hexdigest()
        self.write(hosted.RUNS, json.dumps({STEP: row}))
        self.commit()
        self.assertEqual(self.problem(), "")
        with self.assertRaisesRegex(ValueError, "GitHub names another"):
            hosted.check_new(self.root, self.before)

    def test_only_a_new_row_asks_github_and_no_answer_is_a_refusal(self):
        with patch.object(hosted, "github", side_effect=ValueError("GitHub did not answer")):
            hosted.check_new(self.root, "HEAD")
            with self.assertRaisesRegex(ValueError, "did not answer"):
                hosted.check_new(self.root, self.before)


class Used(HostedRepository):
    """The pin check, the open steps, the refresh and the Foundation review take the same record."""

    def setUp(self):
        super().setUp()
        self.row = self.take() | {"pins": "state"}
        self.write(hosted.RUNS, json.dumps({STEP: self.row}))
        self.commit()
        self.pins = object.__new__(evidence_pins.Pins)
        self.pins.root, self.pins.hosted = self.root, {}
        self.pins.state = lambda step: "state"
        self.pins.matches = lambda step, commit: True

    def test_the_pins_are_verified_until_an_input_changes(self):
        self.assertTrue(self.pins.verified(STEP))
        self.pins.state = lambda step: "other"
        self.assertFalse(self.pins.verified(STEP))
        self.pins.state, self.pins.hosted = lambda step: "state", {}
        self.pins.matches = lambda step, commit: (step, commit) != (STEP, self.base)
        self.assertFalse(self.pins.verified(STEP))
        self.pins.matches = lambda step, commit: True
        self.assertTrue(self.pins.verified(STEP))
        self.pins.hosted = {}
        self.write("examples/A.lean", "changed")
        self.assertFalse(self.pins.verified(STEP))

    def checked(self, base=None, target="", waiting=(), wrong=()):
        """Run the check of the open list with the pins of this repository and return what is open."""
        doc = {"reviewed": {RECEIPT: hashlib.sha256((self.root / RECEIPT).read_bytes()).hexdigest()}, "pending": list(waiting)}
        self.pins.hosted, self.pins.wrong = {}, {pin.record: pin for pin in wrong}
        changes = lambda _pins, _step, revision: self.git("diff", "--name-only", revision, "--", "Noctium").split()
        self.write(pending_evidence.KEEP, json.dumps({"page": ["docs/page.md"]}))
        self.write("docs/compatibility/native-220.json", '{"rows": []}')
        self.write("docs/development/sdk-gate-records.json", '{"records": []}')
        graph = {STEP: {"outputs": [RECEIPT]}}
        with patch.object(pending_evidence, "scan", return_value=self.pins), \
                patch.object(pending_evidence, "changes", changes), \
                patch.object(pending_evidence, "listing", return_value=doc), \
                patch.object(pending_evidence, "records", return_value=(graph, {RECEIPT: STEP})), \
                patch.object(pending_evidence, "missing_readers", return_value={}), \
                patch.dict(pending_evidence.os.environ, GITHUB_BASE_REF=target):
            return pending_evidence.check_table(self.root, doc, base)

    def test_a_changed_compiler_opens_the_step_for_next_and_is_red_for_main(self):
        self.assertEqual(self.checked("HEAD", "main"), {})
        self.write("Noctium/Core.lean", "changed")
        self.commit()
        line = (f"hosted run {RUN} of {STEP}: the step counts as open again since commit {self.head()}, "
                "first changed input Noctium/Core.lean")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        for base, target in ((None, ""), ("HEAD", "next"), ("HEAD", "")):
            with self.subTest(base=base, target=target):
                found = self.checked(base, target)
                self.assertEqual(found[f"run:{STEP}"]["reason"], line)
                with self.assertRaisesRegex(ValueError, "needs evidence from"):
                    pending_evidence.require_current(found, [RECEIPT], "a reader")
        for base, target in (("HEAD", "main"), ("origin/main", "")):
            with self.subTest(base=base, target=target), self.assertRaisesRegex(ValueError, line):
                self.checked(base, target)
        entry = {"record": f"run:{STEP}", "step": STEP, "reason": "No run yet."}
        self.assertEqual(self.checked("HEAD", "main", [entry])[f"run:{STEP}"], entry)

    def test_a_changed_receipt_is_red_for_next_and_main(self):
        entry = {"record": f"run:{STEP}", "step": STEP, "reason": "No run yet."}
        self.write(RECEIPT, "{}")
        for compiler in (FILES["Noctium/Core.lean"], "changed"):
            self.write("Noctium/Core.lean", compiler)
            for target, waiting in (("next", []), ("main", []), ("", []), ("next", [entry])):
                with self.subTest(compiler=compiler, target=target, waiting=waiting), \
                        self.assertRaisesRegex(ValueError, "is not the record of the run"):
                    self.checked("HEAD", target, waiting)

    def test_a_renewed_pin_of_the_opened_step_waits_for_main_and_a_wrong_pin_is_red(self):
        def pin(state):
            return SimpleNamespace(record="pin:a#b@0", state=state, step=STEP, pinned="0")

        self.write("Noctium/Core.lean", "changed")
        self.assertIn(f"run:{STEP}", self.checked("HEAD", "next", wrong=[pin("unverified")]))
        for target, state, reason in (("main", "unverified", "(?s)1 pins need a run.*counts as open again"),
                                      ("next", "stale", "1 pins need a run")):
            with self.subTest(target=target, state=state), self.assertRaisesRegex(ValueError, reason):
                self.checked("HEAD", target, wrong=[pin(state)])

    def test_a_hosted_run_that_is_taken_away_opens_its_step(self):
        self.write(hosted.RUNS, "{}")
        for target in ("next", "main"):
            with self.subTest(target=target), self.assertRaisesRegex(ValueError, "1 steps need a run"):
                self.checked("HEAD", target)

    def test_a_page_names_the_commit_of_the_receipt_that_it_links(self):
        self.write("docs/page.md", "[receipt](development/receipt.json)")
        with self.assertRaisesRegex(ValueError, "does not name its commit"):
            self.checked()
        self.write("docs/page.md", f"[receipt](development/receipt.json) at {self.base}")
        self.assertEqual(self.checked(), {})

    def test_the_list_gets_no_entry_for_the_opened_step_outside_main(self):
        self.write("Noctium/Core.lean", "changed")
        doc = {"reviewed": {RECEIPT: "digest"}, "pending": []}
        self.write(pending_evidence.LIST, json.dumps(doc))
        for target, entries in (("next", []), ("main", [f"run:{STEP}"])):
            self.pins.hosted, self.pins.wrong = {}, {}
            with patch.object(pending_evidence, "scan", return_value=self.pins), \
                    patch.object(pending_evidence, "listing", return_value=doc), \
                    patch.object(pending_evidence, "changes", return_value=["Noctium/Core.lean"]), \
                    patch.object(pending_evidence, "records", return_value=({}, {RECEIPT: STEP})), \
                    patch.dict(pending_evidence.os.environ, GITHUB_BASE_REF=target):
                pending_evidence.hold(self.root, "No run yet.", "HEAD")
            written = json.loads((self.root / pending_evidence.LIST).read_text())["pending"]
            self.assertEqual([item["record"] for item in written], entries)

    def decision(self):
        graph = {STEP: {"after": [], "outputs": [RECEIPT], "port": 39944}}
        refresh = REFRESH["Refresh"](graph, (STEP,), {}, self.root, False, None)
        with patch.dict(REFRESH["Refresh"].decide.__globals__, ROOT=self.root, STATE=self.root / "state",
                        fingerprint=lambda *_: "key", paths_digest=lambda _: "outputs", Pins=lambda _: self.pins):
            return refresh.decide(STEP), refresh.board

    def test_the_refresh_skips_the_step_until_an_input_changes(self):
        result, board = self.decision()
        self.assertEqual(result[:2], ("SKIP", f"hosted run {RUN} at {self.base}, no input changed since"))
        self.assertEqual(REFRESH["bounded_result"](board), {"hosted": self.row})
        self.pins.state = lambda step: "other"
        self.assertIsNone(self.decision()[0])
        self.pins.state = lambda step: "state"
        self.write("examples/A.lean", "changed")
        result, board = self.decision()
        self.assertIsNone(result)
        with self.assertRaisesRegex(ValueError, "or its hosted run"):
            REFRESH["bounded_result"](board)

    def test_the_foundation_takes_only_the_recorded_run(self):
        with patch.object(profiles, "ROOT", self.root), patch.object(profiles, "RECEIPT", RECEIPT):
            with self.assertRaisesRegex(ValueError, "wrong current"):
                profiles.bounded_pass({"hosted": self.row | {"commit": "f" * 40}})
            self.assertEqual(profiles.bounded_pass({"hosted": self.row})[0]["compilerRevision"], self.base)
            self.write("examples/A.lean", "changed")
            with self.assertRaisesRegex(ValueError, "counts as open again"):
                profiles.bounded_pass({"hosted": self.row})


class Renewed(HostedRepository):
    """The command writes the run and takes only the outputs of its step off the open list."""

    def renew(self, unfit=(), matches=True):
        stub = SimpleNamespace(unfit=lambda step: list(unfit), graph={STEP: {"outputs": [RECEIPT]}},
                               state=lambda step: f"pins of {step}",
                               matches=lambda step, commit: matches and (step, commit) == (STEP, self.base))
        with patch.object(evidence_pins, "Pins", return_value=stub):
            pending_evidence.renew_hosted(self.root, STEP, RUN)

    def setUp(self):
        super().setUp()
        self.other = {"record": "docs/page.md", "step": STEP, "reason": "Not read.", "digest": "0"}
        self.write(pending_evidence.LIST, json.dumps({"reviewed": {}, "pending": [
            {"record": RECEIPT, "step": STEP, "reason": "No run.", "digest": "0"}, self.other]}))
        self.write(hosted.RUNS, json.dumps({"R5": {"log": "kept"}}))

    def test_the_run_is_recorded_and_the_outputs_are_reviewed(self):
        self.renew()
        runs = json.loads((self.root / hosted.RUNS).read_text())
        self.assertEqual(runs["R5"], {"log": "kept"})
        self.assertEqual((runs[STEP]["pins"], runs[STEP]["hosted"]["run"]), (f"pins of {STEP}", RUN))
        doc = json.loads((self.root / pending_evidence.LIST).read_text())
        self.assertEqual(doc["pending"], [self.other])
        self.assertEqual(doc["reviewed"], {RECEIPT: hashlib.sha256((self.root / RECEIPT).read_bytes()).hexdigest()})

    def test_a_run_leaves_a_record_open_that_waits_for_a_reader(self):
        held = {"record": RECEIPT, "step": STEP, "reason": pending_evidence.UNREAD, "digest": "0"}
        self.write(pending_evidence.LIST, json.dumps({"reviewed": {}, "pending": [held, self.other]}))
        self.renew()
        doc = json.loads((self.root / pending_evidence.LIST).read_text())
        self.assertEqual(doc, {"reviewed": {}, "pending": [held, self.other]})
        self.assertIn(STEP, json.loads((self.root / hosted.RUNS).read_text()))

    def test_a_pin_that_does_not_fit_is_no_renewal(self):
        with self.assertRaisesRegex(ValueError, "still has pins that do not fit"):
            self.renew(["a pin"])
        self.assertNotIn(STEP, json.loads((self.root / hosted.RUNS).read_text()))

    def test_a_run_that_did_not_test_the_present_pins_is_no_renewal(self):
        before = (self.root / hosted.RUNS).read_text(), (self.root / pending_evidence.LIST).read_text()
        for pins, matches in (("older pins", True), (f"pins of {STEP}", False), (None, False)):
            self.parts["bounded-live.json"]["pins"] = pins
            self.publish()
            with self.subTest(pins=pins, matches=matches), self.assertRaisesRegex(ValueError, "did not test the present pins"):
                self.renew(matches=matches)
            self.assertEqual(before, ((self.root / hosted.RUNS).read_text(), (self.root / pending_evidence.LIST).read_text()))
        self.parts["bounded-live.json"]["pins"] = f"pins of {STEP}"
        self.publish()
        self.renew()
        self.assertEqual(json.loads((self.root / hosted.RUNS).read_text())[STEP]["pins"], f"pins of {STEP}")

    def test_a_check_with_a_base_asks_github(self):
        with patch.object(hosted, "check_new", side_effect=ValueError("asked")), \
                self.assertRaisesRegex(ValueError, "asked"):
            pending_evidence.check_table(self.root, {"pending": []}, "HEAD")


class EachStep(unittest.TestCase):
    """Every step that a hosted suite can close refuses a run that is not its own green run of this history."""

    def setUp(self):
        self.head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()

    def asked(self, suite, **changed):
        row = {"id": RUN, "path": hosted.WORKFLOW, "event": "workflow_dispatch", "status": "completed",
               "conclusion": "success", "display_title": f"long-checks {suite} {self.head}", "run_attempt": 1,
               "head_sha": self.head, "repository": {"id": 1}, "head_repository": {"id": 1}} | changed
        files = {"artifacts": [{"id": ARTIFACT, "name": f"long-checks-{suite}-1-of-1", "digest": "sha256:" + "0" * 64,
                                "workflow_run": {"id": RUN}}]}
        return lambda _root, path: json.dumps(files if "/artifacts" in path else row).encode()

    def test_a_red_run_another_suite_and_another_commit_are_refused(self):
        for step, rule in hosted.STEPS.items():
            others = [other.suite for other in hosted.STEPS.values() if other != rule]
            with self.subTest(step=step), patch.object(hosted, "github", self.asked(rule.suite)):
                self.assertEqual(hosted.run_on_github(ROOT, step, RUN)[0], self.head)
            for changed, reason in (({"conclusion": "failure"}, "did not pass"),
                                    ({"display_title": f"long-checks {rule.suite} {'f' * 40}"}, "not in the history"),
                                    *(({"display_title": f"long-checks {other} {self.head}"}, f"did not run {rule.suite}")
                                      for other in others)):
                with self.subTest(step=step, changed=changed), self.assertRaisesRegex(ValueError, reason), \
                        patch.object(hosted, "github", self.asked(rule.suite, **changed)):
                    hosted.take(ROOT, step, RUN)

    def test_each_suite_runs_its_own_step(self):
        checks = hosted.runpy.run_path(str(ROOT / hosted.CHECKS))
        self.assertEqual({step: rule.suite for step, rule in hosted.STEPS.items() if step != STEP},
                         {step: suite for suite, step in checks["STEPS"].items()})
        for step, rule in hosted.STEPS.items():
            checker = hosted.runpy.run_path(str(ROOT / rule.checker))
            self.assertLessEqual({rule.maker, "check", "compiler_digest", "RECEIPTS"}, checker.keys())


    def test_a_renewal_changes_no_input_of_its_own_step(self):
        commands = hosted.runpy.run_path(str(ROOT / hosted.CHECKS))["commands_of"]
        graph = json.loads((ROOT / "scripts/evidence-graph.json").read_text())
        for step, rule in hosted.STEPS.items():
            with self.subTest(step=step):
                found = hosted.inputs(ROOT, commands(rule.suite, 1), graph[step]["outputs"])
                self.assertEqual(found & {hosted.RUNS, pending_evidence.LIST}, set())


class Asked(unittest.TestCase):
    def test_a_failed_or_missing_gh_is_no_answer(self):
        failed = subprocess.CompletedProcess([], 1, b"", b"HTTP 404")
        with patch.object(hosted.subprocess, "run", return_value=failed), \
                self.assertRaisesRegex(ValueError, "is not checked: HTTP 404"):
            hosted.github(ROOT, "path")
        with patch.object(hosted.subprocess, "run", side_effect=FileNotFoundError), \
                self.assertRaisesRegex(ValueError, "needs the program gh"):
            hosted.github(ROOT, "path")


if __name__ == "__main__":
    unittest.main()
