"""Check the pin scan, the map of a change and the dry start of the refresh steps."""
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import evidence_overlap
import evidence_pins as pins
import evidence_start as dry
import evidence_touch as touch
import pending_evidence

GRAPH = {
    "R1": {"after": [], "outputs": ["out/fixture.json"], "seconds": "10", "overlap": ["lake"]},
    "R2": {"after": ["R1"], "outputs": [], "seconds": "20", "products": ["model"], "overlap": []},
    "R3": {"after": ["R2"], "outputs": [], "seconds": "30", "overlap": []},
    "R4": {"after": ["R1"], "outputs": [], "seconds": "400"},
    "R6-core": {"after": ["R1"], "outputs": [], "seconds": "5"},
    "R9b": {"after": ["R1"], "outputs": ["scripts/record-pins/live.json"], "seconds": "50", "port": 41944},
    "R16-quick": {"after": ["R4"], "outputs": []},
}
DRIVER = '''  R1)
    proof emit ;;
  R2)
    bash "$P/build.sh" "$work/model" ;;
  R3)
    proof compare --model "$work/../R2.current/model" ;;
  R4)
    true ;;
  R6-core)
    proof core ;;
  R9b)
    proof live
    record_pins write live ;;
  R16-quick)
    true ;;
'''


class Repository(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        for name, text in {"proofs/A.lean": "a", "proofs/B.lean": "b", "proofs/Case.lean": "case",
                           "Noctium/Core.lean": "import Noctium.Base\n",
                           "Noctium/Base.lean": "base", "out/fixture.json": "{}", "docs/result.json": "{\"run\": 1}",
                           "scripts/localnet10/stack.mjs": "", "scripts/noctium-dev-env.sh": "",
                           pins.GRAPH: json.dumps(GRAPH), pins.DRIVER: DRIVER}.items():
            self.write(name, text)
        self.write("scripts/proofs/emit.py", 'MODEL = "' + "e" * 64 + '"\n')
        self.write("scripts/proofs/build.sh", f"echo '{self.sha('out/fixture.json')}'\n")
        self.write("scripts/proofs/compare.py", f'''SOURCES = {{"proofs/A.lean": "{self.sha('proofs/A.lean')}"}}
RETAINED = "docs/result.json"
REPORT = "{self.sha('docs/result.json')}"
LONE = "{self.sha('proofs/B.lean')}"
''')
        self.write("scripts/proofs/core.py", "")
        self.write("scripts/proofs/live.py", "")
        self.write("scripts/record-pins/live.json", json.dumps({"docs/result.json": self.sha("docs/result.json")}))
        self.write(pins.CORE, json.dumps({name: self.sha(name) for name in ("Noctium/Base.lean", "Noctium/Core.lean")}))
        self.write(pins.INPUTS, json.dumps(
            [["R3", "proofs/A.lean", self.sha("proofs/A.lean"), "scripts/proofs/compare.py"]]))
        self.write(pending_evidence.LIST, json.dumps({"sources": "same", "reviewed": {}, "pending": []}))
        self.write("scripts/evidence-keep.json", json.dumps({"port": ["out/fixture.json"]}))
        self.write("scripts/proofs/unchecked-assumptions.json", "{ }")
        self.write(pins.EMISSIONS, json.dumps({"case": {"source": "proofs/Case.lean", "pins": {"emitted": {
            "sha256": "e" * 64, "holders": ["scripts/proofs/emit.py"]}}}}))
        self.git("init", "-q")
        self.commit()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def sha(self, name):
        return pins.sha((self.root / name).read_bytes())

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args], cwd=self.root,
                       check=True, capture_output=True)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "state")

    def found(self, **options):
        return sorted(pins.scan(self.root, **options).wrong.values())

    def wrong(self, **options):
        return {(pin.step, pin.holder, pin.path) for pin in self.found(**options)}

    def gate(self, base=None, sources=True):
        """Run the check of the pull request on this small repository, without its other inventories."""
        with patch.object(pending_evidence, "source_digest", return_value="same" if sources else "other"), \
                patch.object(pending_evidence, "records", side_effect=StopIteration):
            try:
                pending_evidence.check(self.root, base)
            except StopIteration:
                return ""
            except ValueError as error:
                return str(error)

    def quiet(self, call, *args):
        with redirect_stdout(io.StringIO()):
            return call(*args)


class Records(Repository):
    """Run the whole check of a pull request. Of two outputs of R1, one is reviewed and one is open."""

    ROWS, GATES = "docs/compatibility/native-220.json", "docs/development/sdk-gate-records.json"
    REPLAY = "docs/compatibility/native-220-replay.json"

    def setUp(self):
        super().setUp()
        self.write("docs/open.json", "{}")
        self.write(self.REPLAY, "{}")
        self.graph = GRAPH | {"R1": GRAPH["R1"] | {"outputs": ["out/fixture.json", "docs/open.json"]}}
        self.write(pins.GRAPH, json.dumps(self.graph))
        self.keep = {"page": ["docs/page.md"], "input": [self.REPLAY]}
        self.write("docs/page.md", "[fixture](../out/fixture.json)\n")
        self.write("scripts/evidence-keep.json", json.dumps(self.keep))
        self.credit()
        self.write(self.GATES, json.dumps({"records": []}))
        live = "scripts/record-pins/live.json"
        self.table = {"reviewed": {name: self.sha(name) for name in ("out/fixture.json", self.REPLAY, live, "docs/page.md")},
                      "pending": [{"record": "docs/open.json", "step": "R1", "reason": "no run",
                                   "digest": self.sha("docs/open.json")}]}
        self.commit()
        self.inventory()
        self.commit()
        self.base = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.root, text=True).strip()

    def inventory(self, **changes):
        self.write(pending_evidence.LIST, json.dumps(
            {"sources": pending_evidence.source_digest(self.root, "HEAD"), **self.table, **changes}))

    def credit(self, *evidence):
        self.write(self.ROWS, json.dumps({"rows": [
            {"status": "accepted", "id": "row", "evidence": evidence, "result": {"record": name}}
            for name in evidence[:1]]}))

    def refusal(self):
        try:
            pending_evidence.check(self.root, self.base)
        except ValueError as error:
            return str(error)
        return ""

    def test_only_a_reviewed_record_under_its_own_path_is_credited(self):
        self.write("docs/new.json", "{}")
        self.credit("out/fixture.json")
        self.assertEqual(self.refusal(), "")
        for name in ("docs/open.json", "./docs/open.json", "docs/../docs/open.json", "docs//open.json",
                     str(self.root / "docs/open.json"), "./out/fixture.json", "docs/new.json", "docs/absent.json"):
            with self.subTest(name=name):
                self.credit("out/fixture.json", name)
                self.assertIn("row credits", self.refusal())
                self.credit()
                self.write(self.GATES, json.dumps({"records": [
                    {"operation": "entry", "gate": "gate", "claim": "claim", "evidence": {name: "a" * 64}}]}))
                self.assertIn("entry gate: claim credits", self.refusal())
                self.write(self.GATES, json.dumps({"records": []}))
        self.assertEqual(self.refusal(), "")

    def test_a_record_on_disk_keeps_an_owner(self):
        self.write(pins.GRAPH, json.dumps(GRAPH))
        self.inventory(pending=[])
        self.assertIn("no step owns them: ['docs/open.json']", self.refusal())
        self.write(pins.GRAPH, json.dumps(GRAPH | {"R1": GRAPH["R1"] | {"outputs": ["docs/open.json"]}}))
        self.inventory(reviewed={k: v for k, v in self.table["reviewed"].items() if k != "out/fixture.json"})
        self.assertIn("no step owns them: ['out/fixture.json']", self.refusal())
        self.write(pins.GRAPH, json.dumps(GRAPH))
        self.write("scripts/evidence-keep.json", json.dumps(self.keep | {"port": ["docs/open.json"]}))
        self.inventory()
        self.assertEqual(self.refusal(), "")
        self.write("scripts/evidence-keep.json", json.dumps(self.keep))
        self.inventory(pending=[])
        (self.root / "docs/open.json").unlink()
        self.assertEqual(self.refusal(), "")

    def edit_and_hold(self, name, text):
        self.write(name, text)
        self.inventory()
        self.commit()
        self.inventory()
        found = self.refusal()
        self.quiet(pending_evidence.hold, self.root, "no run yet", self.base)
        return found

    def test_a_changed_input_or_program_opens_its_step_once(self):
        for name in ("Noctium/New.lean", "runtime/src/new.rs", "runtime/Cargo.lock", "profiles/new.json",
                     "scripts/proofs/emit.py", pins.DRIVER):
            with self.subTest(name=name):
                path = self.root / name
                before = path.read_text() if path.exists() else ""
                text = DRIVER.replace("proof emit ;;", "proof emit --other ;;") if name == pins.DRIVER else before + "\n"
                found = self.edit_and_hold(name, text)
                self.assertIn("run:R1: 1 records of R1 are listed as reviewed, but not shown", found)
                self.assertNotIn("run:R9b", found if name in ("scripts/proofs/emit.py", pins.DRIVER) else "")
                doc = json.loads((self.root / pending_evidence.LIST).read_text())
                self.assertEqual([item["record"] for item in doc["pending"] if item["step"] == "R1"],
                                 ["docs/open.json", "run:R1"])
                self.assertIn("docs/page.md: missing or stale evidence notice. Write this line", self.refusal())
                self.git("reset", "-q", "--hard", self.base)
                self.git("clean", "-qfd")
        for name in ("scripts/proofs/compare.py", "README.md", "scripts/localnet10/stack.mjs"):
            with self.subTest(unrelated=name):
                self.write(name, (self.root / name).read_text() + "\n" if (self.root / name).exists() else "text")
                self.commit()
                self.assertEqual(self.refusal(), "")

    def disclosed(self):
        """Give the page its notice, as the refusal asks, and return what is still refused."""
        self.write("docs/page.md", "[fixture](../out/fixture.json)\n" + pending_evidence.notice("docs/page.md") + "\n")
        doc = json.loads((self.root / pending_evidence.LIST).read_text())
        self.write(pending_evidence.LIST, json.dumps(
            doc | {"reviewed": doc["reviewed"] | {"docs/page.md": self.sha("docs/page.md")}}))
        return self.refusal()

    def test_an_open_step_gives_no_credit_and_stays_open_until_a_run(self):
        self.edit_and_hold("scripts/proofs/emit.py", 'MODEL = "' + "e" * 64 + '"\nCHANGED = True\n')
        self.assertEqual(self.disclosed(), "")
        self.commit()
        self.base = pins.git(self.root, "rev-parse", "HEAD").decode().strip()
        self.credit("out/fixture.json")
        self.assertIn("row credits out/fixture.json, which needs evidence from R1", self.refusal())
        self.credit()
        doc = json.loads((self.root / pending_evidence.LIST).read_text())
        entry = next(item for item in doc["pending"] if item["record"] == "run:R1")
        rest = [item for item in doc["pending"] if item is not entry]
        self.write(pending_evidence.LIST, json.dumps(doc | {"pending": rest}))
        self.assertIn("run:R1", self.refusal())
        for change in ({"step": "R2"}, {"digest": "f" * 64}, {"reason": entry["reason"].replace("1 records", "0 records")},
                       {"record": "run:R2"}):
            with self.subTest(change=change):
                self.write(pending_evidence.LIST, json.dumps(doc | {"pending": [*rest, entry | change]}))
                self.assertIn("run:R", self.refusal())
        self.write(pending_evidence.LIST, json.dumps(doc | {"pending": [*rest, entry, {**entry, "record": "run:R2"}]}))
        self.assertIn("run:R2 does not name an open step", self.refusal())
        self.write(pending_evidence.LIST, json.dumps(doc))
        Renewed.passed(self, "R1")
        self.quiet(pending_evidence.renew, self.root, "R1")
        self.assertIn("run:R1 does not name an open step", self.refusal())
        self.quiet(pending_evidence.hold, self.root, "drop", self.base)
        self.assertNotIn("run:R1", (self.root / pending_evidence.LIST).read_text())
        self.write("docs/page.md", "[fixture](../out/fixture.json)\n")
        doc = json.loads((self.root / pending_evidence.LIST).read_text())
        self.write(pending_evidence.LIST, json.dumps(
            doc | {"reviewed": doc["reviewed"] | {"docs/page.md": self.sha("docs/page.md")}}))
        self.assertEqual(self.refusal(), "")
        self.commit()
        self.edit_and_hold("Noctium/Later.lean", "later")
        self.assertIn("run:R1", (self.root / pending_evidence.LIST).read_text())

    def head(self):
        return pins.git(self.root, "rev-parse", "HEAD").decode().strip()

    def test_an_owner_names_each_path_in_one_form(self):
        for name in ("./docs/open.json", "docs/../docs/open.json", "docs//open.json"):
            with self.subTest(name=name):
                self.write("scripts/evidence-keep.json", json.dumps(self.keep | {"port": [name]}))
                self.assertIn("write each path from the root", self.refusal())


class Pins(Repository):
    def test_every_pinned_file_is_refused_after_a_change_with_its_holder_step_and_command(self):
        self.assertEqual(self.wrong(), set())
        compare = "scripts/proofs/compare.py"
        for path, holders in {
                "proofs/A.lean": {("R3", compare)}, "proofs/B.lean": {("R3", compare)},
                "docs/result.json": {("R3", compare), ("R9b", "scripts/record-pins/live.json")},
                "out/fixture.json": {("R2", "scripts/proofs/build.sh")},
                "Noctium/Base.lean": {("R6-core", pins.CORE)}, "Noctium/Core.lean": {("R6-core", pins.CORE)}}.items():
            before = (self.root / path).read_text()
            for after in (before + " ", None):
                with self.subTest(path=path, after=after):
                    if after is None:
                        (self.root / path).unlink()
                    else:
                        self.write(path, after)
                    self.assertEqual(self.wrong(), {(step, holder, path) for step, holder in holders})
                    for pin in self.found():
                        for part in (path, pin.holder, pin.pinned, f"Step {pin.step} "):
                            self.assertIn(part, str(pin))
                        self.assertIn("--base REV" if pin.step == "R9b" else f"--step {pin.step}", str(pin))
                self.write(path, before)
        self.assertEqual(self.wrong(), set())

    def test_every_digest_is_refused_after_an_edit_or_named_as_not_compared(self):
        names = [pins.CORE, pins.INPUTS, pins.EMISSIONS, "scripts/record-pins/live.json",
                 "scripts/proofs/compare.py", "scripts/proofs/build.sh", "scripts/proofs/emit.py"]
        silent = set()
        for name in names:
            before = (self.root / name).read_text()
            for match in pins.DIGEST.finditer(before):
                self.write(name, before[:match.start()] + "0" * 64 + before[match.end():])
                if not self.wrong():
                    silent.add((name, before[:match.start()].rsplit("\n", 1)[-1].strip()))
            self.write(name, before)
        self.assertEqual(silent, {("scripts/proofs/compare.py", 'LONE = "'), ("scripts/proofs/build.sh", "echo '")})

    def test_a_renamed_file_keeps_a_value_and_loses_a_named_pin(self):
        for name in ("proofs/A.lean", "proofs/B.lean", "Noctium/Base.lean"):
            (self.root / name).rename(self.root / name.replace("/", "/New"))
        self.git("add", "-A")
        self.assertEqual(self.wrong(), {("R3", "scripts/proofs/compare.py", "proofs/A.lean"),
                                        ("R6-core", pins.CORE, "Noctium/Base.lean")})

    def test_the_catalogue_names_the_step_before_the_nearest_command(self):
        rows = json.loads((self.root / pins.INPUTS).read_text())
        self.write(pins.INPUTS, json.dumps([["R4", *row[1:]] for row in rows]))
        self.write("proofs/B.lean", "changed")
        self.assertEqual(self.wrong(), {("R4", "scripts/proofs/compare.py", "proofs/B.lean")})

    def test_a_twin_does_not_hide_a_change_but_a_lost_twin_looks_like_a_rename(self):
        self.write("proofs/Twin.lean", "b")
        self.commit()
        self.write("proofs/B.lean", "changed")
        self.assertEqual(self.wrong(), {("R3", "scripts/proofs/compare.py", "proofs/B.lean")})
        (self.root / "proofs/B.lean").unlink()
        self.assertEqual(self.wrong(), set())

    def test_a_missing_core_row_is_refused(self):
        rows = json.loads((self.root / pins.CORE).read_text())
        self.write(pins.CORE, json.dumps({"Noctium/Core.lean": rows["Noctium/Core.lean"]}))
        self.assertEqual(self.wrong(), {("R6-core", pins.CORE, "Noctium/Base.lean")})
        self.assertIn("does not pin this file", str(self.found()[0]))

    def test_an_older_version_stays_stale_after_more_commits(self):
        for text in ("second", "third"):
            self.write("proofs/B.lean", text)
            self.commit()
            self.assertEqual(self.wrong(), {("R3", "scripts/proofs/compare.py", "proofs/B.lean")})

    def test_a_shallow_checkout_is_refused(self):
        self.write("proofs/B.lean", "second")
        self.commit()
        with tempfile.TemporaryDirectory() as folder:
            subprocess.run(["git", "clone", "-q", "--depth=1", f"file://{self.root}", folder], check=True)
            with self.assertRaisesRegex(ValueError, "full history"):
                pins.scan(Path(folder))


class Renewed(Repository):
    """A new digest counts only after a run of its step or as an open entry."""

    def setUp(self):
        super().setUp()
        self.base = self.head()

    def head(self):
        return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.root, text=True).strip()

    def renew_core(self):
        self.write("Noctium/Base.lean", "new")
        rows = json.loads((self.root / pins.CORE).read_text())
        self.write(pins.CORE, json.dumps(rows | {"Noctium/Base.lean": self.sha("Noctium/Base.lean")}))
        self.commit()

    def passed(self, step, last=None):
        folder = self.root / "build/experiments/evidence-touch"
        self.write(f"build/experiments/evidence-touch/{step}.run/step.log", last or f"completed {step}\n")
        log = folder / f"{step}.run/step.log"
        digest = pins.sha(log.read_bytes())
        (folder / f"{step}.json").write_text(json.dumps({
            "proofHead": self.head(), "log": f"{step}.run/step.log", "sha256": digest,
            "pass": pins.pass_receipt(step, self.head(), digest)}))

    def test_gate_requires_a_matching_pass_and_revision(self):
        self.renew_core()
        step = "R6-core"
        state = pins.Pins(self.root).state(step)

        def record(row):
            self.write(pins.RUNS, json.dumps({step: row}))
            return self.gate(self.base)

        with self.subTest("pins alone"):
            self.assertIn("no run", record({"pins": state}))
        row = dict(commit=self.head(), pins=state, log=pins.sha(b"completed R6-core\n"))
        with self.subTest("no pass"):
            self.assertIn("no run", record(row))
        self.passed(step)
        self.quiet(pending_evidence.renew, self.root, step)
        receipt = f"docs/compatibility/pin-passes/{step}.json"
        passed = json.loads((self.root / receipt).read_text())
        self.assertEqual(record(row), "")
        for path, fields in ((pins.RUNS, row), (receipt, passed)):
            edits = [fields | {"extra": "x"}]
            for key, value in fields.items():
                edits.append(fields | {key: "f" * len(value)})
                edits.append({k: v for k, v in fields.items() if k != key})
            for edit in edits:
                with self.subTest(path=path, edit=edit):
                    self.write(path, json.dumps({step: edit} if path == pins.RUNS else edit))
                    self.assertIn("no run", self.gate(self.base))
            self.write(path, json.dumps({step: row} if path == pins.RUNS else passed))
        self.write(receipt, json.dumps(passed | {"log": "short"}))
        self.assertIn("no run", record(row | {"log": "short"}))
        for commit in ("f" * 40, self.base):
            self.write(receipt, json.dumps(passed | {"commit": commit}))
            self.assertIn("no run", record(row | {"commit": commit}))

    def test_renewal_requires_the_runner_receipt_and_log(self):
        self.renew_core()
        step = "R6-core"
        self.passed(step)
        path = self.root / "build/experiments/evidence-touch/R6-core.json"
        saved = json.loads(path.read_text())
        edits = [saved | {"open": ["pending"]}]
        for key in saved:
            edits.append(saved | {key: "other"})
            edits.append({k: v for k, v in saved.items() if k != key})
        for edit in edits:
            with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, "no passed run"):
                path.write_text(json.dumps(edit))
                pending_evidence.renew(self.root, step)
        path.write_text(json.dumps(saved))
        (path.parent / saved["log"]).write_text("changed\ncompleted R6-core\n")
        with self.assertRaisesRegex(ValueError, "no passed run"):
            pending_evidence.renew(self.root, step)

    def test_matching_touch_beats_old_refresh(self):
        step = "R6-core"
        folder = self.root / "build/experiments"
        for changed in (True, False):
            with self.subTest(changed=changed):
                self.passed(step)
                (folder / "evidence-touch").rename(folder / "evidence-refresh")
                if changed:
                    self.renew_core()
                else:
                    self.write("unrelated.md", "unrelated")
                    self.commit()
                self.passed(step)
                self.quiet(pending_evidence.renew, self.root, step)
                self.assertEqual(json.loads((self.root / pins.RUNS).read_text())[step]["commit"], self.head())
                (folder / "evidence-refresh").rename(folder / f"previous-{changed}")

    def test_a_copied_digest_without_a_run_is_refused_until_it_is_open_or_verified(self):
        self.assertEqual(self.gate(self.base), "")
        self.renew_core()
        for part in ("Noctium/Base.lean: docs/review/core/sources.json now pins", "no run of R6-core", "1 pins need a run"):
            self.assertIn(part, self.gate(self.base))
        self.quiet(pending_evidence.hold, self.root, "no run yet", self.base)
        self.assertEqual(self.gate(self.base), "")
        self.commit()
        self.quiet(pending_evidence.hold, self.root, "again", self.head())
        self.assertEqual(len(json.loads((self.root / pending_evidence.LIST).read_text())["pending"]), 1)
        self.passed("R6-core")
        self.quiet(pending_evidence.renew, self.root, "R6-core")
        self.assertIn("does not name an open pin", self.gate(self.head()))
        self.quiet(pending_evidence.hold, self.root, "drop", self.base)
        self.assertEqual(self.gate(self.base), "")

    def test_an_open_entry_cannot_leave_the_list_without_a_run(self):
        self.renew_core()
        self.quiet(pending_evidence.hold, self.root, "no run yet", self.base)
        self.commit()
        base, doc = self.head(), json.loads((self.root / pending_evidence.LIST).read_text())
        self.write(pending_evidence.LIST, json.dumps(doc | {"pending": []}))
        self.assertIn("no run of R6-core", self.gate(base))

    def test_a_renewal_of_a_stale_open_pin_stays_open(self):
        self.write("Noctium/Base.lean", "new")
        self.quiet(pending_evidence.hold, self.root, "stale", None)
        self.commit()
        base = self.head()
        self.renew_core()
        self.quiet(pending_evidence.hold, self.root, "renewed", base)
        entry, = json.loads((self.root / pending_evidence.LIST).read_text())["pending"]
        self.assertEqual((entry["reason"], entry["digest"]), ("renewed", self.sha("Noctium/Base.lean")))
        self.assertEqual(self.gate(base), "")

    def test_a_run_counts_only_for_the_same_pins_files_and_log(self):
        self.renew_core()
        with self.assertRaisesRegex(ValueError, "no passed run of R6-core"):
            pending_evidence.renew(self.root, "R6-core")
        self.passed("R6-core", "failed\n")
        with self.assertRaisesRegex(ValueError, "no passed run of R6-core"):
            pending_evidence.renew(self.root, "R6-core")
        self.passed("R6-core")
        self.write("Noctium/Core.lean", "import Noctium.Base\nx")
        with self.assertRaisesRegex(ValueError, "do not fit"):
            pending_evidence.renew(self.root, "R6-core")
        rows = json.loads((self.root / pins.CORE).read_text())
        self.write(pins.CORE, json.dumps(rows | {"Noctium/Core.lean": self.sha("Noctium/Core.lean")}))
        with self.assertRaisesRegex(ValueError, "changed after its run"):
            pending_evidence.renew(self.root, "R6-core")

    def test_a_removed_pin_and_a_new_pin_need_a_run(self):
        tool = "scripts/proofs/compare.py"
        text = (self.root / tool).read_text()
        self.write(tool, re.sub('LONE = .*\n', "", text))
        self.assertIn("no longer pins it", self.gate(self.base))
        self.write(tool, text + f'NEW = "{self.sha("Noctium/Core.lean")}"\n')
        self.assertIn("Noctium/Core.lean: scripts/proofs/compare.py now pins", self.gate(self.base))

    def test_a_pin_that_leaves_with_its_file_needs_a_run_or_stays_open(self):
        tool = "scripts/proofs/compare.py"
        text = (self.root / tool).read_text()
        self.write(tool, re.sub("LONE = .*\n", "", text))
        (self.root / "proofs/B.lean").unlink()
        self.assertIn("proofs/B.lean: scripts/proofs/compare.py no longer pins it", self.gate(self.base))
        self.quiet(pending_evidence.hold, self.root, "no run without it", self.base)
        self.assertEqual(self.gate(self.base), "")
        self.commit()
        self.passed("R3")
        self.quiet(pending_evidence.renew, self.root, "R3")
        self.quiet(pending_evidence.hold, self.root, "drop", self.base)
        self.assertEqual(json.loads((self.root / pending_evidence.LIST).read_text())["pending"], [])
        self.assertEqual(self.gate(self.base), "")

    def test_an_open_pin_cannot_leave_after_its_file_is_gone(self):
        (self.root / "proofs/B.lean").unlink()
        self.quiet(pending_evidence.hold, self.root, "file is gone", self.base)
        self.commit()
        base, tool = self.head(), "scripts/proofs/compare.py"
        self.write(tool, re.sub("LONE = .*\n", "", (self.root / tool).read_text()))
        doc = json.loads((self.root / pending_evidence.LIST).read_text())
        self.write(pending_evidence.LIST, json.dumps(doc | {"pending": []}))
        self.assertIn("proofs/B.lean: scripts/proofs/compare.py no longer pins it", self.gate(base))

    def test_an_earlier_name_of_a_pinned_file_is_no_removal(self):
        (self.root / "Noctium/Base.lean").rename(self.root / "Noctium/Root.lean")
        self.write("Noctium/Core.lean", "import Noctium.Root\n")
        self.write(pins.CORE, json.dumps({name: self.sha(name) for name in ("Noctium/Root.lean", "Noctium/Core.lean")}))
        self.commit()
        base = self.head()
        self.write("Noctium/Root.lean", "new")
        self.write(pins.CORE, json.dumps({name: self.sha(name) for name in ("Noctium/Root.lean", "Noctium/Core.lean")}))
        found = self.gate(base)
        self.assertIn("Noctium/Root.lean: docs/review/core/sources.json now pins", found)
        self.assertNotIn("Noctium/Base.lean", found)

    def test_a_moved_holder_keeps_its_pins(self):
        (self.root / "scripts/proofs/compare.py").rename(self.root / "scripts/proofs/moved.py")
        self.write(pins.INPUTS, (self.root / pins.INPUTS).read_text().replace("compare.py", "moved.py"))
        self.write(pins.DRIVER, DRIVER.replace("proof compare", "proof moved"))
        self.commit()
        self.assertEqual(self.gate(self.base), "")

    def test_the_pull_request_names_the_pin_before_the_changed_inventory(self):
        self.write("Noctium/Base.lean", "changed")
        self.commit()
        text = self.gate(self.base, sources=False)
        for part in ("Noctium/Base.lean", pins.CORE, "Step R6-core", "--touched HEAD --step R6-core",
                     "review the evidence inventory"):
            self.assertIn(part, text)


class Tables(Repository):
    """A table that cannot be read as pins is a fault that no entry can open."""

    def refused(self, name, text, words):
        before = (self.root / name).read_text()
        self.write(name, text)
        message = self.gate()
        self.assertIn(words, message)
        self.assertIn("cannot be open", message)
        self.quiet(pending_evidence.hold, self.root, "try", None)
        self.assertIn("cannot be open", self.gate())
        self.write(name, before)
        self.write(pending_evidence.LIST, json.dumps({"sources": "same", "reviewed": {}, "pending": []}))

    def test_a_short_digest_and_an_unknown_path_in_the_comparator_list(self):
        rows = json.loads((self.root / pins.CORE).read_text())
        base = rows["Noctium/Base.lean"]
        self.refused(pins.CORE, json.dumps(rows | {"Noctium/Base.lean": base[:-1]}), "is not a SHA-256 digest")
        self.refused(pins.CORE, json.dumps({"Noctium/Core.lean": rows["Noctium/Core.lean"], "Noctium/Typo.lean": base}),
                     "Noctium/Typo.lean")

    def test_a_repeated_key_is_refused_in_every_pin_table(self):
        for name in (pins.CORE, pins.EMISSIONS, pins.GRAPH, "scripts/record-pins/live.json"):
            before = (self.root / name).read_text()
            key = next(iter(json.loads(before)))
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, f"duplicate evidence field: {key}"):
                self.write(name, before.replace("{", f'{{"{key}": "not-a-digest", ', 1))
                self.found()
            self.write(name, before)
        tool = "scripts/proofs/compare.py"
        self.write(tool, (self.root / tool).read_text().replace("{", '{"proofs/A.lean": "not-a-digest", ', 1))
        self.assertIn("proofs/A.lean: scripts/proofs/compare.py is broken here, the table has this key more than once",
                      self.gate())

    def test_a_malformed_driver_pin(self):
        holder, driver = "scripts/proofs/run-native-assurance.py", "runtime/tests/driver.rs"
        self.write(driver, "rust")
        self.write(holder, f'PINS = {{"suite": {{"driver.rs": "{self.sha(driver)}"}}}}\n')
        self.commit()
        self.assertEqual(self.gate(), "")
        for change, words in ((self.sha(driver)[:-1], "is not a SHA-256 digest"), ("", "is not a SHA-256 digest")):
            text = (self.root / holder).read_text().replace(self.sha(driver), change)
            if change:
                self.refused(holder, text, words)
        self.refused(holder, (self.root / holder).read_text().replace("driver.rs", "other.rs"), "runtime/tests/other.rs")

    def test_every_field_of_the_catalogues(self):
        row = json.loads((self.root / pins.INPUTS).read_text())[0]
        for index, value in enumerate(("R99", "proofs/Typo.lean", "a" * 63, "scripts/proofs/absent.py")):
            self.refused(pins.INPUTS, json.dumps([[*row[:index], value, *row[index + 1:]]]), value)
        self.refused(pins.INPUTS, json.dumps([row[:3]]), "is not a step, a path")
        case = json.loads((self.root / pins.EMISSIONS).read_text())
        for old, new in (('"proofs/Case.lean"', '"proofs/Gone.lean"'), ("e" * 64, "e" * 63), ("emit.py", "absent.py")):
            self.refused(pins.EMISSIONS, json.dumps(case).replace(old, new), "is broken here")

    def test_a_named_constant_and_a_mixed_table(self):
        tool = "scripts/proofs/compare.py"
        text = (self.root / tool).read_text()
        self.refused(tool, text + 'MODEL_SHA256 = "' + "a" * 60 + '"\n', "MODEL_SHA256")
        self.refused(tool, text.replace(f'"{self.sha("docs/result.json")}"', '"short"'), "docs/result.json")
        self.refused(tool, text.replace("}", ', "proofs/B.lean": "todo"}'), "proofs/B.lean")

    def test_a_historical_pin_is_not_sent_to_an_edit(self):
        holder, = pins.HISTORICAL
        self.write("runtime/Cargo.toml", "old")
        self.write(holder, f'PINS = {{"runtime/Cargo.toml": "{self.sha("runtime/Cargo.toml")}"}}\n')
        self.commit()
        self.write("runtime/Cargo.toml", "new")
        pin, = self.found()
        self.assertIn("keep the digest", str(pin))
        self.assertIn("publicationInputMatches", str(pin))
        self.assertNotIn("correct the digest", str(pin))


class OpenEntries(Repository):
    def test_each_field_of_an_open_pin_is_checked(self):
        self.write("proofs/B.lean", "changed")
        self.quiet(pending_evidence.hold, self.root, "not renewed", None)
        doc = json.loads((self.root / pending_evidence.LIST).read_text())
        self.assertEqual(self.gate(), "")
        row, = doc["pending"]
        for change, message in (({"digest": "c" * 64}, "pending record changed"), ({"step": "R4"}, "wrong renewal"),
                                ({"record": "pin:tool.py#other@123"}, "proofs/B.lean: scripts/proofs/compare.py pins"),
                                ({"reason": " "}, "invalid pending"), ({"extra": "x"}, "invalid pending")):
            with self.subTest(change=change):
                self.write(pending_evidence.LIST, json.dumps(doc | {"pending": [row | change]}))
                try:
                    self.assertIn(message, self.gate())
                except ValueError as error:
                    self.assertIn(message, str(error))
        with self.assertRaisesRegex(ValueError, "needs a reason"):
            pending_evidence.hold(self.root, " ")

    def test_a_stale_pin_is_no_growth_without_a_source_change(self):
        pending_evidence.growth({}, {"pin:tool.py#path@123": {}}, True)


class Touched(Repository):
    def reached(self, *names):
        full, checks = touch.reached(self.root, set(names))
        return full, {name.removeprefix("step:") for name in checks} - {"R4", "R16-quick"}

    def test_a_change_reaches_the_steps_that_name_it(self):
        self.write("guide.md", "x")
        self.write("Main.lean", "x")
        self.assertEqual(self.reached("scripts/proofs/compare.py"), ("", {"R3"}))
        self.assertEqual(self.reached("out/fixture.json"), ("", {"R1"}))
        self.assertEqual(self.reached("guide.md"), ("", set()))
        self.assertEqual(self.reached("scripts/proofs/live.py", "Main.lean"), ("", {"R9b", "R2"}))
        self.assertEqual(touch.reached(self.root, set()), ("", {}))
        self.assertEqual(touch.later(GRAPH, {"R1"}), set(GRAPH) - {"R1"})

    def test_an_unknown_file_and_a_changed_graph_reach_every_step(self):
        self.write("new.bin", "x")
        for name, reason in (("new.bin", "no rule covers new.bin"), (pins.GRAPH, "decides"), ("lean-toolchain", "decides")):
            full, steps = self.reached(name)
            self.assertIn(reason, full)
            self.assertEqual(steps, set(GRAPH) - {"R4", "R16-quick"})

    def test_the_full_run_rule_is_shared_and_doubts_everything(self):
        for name in ("a.txt", "Noctium/unknown.cfg", "site/tool.js"):
            self.write(name, "x")
        self.assertEqual(touch.full_reason(self.root, {"Noctium/Base.lean"}, set()), "")
        self.assertEqual(touch.full_reason(self.root, {"a.txt"}, {"a.txt"}), "")
        for name, reason in (("a.txt", "no rule covers"), ("proofs/lost.lean", "is gone"), ("x/Cargo.lock", "decides"),
                             ("sdk/a/package-lock.json", "decides"), ("scripts/code_rules/uv.lock", "decides"),
                             ("scripts/proofs/pin_review.py", "decides"), ("scripts/run-python-tests.py", "decides"),
                             ("scripts/impact.py", "decides"), (".github/workflows/x.yml", "decides"),
                             ("a/tsconfig.test.json", "decides"), ("scripts/run-native-checks.py", "decides"),
                             ("scripts/check-lean.sh", "decides"), ("Noctium/unknown.cfg", "no rule"),
                             ("site/tool.js", "no rule")):
            with self.subTest(name=name):
                self.assertIn(reason, touch.full_reason(self.root, {name}, set()))
                self.assertIn(name, touch.full_reason(self.root, {name}, set()))
        self.write("guide.md", "x")
        self.assertEqual(touch.full_reason(self.root, {"guide.md"}, set()), "")

    def test_short_steps_fit_the_limit_together_with_all_producers(self):
        order, tools = list(GRAPH), GRAPH | {"R1": GRAPH["R1"] | {"tools": ["compiler"]}}
        self.assertEqual(touch.choose(tools, order, {"R3"}, 60)[0], ["R1", "R2", "R3"])
        self.assertEqual(touch.choose(tools, order, {"R3"}, 59)[0], [])
        self.assertEqual(touch.choose(tools, order, {"R6-core", "R2"}, 40)[0], ["R1", "R2", "R6-core"])
        self.assertIn("R1 (needs NOCTIUM_ABSENT)", touch.choose(
            tools | {"R1": tools["R1"] | {"requires": ["NOCTIUM_ABSENT"]}}, order, {"R3"}, 60)[1]["R3"])
        chosen, why = touch.choose(GRAPH, order, set(GRAPH), 60)
        self.assertEqual(chosen, ["R1", "R2", "R6-core"])
        for name, words in (("R3", "30 s with its producers"), ("R4", "longer than"), ("R9b", "ledger"),
                            ("R16-quick", "no measured time")):
            self.assertIn(words, why[name])
        self.assertEqual(touch.choose(GRAPH, order, {"R4"}, None)[0], ["R4"])
        quick = GRAPH | {"R16-quick": GRAPH["R16-quick"] | {"seconds": "1"}}
        self.assertEqual(touch.choose(quick, order, {"R1", "R16-quick"}, 10)[0], ["R1"])
        for field, reason in (({"not_run": "decision"}, "decision"), ({"measures": True}, "measurement"),
                              ({"requires": ["NOCTIUM_ABSENT"]}, "NOCTIUM_ABSENT")):
            self.assertIn(reason, touch.obstacle("R3", GRAPH["R3"] | field, 60))

    def test_a_named_product_counts_as_a_producer(self):
        bodies = {"R16-quick": 'cat "$work/../R2.current/model"', "R3": "echo $NOCTIUM_REPLAY_FIXTURE"}
        graph = GRAPH | {"R4": GRAPH["R4"] | {"after": ["R2"]}, "R5": {"after": [], "outputs": []},
                         "R3": GRAPH["R3"] | {"after": ["R5"]}}
        self.assertIn("R2", touch.producers(graph, bodies, "R16-quick"))
        self.assertIn("R5", touch.producers(graph, bodies, "R3"))

    def refresh(self, script):
        def changed():
            return set(subprocess.check_output(["git", "ls-files", "-mo", "--exclude=build"], cwd=self.root,
                                               text=True).splitlines())

        def step_command(name, node, helpers, work, board):
            return ["bash", "-c", script, "step", name, str(work)], dict(os.environ)

        return {"ROOT": self.root, "step_command": step_command, "changed": changed, "Board": evidence_overlap.Board,
                "git": lambda *args: subprocess.check_output(["git", *args], cwd=self.root, text=True).strip(),
                "save": lambda path, data: path.write_text(json.dumps(data))}

    def execute(self, script, limit=20, chosen=("R1",), graph=GRAPH):
        output = io.StringIO()
        with redirect_stdout(output):
            code = touch.Runs(self.refresh(script), graph, None, None, limit, {}).run(chosen)
        return code, output.getvalue()

    def test_a_dirty_checkout_is_refused_before_any_step(self):
        for name, new in (("proofs/B.lean", False), ("notes.txt", True)):
            self.write(name, "my edit")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "commit your edits first.*" + name):
                self.execute(f'echo started > build/ran; echo lost > {name}; echo "completed $1"')
            self.assertEqual((self.root / name).read_text(), "my edit")
            self.assertFalse((self.root / "build/ran").exists())
            (self.root / name).unlink() if new else self.git("checkout", "-q", ".")

    def test_a_later_step_cannot_change_what_an_earlier_step_wrote(self):
        graph = GRAPH | {"R6-core": GRAPH["R6-core"] | {"overlap": []}}
        code, text = self.execute('echo "$1" > out/fixture.json; echo "completed $1"', chosen=("R1", "R6-core"), graph=graph)
        self.assertEqual(code, 1)
        self.assertIn("R6-core\tFAILED", text)
        self.assertIn("undeclared writes ['out/fixture.json']", text)
        self.assertEqual((self.root / "out/fixture.json").read_text(), "R1\n")

    def test_consumers_wait_for_a_passed_producer(self):
        graph = {name: node | {"overlap": []} for name, node in GRAPH.items()}
        graph["R1"]["tools"] = ["compiler"]
        for chosen, first in ((("R1", "R6-core"), "R1\tFAILED"), (("R6-core",), "")):
            code, text = self.execute('[ "$1" != R1 ] || exit 1; echo ran > build/ran; echo "completed $1"',
                                      chosen=chosen, graph=graph)
            self.assertEqual(code, 1)
            self.assertIn(first, text)
            self.assertIn("R6-core\tNOT RUN\t0\tneeds R1", text)
            self.assertFalse((self.root / "build/ran").exists())

    def test_no_step_starts_after_the_deadline(self):
        graph = {name: node | {"overlap": []} for name, node in GRAPH.items()}
        began = time.monotonic()
        code, text = self.execute('echo "$1" >> build/ran; sleep 3', limit=0.5, chosen=("R1", "R3x", "R6-core"),
                                  graph=graph | {"R3x": {"after": [], "outputs": [], "overlap": []}})
        self.assertLess(time.monotonic() - began, 2.5)
        self.assertEqual(code, 1)
        self.assertEqual((self.root / "build/ran").read_text(), "R1\n")
        self.assertEqual(text.count("the time limit is over"), 2)

    def test_a_step_gets_only_the_time_that_is_left(self):
        given = []

        def launch(command, root, env, log, limit):
            log.write_text("")
            given.append(limit)

        with patch.object(touch, "launch", launch):
            self.execute("", limit=0.5)
        self.assertEqual(len(given), 1)
        self.assertLessEqual(given[0], 0.5)

    def test_each_outcome_of_a_run_has_its_own_state(self):
        for script, code, words in (
                ('echo x > out/fixture.json; echo "completed $1"', 0, "PASS"),
                ("true", 1, "no output"), ("echo wrong; exit 3", 1, "FAILED"), ("echo 'completed R7'", 1, "FAILED"),
                ("exit 78", 78, "REVIEW"), ('mkdir "$2/review-pins"; touch "$2/review-pins/a.diff"; echo "completed $1"',
                                            78, "REVIEW"),
                ('echo x > stray; echo "completed $1"', 1, "undeclared writes ['stray']")):
            with self.subTest(script=script):
                found, text = self.execute(script)
                self.assertEqual(found, code)
                self.assertIn(words, text)
                saved = self.root / "build/experiments/evidence-touch/R1.json"
                self.assertEqual(saved.is_file(), words == "PASS")
                if words == "PASS":
                    checkpoint = json.loads(saved.read_text())
                    self.assertEqual(checkpoint["pass"], {"step": "R1", "result": "PASS",
                                     "commit": checkpoint["proofHead"], "log": checkpoint["sha256"]})
                self.git("checkout", "-q", ".")
                (self.root / "stray").unlink(missing_ok=True)

    def test_a_failure_names_the_parents_whose_records_are_old(self):
        self.assertIn("records of R1 were not renewed", self.execute("exit 1", chosen=("R6-core",))[1])

    def test_the_limit_stops_a_step_and_its_children(self):
        marker = self.root / "build/late"
        code, text = self.execute(f"(sleep 3; touch {marker}) & wait", limit=1)
        self.assertEqual(code, 1)
        self.assertIn("STOPPED", text)
        time.sleep(2.5)
        self.assertFalse(marker.exists())

    def test_a_step_that_needs_a_clean_tree_waits_for_a_commit(self):
        code, text = self.execute('echo x > out/fixture.json; echo "completed $1"', chosen=("R1", "R6-core"))
        self.assertEqual(code, 1)
        self.assertIn("R6-core\tNOT RUN", text)

    def listed(self, base="HEAD", only=None):
        output = io.StringIO()
        graph = GRAPH | {"R1": GRAPH["R1"] | {"tools": ["compiler"]}, "R6-core": GRAPH["R6-core"] | {"seconds": "5 estimate"}}
        with redirect_stdout(output):
            touch.touched(self.refresh("exit 1"), graph, list(GRAPH), None, None, base, 300, only, True)
        return output.getvalue()

    def test_the_list_names_every_pin_and_every_producer_with_its_time(self):
        self.write("Noctium/Base.lean", "new")
        rows = json.loads((self.root / pins.CORE).read_text())
        self.write(pins.CORE, json.dumps(rows | {"Noctium/Base.lean": self.sha("Noctium/Base.lean")}))
        for index in range(4):
            self.write(f"proofs/S{index}.lean", str(index))
        table = {f"proofs/S{index}.lean": self.sha(f"proofs/S{index}.lean") for index in range(4)}
        self.write("scripts/proofs/build.sh", (self.root / "scripts/proofs/build.sh").read_text()
                   + "".join(f"# {pin}  {path}\n" for path, pin in table.items()))
        self.commit()
        for index in range(4):
            self.write(f"proofs/S{index}.lean", "changed")
        text = self.listed("HEAD~1")
        self.assertIn(f"R6-core\tunverified\tNoctium/Base.lean\t{pins.CORE}", text)
        self.assertIn(f"R6-core\tfits\tNoctium/Core.lean\t{pins.CORE}", text)
        for index in range(4):
            self.assertIn(f"R2\tstale\tproofs/S{index}.lean\tscripts/proofs/build.sh", text)
        text = self.listed(only="R3")
        for row in ("R1\t10\truns\tproducer of a chosen step", "R2\t20\truns\tproducer of a chosen step", "R3\t30\truns"):
            self.assertEqual(text.count(row), 1, text)
        self.assertIn("R6-core\t5 estimate\truns", self.listed(only="R6-core"))


class DryStart(Repository):
    def start(self, graph=GRAPH, driver=DRIVER, tools=None, owners=None, structure=(), nearest=None):
        plenty = type("Disk", (), {"free": 10 ** 12})
        with patch.object(dry, "machine", return_value=[]), patch.object(dry, "OWN_CHECKS", {}), \
                patch.object(dry, "pin_states", return_value=({}, {})), \
                patch("shutil.disk_usage", return_value=plenty):
            faults, stops = dry.start(self.root, graph, driver, structure, tools or {name: {} for name in graph},
                                      self.root, owners or {}, nearest or (lambda path: "R1"))
        return {(name, line) for name, lines in faults.items() for line in lines if name != "refresh"}, stops

    def refuse(self, words, step, **changes):
        found, _ = self.start(**changes)
        self.assertEqual({name for name, _ in found}, {step}, found)
        self.assertIn(words, " ".join(line for _, line in found))

    def test_a_right_graph_starts(self):
        self.assertEqual(self.start()[0], set())

    def test_missing_and_broken_programs(self):
        for name, step in (("compare.py", "R3"), ("build.sh", "R2")):
            path = self.root / "scripts/proofs" / name
            before = path.read_text()
            path.unlink()
            self.refuse("does not exist", step)
            path.write_text("if (\n")
            self.refuse(name, step)
            path.write_text(before)

    def test_products_need_a_declared_parent(self):
        for field in ({"after": ["R1"]}, ):
            self.refuse("not among the steps before it", "R3", graph=GRAPH | {"R3": GRAPH["R3"] | field})
        self.refuse("does not declare that product", "R3", graph=GRAPH | {"R2": GRAPH["R2"] | {"products": ["other"]}})
        self.refuse("which is not a step", "R3", driver=DRIVER.replace("R2.current", "R7.current"))

    def test_named_writes_need_a_declared_output(self):
        self.refuse("writes scripts/record-pins/live.json", "R9b", graph=GRAPH | {"R9b": GRAPH["R9b"] | {"outputs": []}},
                    nearest=lambda path: "R9b")
        self.refuse("writes docs/result.json", "R9b", owners={"live": ("docs/result.json",)})
        for line, path in (('cp "$work/a.json" "$D/"', "docs/development/a.json"),
                           ('cp "$work/a.json" "$work/b.json" tests/', "tests/b.json"),
                           ("publish finality proof x", "docs/development/finality.json")):
            with self.subTest(line=line):
                self.refuse(f"writes {path}", "R4", driver=DRIVER.replace("  R4)\n    true ;;", f"  R4)\n    {line} ;;"))

    def test_a_cargo_build_without_its_declaration(self):
        tools = {name: {} for name in GRAPH} | {"R3": {"cargo": {"scripts/proofs/compare.py"}}}
        if evidence_overlap.SANDBOX.is_file():
            self.refuse('Declare "cargo"', "R3", tools=tools)
        with patch.object(evidence_overlap, "SANDBOX", self.root / "no-sandbox"):
            self.refuse("missing cargo overlap", "R3", tools=tools)
        self.assertEqual(self.start(tools=tools, graph=GRAPH | {"R3": GRAPH["R3"] | {"overlap": ["cargo"]}})[0], set())

    def test_a_missing_image_compact_tool_or_helper_is_a_fault(self):
        folder = self.root / "bin"
        self.write("scripts/noctium-dev-env.sh", f'PATH="{folder}:$PATH"\n')
        self.write("scripts/compact_tools.py", 'import os\nif "COMPACTC" not in os.environ:\n'
                   '    raise SystemExit("no pinned COMPACTC")\n')
        listed = ["one@sha256:1", "two@sha256:2", "three@sha256:3", "four@sha256:4"]
        self.write("bin/node", "#!/bin/sh\nprintf '%s\\n' " + " ".join(listed) + "\n")
        self.write("bin/docker", '#!/bin/sh\n[ "$3" != "$MISSING" ]\n')
        for name in ("node", "docker"):
            (folder / name).chmod(0o755)
        with patch.object(dry.proving_parameters, "wrong_files", return_value=[]):
            for image in listed:
                with patch.dict(os.environ, MISSING=image, COMPACTC="given", PATH=f"{folder}:{os.environ['PATH']}"):
                    found = list(dry.machine(self.root))
                self.assertEqual([line for line in found if line.startswith("image")],
                                 [f"image {image} is not on this machine"])
                self.assertIn("no pinned COMPACTC", found)
        for name in ("heavy.py", "ledger.py", "batch19/one.py", "batch19/two.py"):
            self.write(f"helpers/{name}", name)
        driver = "".join(f'      {self.sha(f"helpers/batch19/{name}.py")} "$helpers/batch19/{name}.py" \\\n'
                         for name in ("one", "two"))
        helpers = self.root / "helpers"
        self.assertEqual(list(dry.helper_faults(driver, helpers)), [])
        for name in ("heavy.py", "ledger.py", "batch19/one.py", "batch19/two.py"):
            text = (helpers / name).read_text()
            (helpers / name).unlink()
            self.assertIn(f"{name} is missing", " ".join(dry.helper_faults(driver, helpers)))
            (helpers / name).write_text("changed" if "/" in name else text)
            self.assertEqual("does not have the digest" in " ".join(dry.helper_faults(driver, helpers)), "/" in name)
            (helpers / name).write_text(text)

    def test_only_an_explicit_review_outcome_is_a_stop(self):
        self.write("scripts/own.py", "import absent_module\n")
        faults, stops = dry.own_check(self.root, ["scripts/own.py"])
        self.assertIn("ModuleNotFoundError", " ".join(faults))
        self.assertEqual(stops, [])
        for text, stopped in (("The source part is not signed. Run it.", True),
                              ("The signed source part does not fit this checkout: x", True),
                              ("The registry is gone", False)):
            self.write("scripts/own.py", f"raise SystemExit({text!r})\n")
            faults, stops = dry.own_check(self.root, ["scripts/own.py"])
            self.assertEqual((bool(faults), bool(stops)), (not stopped, stopped))
        self.write("scripts/own.py", "raise SystemExit(3)\n")
        self.assertEqual(dry.own_check(self.root, ["scripts/own.py"]), (["scripts/own.py: exit 3"], []))

    def test_inputs(self):
        node = {"requires": ["TOOL", "TOOL_SHA256"], "review_inputs": ["MODEL_SHA256"]}
        self.assertEqual(dry.inputs(node, False), ([], ["needs TOOL", "needs TOOL_SHA256", "needs MODEL_SHA256"]))
        self.assertEqual(dry.inputs(node, True), (["needs TOOL", "needs TOOL_SHA256"], ["needs MODEL_SHA256"]))
        file = self.root / "proofs/A.lean"
        right = {"TOOL": str(file), "TOOL_SHA256": self.sha("proofs/A.lean"), "MODEL_SHA256": "a" * 64}
        for change, words in (({}, ""), ({"TOOL": str(self.root / "absent")}, "does not exist"),
                              ({"TOOL_SHA256": "0" * 64}, "does not have the digest"),
                              ({"MODEL_SHA256": "short"}, "is not a digest")):
            with self.subTest(change=change), patch.dict(os.environ, right | change):
                self.assertIn(words, " ".join(dry.inputs(node, True)[0]))
                self.assertEqual(bool(dry.inputs(node, True)[0]), bool(words))

    def test_structure_and_pin_faults_reach_the_report(self):
        def broken():
            raise ValueError("unmatched steps")

        with patch.object(dry, "machine", return_value=["docker is not on PATH"]), patch.object(
                dry, "OWN_CHECKS", {"R3": ["-c", "raise SystemExit('own check')"]}), patch.object(
                dry, "pin_states", return_value=({"R3": ["stale pin"], "R99": ["lost"]}, {"R1": ["open pin"]})):
            faults, stops = dry.start(self.root, GRAPH, DRIVER, [(broken,)], {name: {} for name in GRAPH}, self.root, {},
                                       lambda path: "R1")
        output = io.StringIO()
        with redirect_stdout(output):
            self.assertEqual(dry.report(GRAPH, faults, stops), 1)
        for line in ("refresh\tFAULT\tunmatched steps", "refresh\tFAULT\tdocker", "R3\tFAULT\tstale pin", "own check",
                     "R99\tFAULT\tlost", "R1\tSTOP\topen pin", "R4\tREADY", "ledger.py is missing"):
            self.assertIn(line, output.getvalue())
        with redirect_stdout(io.StringIO()):
            self.assertEqual(dry.report(GRAPH, {}, {"R1": ["open pin"]}), 0)

    def test_the_real_graph_declares_each_named_write_product_and_program(self):
        graph = json.loads((ROOT / pins.GRAPH).read_bytes())
        bodies = evidence_overlap.commands((ROOT / pins.DRIVER).read_text())
        plan = evidence_overlap.Overlap(graph, lambda name: set())
        from record_pins import OWNERS
        self.assertEqual(graph.keys(), bodies.keys())
        for name, body in bodies.items():
            with self.subTest(name):
                self.assertEqual([*dry.writes(graph[name], body, OWNERS),
                                  *dry.order(name, body, graph, plan.before(name))], [])
        self.assertIn("proof check-core-promises", re.sub(r"\s+", " ", bodies["R6-core"]))

    def test_each_removed_declaration_of_the_real_graph_is_named(self):
        import evidence_resources as resources
        graph = json.loads((ROOT / pins.GRAPH).read_bytes())
        driver = (ROOT / pins.DRIVER).read_text()
        files = subprocess.check_output(["git", "ls-files"], cwd=ROOT, text=True).splitlines()
        found = resources.inventory(ROOT, driver, files)
        nearest = dry.writer_of(ROOT, graph, driver, files)
        self.assertEqual(list(dry.declarations(ROOT, graph, found, nearest)), [])
        path = "tests/compact/FixedByteIndexDiagnostic.expected.json"
        self.assertEqual(list(dry.declarations(ROOT, graph | {"R7-b": graph["R7-b"] | {"outputs": []}}, found, nearest)),
                         [("R7-b", f"writes {path}, which no step declares as its output")])
        silent = set()
        for name, node in graph.items():
            if "tree" in node.get("overlap", ()):
                changed = node | {"overlap": [tag for tag in node["overlap"] if tag != "tree"]}
                lines = [line for step, line in dry.declarations(ROOT, graph | {name: changed}, found, nearest)
                         if step == name]
                if not any("declare tree" in line for line in lines):
                    silent.add(name)
        self.assertEqual(silent, {"R6-a4"})
        kept = set(json.loads((ROOT / "scripts/evidence-keep.json").read_bytes())["port"])
        from record_pins import OWNERS
        bodies = evidence_overlap.commands(driver)
        silent = {name for name, node in graph.items() for path in node["outputs"]
                  if path not in kept and not path.startswith(pins.RECORDS)
                  and path not in dry.written(bodies[name], OWNERS)}
        self.assertEqual(silent, {"R5", "R9d-Private-claim", "R12", "R16-pending", "R16-site"})


class Workflow(unittest.TestCase):
    @staticmethod
    def starts(text, changed):
        """Say whether a pull request with these files starts a workflow."""
        block = re.search(r"^  pull_request:\n((?:    .*\n)*)", text, re.M)
        if not block:
            return False
        rules = [line.strip()[2:].strip("'") for line in block[1].splitlines() if line.strip().startswith("- ")]

        def fits(name):
            return any(re.fullmatch(re.escape(rule).replace(r"\*\*/", "(?:.*/)?").replace(r"\*\*", ".*").replace(
                r"\*", "[^/]*"), name) for rule in rules)

        if "paths-ignore:" in block[1]:
            return not all(fits(name) for name in changed)
        return "paths:" not in block[1] or any(fits(name) for name in changed)

    @staticmethod
    def compares_pins(text):
        """Whether a step runs the pin check, alone or as the job `pins` of the required checks."""
        return re.search(r"^ +(?:- run: |run: )?python3 -B scripts/(?:pending_evidence\.py(?: |$)"
                         r"|required-checks\.py (?:links )?pins(?: |$))", text, re.M) is not None

    def test_only_a_step_that_compares_pins_counts(self):
        text = (ROOT / ".github/workflows/evidence-pins.yml").read_text()
        self.assertTrue(self.compares_pins(text))
        for other in ("required-checks.py", "required-checks.py links", "required-checks.py pinsx"):
            with self.subTest(command=other):
                changed = text.replace("required-checks.py pins", other)
                self.assertNotEqual(changed, text)
                self.assertFalse(self.compares_pins(changed))
        self.assertFalse(self.compares_pins("    paths:\n      - 'scripts/pending_evidence.py'\n"))

    def test_text_only_and_factory_only_changes_start_the_pin_check(self):
        texts = {path.name: path.read_text() for path in (ROOT / ".github/workflows").glob("*.yml")}
        gates = [text for text in texts.values() if self.compares_pins(text)]
        for changed in (["docs/README.md"], ["scripts/check-factory-ci-scope.py"], ["Noctium/IR.lean"]):
            with self.subTest(changed=changed):
                self.assertTrue(any(self.starts(text, changed) for text in gates))
        self.assertFalse(self.starts(texts["ci.yml"], ["docs/README.md"]))
        self.assertTrue(self.starts(texts["ci.yml"], ["Noctium/IR.lean"]))


if __name__ == "__main__":
    unittest.main()
