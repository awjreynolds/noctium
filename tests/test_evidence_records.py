"""Check the whole evidence check of a pull request: owners, credit and open steps."""
import json
from pathlib import Path
import sys
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "scripts")]
import evidence_pins as pins
import pending_evidence
from tests.evidence_repository import DRIVER, GRAPH, Repository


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
        self.base = self.head()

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
        self.base = self.head()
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
        self.passed("R1")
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

    def test_an_owner_names_each_path_in_one_form(self):
        for name in ("./docs/open.json", "docs/../docs/open.json", "docs//open.json"):
            with self.subTest(name=name):
                self.write("scripts/evidence-keep.json", json.dumps(self.keep | {"port": [name]}))
                self.assertIn("write each path from the root", self.refusal())


if __name__ == "__main__":
    unittest.main()
