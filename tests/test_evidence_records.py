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
        self.write("docs/open.json", '{"run": 0}')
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
            {**self.table, **changes}))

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

    def test_a_deleted_program_and_a_cargo_example_open_their_step(self):
        driver = DRIVER.replace("proof emit ;;", "proof emit\n    cargo run --example demo --example many ;;")
        for name in ("runtime/examples/demo.rs", "runtime/examples/many/part.rs", "runtime/examples/other.rs"):
            self.write(name, "old")
        self.write(pins.DRIVER, driver)
        self.commit()
        self.base = self.head()
        self.assertEqual(self.refusal(), "")
        for name, opens in (("runtime/examples/demo.rs", True), ("runtime/examples/many/part.rs", True),
                            ("runtime/examples/other.rs", False)):
            for text in ("new", None):
                with self.subTest(name=name, text=text):
                    self.write(name, text) if text else (self.root / name).unlink()
                    self.assertEqual("run:R1" in self.refusal(), opens)
                    self.write(name, "old")
        (self.root / "scripts/proofs/emit.py").unlink()
        self.write(pins.EMISSIONS, "{}")
        self.assertIn("run:R1", self.refusal())

    def renewed_on_a_branch(self, run):
        """Review an open record on one branch, change a source on the other, and join them."""
        self.write("docs/page.md", "[fixture](../out/fixture.json)\n" + pending_evidence.notice("docs/page.md") + "\n")
        live = "scripts/record-pins/live.json"
        row, *others = [{"record": name, "step": step, "reason": "no run", "digest": self.sha(name)}
                        for name, step in (("out/fixture.json", "R1"), ("docs/page.md", "R1"), (live, "R9b"))]
        reviewed = {self.REPLAY: self.table["reviewed"][self.REPLAY]}
        self.inventory(reviewed=reviewed, pending=[*self.table["pending"], row, *others])
        self.commit()
        start = self.base = self.head()
        self.assertEqual(self.refusal(), "")
        self.git("checkout", "-q", "-b", "source")
        self.write("Noctium/New.lean", "new")
        self.commit()
        source = self.head()
        self.assertEqual(self.refusal(), "")
        self.git("checkout", "-q", "-b", "record", start)
        run(self)
        self.inventory(reviewed=reviewed | {"out/fixture.json": self.sha("out/fixture.json")},
                       pending=[*self.table["pending"], *others])
        self.commit()
        self.assertEqual(self.refusal(), "")
        self.git("checkout", "-q", "source")
        self.git("merge", "-q", "-m", "both", "record")
        self.base = source
        return self.refusal()

    def test_a_run_of_one_branch_does_not_count_for_the_source_of_the_other(self):
        def recorded(case):
            case.passed("R1")
            case.quiet(pending_evidence.renew, case.root, "R1")
        self.assertIn("run:R1: 1 records", self.renewed_on_a_branch(recorded))
        self.passed("R1")
        self.quiet(pending_evidence.renew, self.root, "R1")
        self.assertEqual(self.refusal(), "")

    def test_a_record_renewed_without_a_recorded_run_does_not_count_either(self):
        self.assertIn("run:R1: 1 records", self.renewed_on_a_branch(lambda case: None))

    def test_a_recorded_run_that_is_too_old_shows_without_a_base(self):
        self.passed("R1")
        self.quiet(pending_evidence.renew, self.root, "R1")
        self.commit()
        self.write("Noctium/New.lean", "new")
        self.commit()
        self.base = None
        self.assertIn("run:R1: 1 records", self.refusal())

    def test_one_old_record_among_new_ones_is_enough(self):
        self.write("Noctium/New.lean", "new")
        self.commit()
        self.write("docs/late.json", "late")
        self.commit()
        found = pins.Pins(self.root)
        self.assertFalse(pending_evidence.renewed_before(found, "R1", ["docs/late.json"]))
        self.assertTrue(pending_evidence.renewed_before(found, "R1", ["docs/late.json", "out/fixture.json"]))

    def test_a_reference_link_to_an_open_record_needs_the_notice(self):
        for text in ("[run][name]\n\n[name]: open.json\n", "[run][name]\n\n  [name]: <open.json> \"title\"\n"):
            with self.subTest(text=text):
                self.write("docs/page.md", text)
                self.inventory(reviewed=self.table["reviewed"] | {"docs/page.md": self.sha("docs/page.md")})
                self.assertIn("docs/page.md: missing or stale evidence notice", self.refusal())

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
        self.assertEqual(entry, {"record": "run:R1", "step": "R1", "reason": "no run yet"})
        for change in ({"step": "R2"}, {"digest": "f" * 64}, {"record": "run:R2"}):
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

    def test_two_branches_that_each_add_an_entry_merge_and_are_green_together(self):
        shared = "scripts/code_rules/known-hits.json"
        rows = {f"row {letter}": 1 for letter in "abcdefgh"}
        self.write(shared, json.dumps(rows, indent=1))
        self.keep["input"].append(shared)
        self.write("scripts/evidence-keep.json", json.dumps(self.keep))
        self.table["pending"].append({"record": shared, "step": "R1", "reason": "open"})
        self.inventory()
        self.commit()
        self.base = self.head()
        self.assertEqual(self.refusal(), "")
        for branch, row in (("one", "row b2"), ("two", "row g2")):
            self.git("checkout", "-q", "-b", branch, self.base)
            self.write(shared, json.dumps(dict(sorted((rows | {row: 1}).items())), indent=1))
            self.commit()
            self.assertEqual(self.refusal(), "")
        self.git("merge", "-q", "-m", "both", "one")
        self.assertEqual({"row b2", "row g2"} - json.loads((self.root / shared).read_text()).keys(), set())
        self.assertEqual(self.refusal(), "")
        self.credit(shared)
        self.assertIn(f"row credits {shared}, which needs evidence", self.refusal())

    def test_two_branches_that_each_open_a_pin_merge(self):
        entries = [{"record": f"pin:{name}", "step": "R1", "reason": "old", "digest": "0" * 64} for name in "bdfh"]
        self.write("list.json", json.dumps(entries, indent=2))
        self.commit()
        start = self.head()
        for branch, name in (("one", "c"), ("two", "g")):
            self.git("checkout", "-q", "-b", branch, start)
            added = [{"record": f"pin:{name}", "step": "R1", "reason": "new", "digest": "1" * 64}]
            self.write("list.json", json.dumps(pending_evidence.inserted(entries, added), indent=2))
            self.commit()
        self.git("merge", "-q", "-m", "both", "one")
        self.assertEqual([row["record"][4:] for row in json.loads((self.root / "list.json").read_text())], list("bcdfgh"))

    def test_a_changed_open_record_without_a_run_stays_open(self):
        self.write("docs/open.json", '{"changed": true}')
        self.assertIn("pending record changed: docs/open.json", self.refusal())
        self.inventory(pending=[self.table["pending"][0] | {"digest": self.sha("docs/open.json")}])
        self.credit("docs/open.json")
        self.assertIn("row credits docs/open.json, which needs evidence from R1", self.refusal())

    def test_the_list_grows_only_with_a_change_of_the_sources(self):
        self.write("docs/more.json", "more")
        self.write(pins.GRAPH, json.dumps(self.graph | {"R1": self.graph["R1"] | {
            "outputs": [*self.graph["R1"]["outputs"], "docs/more.json"]}}))
        self.inventory(pending=[*self.table["pending"], {"record": "docs/more.json", "step": "R1", "reason": "new",
                                                         "digest": self.sha("docs/more.json")}])
        self.commit()
        self.assertEqual(self.refusal(), "pending evidence grew without a source change: ['docs/more.json']")
        self.base = self.head()
        self.table["pending"] = []
        self.write(pins.GRAPH, json.dumps(self.graph | {"R1": self.graph["R1"] | {"outputs": ["out/fixture.json"]}}))
        for name in ("docs/open.json", "docs/more.json"):
            (self.root / name).unlink()
        self.inventory()
        self.commit()
        self.base = self.head()
        self.write("docs/open.json", '{"run": 0}')
        self.write(pins.GRAPH, json.dumps(self.graph))
        self.inventory(pending=[{"record": "docs/open.json", "step": "R1", "reason": "first",
                                 "digest": self.sha("docs/open.json")}])
        self.assertEqual(self.refusal(), "pending evidence grew without a source change: ['docs/open.json']")
        self.commit()
        for name in ("runtime/src/new.rs", "sdk/node/src/new.ts"):
            with self.subTest(name=name):
                self.write(name, "new")
                self.commit()
                self.assertNotIn("grew", self.refusal())
                self.git("rm", "-q", name)
                self.commit()

    def test_two_branches_that_each_change_a_source_merge_and_are_green_together(self):
        for branch, name in (("one", "sdk/node/src/one.ts"), ("two", "sdk/node/src/two.ts")):
            self.git("checkout", "-q", "-b", branch, self.base)
            self.write(name, "new")
            self.commit()
            self.assertEqual(self.refusal(), "")
        self.git("merge", "-q", "-m", "both", "one")
        self.assertEqual(self.refusal(), "")

    def test_an_owner_names_each_path_in_one_form(self):
        for name in ("./docs/open.json", "docs/../docs/open.json", "docs//open.json"):
            with self.subTest(name=name):
                self.write("scripts/evidence-keep.json", json.dumps(self.keep | {"port": [name]}))
                self.assertIn("write each path from the root", self.refusal())


if __name__ == "__main__":
    unittest.main()
