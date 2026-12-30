import hashlib
import json
from pathlib import Path
import re
import runpy
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
PAGE = ROOT / "docs/guide/emergency-stop.md"
CLAIM = ROOT / "examples/EitherKey/CLAIM.md"
CONTRACT = ROOT / "examples/EitherKey/Contract.lean"
LIMIT = ("The proof does not establish that Midnight's real ledger, hash, proof system "
         "or network behaves exactly like the model.")
BOUNDARIES = (
    "The proof of a refused call keeping its state covers the source model only.",
    "Network only, not a Lean theorem.",
    "This is not a proof against every future replacement.",
    "It is not a pass.",
    "but the local network ran rc.0, not rc.2.",
    "Two public values binding a proof to a call were not compared.",
    "sender, time, fees and failures can still be visible.",
    "A valid call may not get through.",
    "Stolen or guessed codes work, and lost codes cannot be replaced.",
    "Nothing is claimed for another contract or a public network.",
)
PLAN_LIMITS = (
    "The proof does not see spaces or the order of the fields.",
    "An ordinary Lean program, not a proof, compares every byte",
    "A mistake in them would be on both sides.",
    "The proof trusts our reader of the plan file.",
    "The proof does not show that the compiler's translation of `stop` into these instructions is right.",
)
COMMAND = "scripts/check-emergency-stop.py"
MESSAGES = ("did not run", "failed:", "changed since the record of the stop:", "accepted circuit digest mismatch",
            "timed out")
REFUSALS = ("already stopped", "wrong code")
REFERENCES = re.compile(r"\[\x60([\w.]+)\x60\]\(\.\./\.\./(proofs/[\w]+\.lean)\)")
REQUIRED = {
    "EitherKeyRules.Interface", "EitherKeySource.interface", "EitherKeySource.first_state",
    "EitherKeyProof.one_outcome_per_code", "EitherKeySource.source_rules",
    "EitherKeyRules.SourceAccepts", "EitherKeyRules.SourceSuccess",
    "EitherKeyRules.SourceRefusal", "EitherKeyProof.rules_with_the_earlier_form",
    "EitherKeyRules.ViewDependsOnStateAlone", "EitherKeyKernel.checked",
    "EitherKeyCircuit.circuit_rules", "EitherKeyPlan.file_is_the_plan_of_stop",
}


def declarations(text):
    text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    ns = re.search(r"^namespace ([\w.]+)$", text, re.M)[1]
    return {ns + "." + name: kind for kind, name in
            re.findall(r"^(theorem|def|structure)\s+([\w.]+)\b", text, re.M)}


class EmergencyStopPage(unittest.TestCase):
    def setUp(self):
        self.page = PAGE.read_text()

    def check_rules(self, page):
        section = CLAIM.read_text().split("## The rules, as accepted on 29 December 2026\n", 1)[1]
        expected = re.findall(r"^\d+\. .+$", section.split("\n## ", 1)[0], re.M)
        found = re.findall(r"^> (\d+\. .+)$", page, re.M)
        self.assertEqual(len(expected), 5)
        self.assertEqual(found, expected, "quoted rules differ from CLAIM.md")

    def check_references(self, page):
        links = REFERENCES.findall(page)
        self.assertTrue(links, "missing named Lean statements")
        for name, file in links:
            source = ROOT / file
            self.assertTrue(source.is_file(), f"missing Lean file: {file}")
            kinds = declarations(source.read_text())
            self.assertIn(name, kinds, f"Lean statement {name} not declared in {file}")
            expected_kind = "theorem" if name.startswith(("EitherKeySource.", "EitherKeyProof.",
                                                        "EitherKeyKernel.", "EitherKeyCircuit.",
                                                        "EitherKeyPlan.")) else (
                "structure" if name == "EitherKeyRules.Interface" else "def")
            self.assertEqual(kinds[name], expected_kind, f"wrong declaration kind: {name}")
        self.assertEqual({name for name, _ in links}, REQUIRED, "missing or unexpected Lean statements")

    def check_contract(self, page):
        blocks = re.findall(r"^\x60\x60\x60lean\n(.*?)^\x60\x60\x60$", page, re.M | re.S)
        self.assertEqual(blocks, [CONTRACT.read_text()], "quoted contract differs from Contract.lean")

    def check_digest(self, page):
        expected = re.findall(r"SHA-256 ([0-9a-f]{64})", CLAIM.read_text())
        actual = re.findall(r"SHA-256 \x60([0-9a-f]{64})\x60", page)
        self.assertEqual(len(expected), 1)
        self.assertEqual(actual, expected, "circuit digest differs from CLAIM.md")
        helper = runpy.run_path(str(ROOT / "scripts/proofs/write-either-key-bytes.py"))
        texts = {name: (ROOT / "proofs" / name).read_text() for name in helper["IMPORTED"]}
        data = helper["read_literal"](texts)
        self.assertEqual(len(data), 13698)
        self.assertEqual(hashlib.sha256(data).hexdigest(), expected[0], "embedded circuit digest differs")

    def check_limits(self, page):
        self.assertIn("## What nobody has proved\n\n" + LIMIT, page, "missing proof-limit sentence")
        for limit in PLAN_LIMITS:
            self.assertIn(limit, page, "missing ledger plan limit")
        self.assertIn("AI drafted the rules and the contract. The maintainer accepted the rules afterwards.",
                      page, "missing actual authorship order")

    def test_rules(self):
        self.check_rules(self.page)

    def test_theorem_references(self):
        self.check_references(self.page)

    def test_contract(self):
        self.check_contract(self.page)

    def test_digest(self):
        self.check_digest(self.page)

    def test_limits(self):
        self.check_limits(self.page)

    def test_each_boundary(self):
        for sentence in BOUNDARIES:
            with self.subTest(sentence=sentence):
                self.assertEqual(self.page.count(sentence), 1)

    def test_numbers_of_the_hostile_record(self):
        record = json.loads((ROOT / "docs/development/either-key-hostile.json").read_text())
        accepted = {name: wire for name, wire in record["wires"].items() if wire["accepted"]}
        self.assertEqual({wire["role"] for wire in accepted.values()}, {"public_input"})
        for number in (record["changedCases"], record["controlContract"]["cases"], record["casesWithControlContract"],
                       sum(wire["accepted"] for wire in accepted.values())):
            self.assertIn(f" {number:,} ", self.page.replace(".", " "))
        self.assertEqual(len(record["situations"]), 5)

    def test_each_quoted_message(self):
        command, contract = (ROOT / COMMAND).read_text(), CONTRACT.read_text()
        for messages, source in ((MESSAGES, command), (REFUSALS, contract)):
            for message in messages:
                with self.subTest(message=message):
                    self.assertRegex(self.page, "\x60[^\x60]*" + re.escape(message))
                    self.assertIn(message, source)

    def test_the_parts_are_those_of_the_command(self):
        parts = runpy.run_path(str(ROOT / COMMAND))["PARTS"]
        table = self.page.split("| Part | What \x60passed\x60 says |\n| --- | --- |\n", 1)[1].split("\n\n", 1)[0]
        self.assertEqual(tuple(re.findall(r"^\| \x60([^\x60]+)\x60 \|", table, re.M)), parts)

    def test_the_only_command(self):
        blocks = re.findall(r"^\x60\x60\x60sh\n(.*?)^\x60\x60\x60$", self.page, re.M | re.S)
        self.assertEqual(blocks, [f"python3 -B {COMMAND} --kernel\n"])
        self.assertNotIn("replay-either-key.sh\x60", self.page)

    def test_changed_rule(self):
        changed = self.page.replace("It starts running.", "It starts stopped.", 1)
        self.assertNotEqual(changed, self.page)
        with self.assertRaisesRegex(AssertionError, "quoted rules differ"):
            self.check_rules(changed)

    def test_unknown_theorem(self):
        changed = self.page.replace("EitherKeySource.first_state", "EitherKeySource.not_a_theorem")
        self.assertNotEqual(changed, self.page)
        with self.assertRaisesRegex(AssertionError, "not declared in"):
            self.check_references(changed)

    def test_wrong_theorem_file(self):
        changed = self.page.replace(
            "EitherKeySource.first_state\x60](../../proofs/EitherKeySource.lean)",
            "EitherKeySource.first_state\x60](../../proofs/EitherKeyProof.lean)")
        self.assertNotEqual(changed, self.page)
        with self.assertRaisesRegex(AssertionError, "not declared in"):
            self.check_references(changed)

    def test_changed_digest(self):
        changed = self.page.replace("7a2d931e9de573c64bdc3362810933fc3baa8334b49feab2a2e64163624e96d2",
                                    "0" * 64)
        self.assertNotEqual(changed, self.page)
        with self.assertRaisesRegex(AssertionError, "circuit digest differs"):
            self.check_digest(changed)

    def test_missing_limit(self):
        changed = self.page.replace(LIMIT, "")
        self.assertNotEqual(changed, self.page)
        with self.assertRaisesRegex(AssertionError, "missing proof-limit sentence"):
            self.check_limits(changed)

    def test_changed_contract(self):
        changed = self.page.replace("write stopped := true", "write stopped := false")
        self.assertNotEqual(changed, self.page)
        with self.assertRaisesRegex(AssertionError, "quoted contract differs"):
            self.check_contract(changed)


if __name__ == "__main__":
    unittest.main()
