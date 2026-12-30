"""Check the source, editor, compiler and report views of the same contract."""

import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from test_editor import CLI, ROOT, LanguageServer


SUBJECTS = [
    ("submitInputs", "Inputs"), ("sender", "Sender"), ("amount", "Amount"),
    ("assert", "Validity"), ("paid", "Published"), ("Receipts", "Contract"),
    ("count", "Count"), ("owner", "Owner"), ("credits", "Credit"), ("claims", "Tree"),
    ("constructor", "Setup"), ("beneficiary", "Beneficiary"), ("assert", "Setup guard"),
    ("submit", "Record the public amount"), ("assert", "Sender guard"), ("assert", "Conditional guard"),
]
SOURCE = """\
import Noctium
open scoped Noctium

/-- Inputs. -/
noctium_circuit submitInputs where
  /-- Sender. -/
  public sender : Native
  /-- Amount. -/
  private amount : UInt 8
  /-- Validity. -/
  assert amount > 0, "empty"
  /-- Published. -/
  output paid : UInt 8 := disclose(amount)
end

/-- Contract. -/
noctium_contract Receipts where
  /-- Count. -/
  cell count : UInt 8
  /-- Owner. -/
  sealed cell owner : Native
  /-- Credit. -/
  map credits : Native => UInt 8
  /-- Tree. -/
  tree claims : Bytes32 => OpaqueString
  /-- Setup. -/
  constructor(
    /-- Beneficiary. -/
    beneficiary : Native) where
    /-- Setup guard. -/
    assert eq(beneficiary, 1), "unknown owner"
    initialize count := 0
    initialize owner := beneficiary
  end
  /-- Record the public amount. -/
  entry submit uses submitInputs where
    /-- Sender guard. -/
    assert eq(sender, 1), "unknown sender"
    write count := paid
  end
  entry repeatCall uses submitInputs where
    /-- Conditional guard. -/
    when true assert eq(sender, 1), "unknown sender"
    write count := paid
  end
end
"""
STATES = [
    "counter extra", "sealed counter extra", "set extra : Native", "sealed set extra : Native",
    "set extra : struct Key { active : Bool }", "sealed set extra : struct Key { active : Bool }",
    "list extra : Native", "sealed list extra : Native", "list extra : struct Key { active : Bool }",
    "numberedSet extra : Native", "merkleTree extra : 2", "historicMerkleTree extra : 2",
    "sealed map extra : Native => Native", "sealed tree extra : Native => Native => Native",
    "map extra : Vector(2, Native) => struct Key { active : Bool }", "tree extra : Native => Counter",
    "tree extra : Native => Set Native", "tree extra : Native => List Native",
    "tree extra : Native => MerkleTree 2",
]
STATE_SOURCE = SOURCE.replace("  /-- Owner. -/\n", "".join(
    f"  /-- Extra {i}. -/\n  {state.replace('extra', f'extra{i}').replace('Key', f'Key{i}')}\n"
    for i, state in enumerate(STATES)) + "  /-- Owner. -/\n")
EXAMPLE = ROOT / "examples/DoubleBooking"
GUIDE = ROOT / "docs/guide/first.md"
THEOREMS = """
theorem twoEntries : CONTRACT.entrypoints.length = 2 := by decide
theorem firstName : (CONTRACT.entrypoints[0]'(by decide)).name = "FIRST" := by decide

run_cmd
  let mut rows := #[]
  for (name, info) in (← Lean.getEnv).constants.map₂.toList do
    if let .thmInfo thm := info then
      rows := rows.push (reprStr (name, thm.levelParams, thm.type, thm.value))
  IO.FS.writeFile OUTPUT (reprStr rows)
"""


class Documentation(unittest.TestCase):
    def setUp(self):
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        folder = tempfile.TemporaryDirectory(dir=scratch)
        self.addCleanup(folder.cleanup)
        self.project = Path(folder.name)
        self.contract = self.project / "Contract.lean"
        shutil.copy(EXAMPLE / "Brief.json", self.project)

    def command(self, *args, status=0):
        result = subprocess.run([CLI, *args], cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        return result.stdout + result.stderr

    def check_hover(self, source, subjects):
        self.contract.write_text(source)
        lines = source.splitlines()
        places = [i + 1 for i, line in enumerate(lines) if "/--" in line]
        with LanguageServer() as server:
            self.assertEqual(server.diagnostics(self.contract), [])
            for line, (word, sentence) in zip(places, subjects, strict=True):
                with self.subTest(subject=sentence):
                    position = {"line": line, "character": lines[line].index(word) + 1}
                    server.send(id=line, method="textDocument/hover", params={
                        "textDocument": {"uri": self.contract.as_uri()}, "position": position})
                    while True:
                        reply = server.receive()
                        if reply.get("id") == line:
                            break
                    self.assertTrue(reply.get("result"), reply)
                    self.assertEqual(reply["result"]["contents"]["value"].strip().splitlines()[-1], sentence + ".")

    def test_hover_at_each_subject(self):
        self.check_hover(SOURCE, SUBJECTS)

    def test_hover_at_each_state_form(self):
        extra = [(f"extra{i}", f"Extra {i}") for i in range(len(STATES))]
        self.check_hover(STATE_SOURCE, SUBJECTS[:7] + extra + SUBJECTS[7:])

    def test_every_state_keyword_is_tried(self):
        grammar = (ROOT / "Noctium/Frontend/Core/Grammar.lean").read_text().replace("\n  ", " ")
        forms = re.findall(r'^scoped syntax (?:\([^)]*\)\s+)*((?:"\w+"|ident)(?: (?:"\w+"|ident))?) nlDeclName.* : nlstate$',
                           grammar, re.M)
        declared = {form.replace('"', "").replace("ident", "list") for form in forms}
        self.assertIn("sealed list", declared)
        tried = {state.split(" extra")[0] for state in STATES} | {"cell", "sealed cell"}
        self.assertEqual(declared - tried, set())

    def check_misplaced(self, text):
        self.contract.write_text(text)
        log = self.command("check", self.contract, status=1)
        lines = text.split("/-- Misplaced. -/")[0].split("\n")
        site = f"{self.contract}:{len(lines)}:{len(lines[-1])}"
        self.assertIn(site + ": error: Put one /-- ... -/ directly before", log)
        self.assertIn("constructor parameter", log)
        self.assertNotIn("#noctium_", log)
        self.assertNotIn("expected", log)

    def test_misplaced(self):
        marker = "/-- Misplaced. -/"
        for target in ["initialize count", "write count", "end\n\n/-- Contract", "beneficiary :",
                       "noctium_contract", "cell count",
                       "set extra : Native", "sealed list extra : Native"]:
            with self.subTest(target=target):
                extra = f"  /-- Extra. -/\n  {target}\n" if "extra" in target else ""
                source = SOURCE.replace("  /-- Count. -/", extra + "  /-- Count. -/")
                self.assertIn(target, source)
                self.check_misplaced(source.replace(target, marker + "\n    " + target, 1))
        self.check_misplaced(SOURCE + marker + "\n")

    def test_comment_inside_a_state(self):
        for state in ["sealed /-- x -/ counter extra", "sealed /-- x -/ list extra : Native",
                      "set extra : /-- x -/ Native", "set extra : struct Key { /-- x -/ active : Bool }"]:
            with self.subTest(state=state):
                text = SOURCE.replace("/-- Count. -/", state)
                self.contract.write_text(text)
                log = self.command("check", self.contract, status=1)
                lines = text.split("/-- x")[0].split("\n")
                self.assertIn(f"{self.contract}:{len(lines)}:{len(lines[-1].rstrip())}: error: unexpected token '/--'", log)

    def test_comment_before_name(self):
        for declaration in ["noctium_circuit submitInputs", "noctium_contract Receipts",
                            "public sender", "private amount", "output paid", "cell count",
                            "sealed cell owner", "map credits", "tree claims", "entry submit"]:
            with self.subTest(declaration=declaration):
                self.assertIn(declaration, SOURCE)
                keyword, name = declaration.rsplit(" ", 1)
                self.check_misplaced(SOURCE.replace(declaration, f"{keyword} /-- Misplaced. -/ {name}", 1))
        for state in {state.split(" extra")[0]: state for state in reversed(STATES)}.values():
            with self.subTest(state=state):
                misplaced = state.replace("extra", "/-- Misplaced. -/ extra")
                self.check_misplaced(SOURCE.replace("/-- Count. -/", misplaced))
        self.check_misplaced(SOURCE.replace("/-- Record the public amount. -/",
            "noctium_function /-- Misplaced. -/ save(x : Native) : Unit where end"))

    def test_report(self):
        third = """  /--   -/
  entry thirdCall uses submitInputs where
    write count := paid
  end
"""
        self.contract.write_text(SOURCE.removesuffix("end\n") + third + "end\n")
        report = self.project / "report.json"
        log = self.command("report", self.project, "--output", report)
        operations = json.loads(report.read_text())["operations"]
        self.assertEqual(operations["Receipts.submit"]["documentation"], "Record the public amount.")
        self.assertIsNone(operations["Receipts.repeatCall"]["documentation"])
        self.assertEqual(operations["Receipts.thirdCall"]["documentation"], "")
        self.assertIn("Receipts.submit entry documentation: Record the public amount.\n", log)
        self.assertIn("Entries without documentation: Receipts.repeatCall, Receipts.thirdCall\n", log)
        for name in ["repeatCall", "thirdCall"]:
            self.assertNotIn(f"Receipts.{name} entry documentation:", log)
        line = SOURCE.splitlines().index('    assert eq(beneficiary, 1), "unknown owner"') + 1
        self.assertIn(f'Receipts.constructor (Contract.lean:{line}:5) "unknown owner"', report.read_text().replace('\\"', '"'))

    def test_guide_teaches_in_ten_lines_with_a_compiled_example(self):
        page = GUIDE.read_text()
        section = page.split("## Document a contract\n", 1)[1].split("\n[Next", 1)[0]
        self.assertLessEqual(len([line for line in section.splitlines() if line.strip()]), 10)
        self.contract.write_text(page.split("```lean\n", 1)[1].split("```", 1)[0])
        self.command("check", self.contract)
        log = self.command("report", self.project, "--output", self.project / "guide.json")
        self.assertIn("Token.claim entry documentation: Anyone may lower the reserve", log)
        self.assertNotIn("Entries without documentation:", log)

    def test_generated_entries_do_not_need_source_comments(self):
        shutil.copy(ROOT / "tests/modules/Native.lean", self.contract)
        report = self.project / "module.json"
        log = self.command("report", self.project, "--output", report)
        self.assertIn("ModuleLedger.againRead", json.loads(report.read_text())["operations"])
        self.assertNotIn("Entries without documentation:", log)

    def artifacts(self, text, name):
        self.contract.write_text(text)
        output = self.project / name
        self.command("compile", self.contract, "--output", output)
        files = {p.name: p.read_bytes() for p in output.iterdir()}
        self.assertTrue(any(key.endswith(".impact.json") for key in files))
        self.assertTrue(any(key.endswith(".zkir") for key in files))
        self.assertIn("noctium.json", files)
        proofs = (self.project / "proofs").read_bytes()
        self.assertIn(b"twoEntries", proofs)
        self.assertIn(b"firstName", proofs)
        (self.project / "proofs").unlink()
        return files, proofs

    def test_compiled_files_and_theorems(self):
        for contract, first, source in [("Receipts", "submit", STATE_SOURCE),
                                        ("DoubleBooking", "bookAlice", (EXAMPLE / "Contract.lean").read_text())]:
            with self.subTest(contract=contract):
                proofs = THEOREMS.replace("CONTRACT", contract).replace("FIRST", first)
                text = source + proofs.replace("OUTPUT", json.dumps(str(self.project / "proofs")))
                plain = re.sub(r"/--.*?-/", "", text)
                self.assertNotEqual(text, plain)
                before = self.artifacts(plain, contract + "Plain")
                after = self.artifacts(text, contract + "Docs")
                self.assertEqual(before, after)
                removed = re.sub(r"(?m)^ *?/--.*?-/\n", "", text)
                files, terms = self.artifacts(removed, contract + "Removed")
                expected, original = before
                self.assertEqual(terms, original)
                manifest = json.loads(files.pop("noctium.json"))
                baseline = json.loads(expected.pop("noctium.json"))
                self.assertEqual(files, expected)
                for result, body in [(manifest, removed), (baseline, plain)]:
                    for item in result["circuits"] + [e for c in result["contracts"] for e in c["entrypoints"]]:
                        for diagnostic in item.get("assertionDiagnostics", []):
                            line = diagnostic["span"].pop("line")
                            self.assertIn(diagnostic["message"], body.splitlines()[line - 1])
                self.assertEqual(manifest, baseline)


if __name__ == "__main__":
    unittest.main(verbosity=2)
