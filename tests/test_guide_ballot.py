import json
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

from test_guide_examples import DEADLINE_BLOCKS, DEADLINE_TESTS, FENCE, check, linked_repository, shell

ROOT = Path(__file__).resolve().parents[1]
GUIDE = ROOT / "docs/guide"
BALLOT = ROOT / "examples/Ballot"
STEPS = """    blockTimeAtOrAfter(cast(UInt 64, add(limit, 100))) as middle
    blockTimeAtOrAfter(cast(UInt 64, add(limit, 200))) as lastStep
    let earned := select(lastStep, uint(100), select(middle, uint(60), uint(25)))
    return total : UInt 8 := earned
"""


class BallotGuide(unittest.TestCase):
    def test_leading_keywords(self):
        rows = []
        for title, source, category in [
            ("Contract state", "Noctium/Frontend/Core/Grammar.lean", "nlstate"),
            ("Witness statements", "Noctium/Authoring.lean", "noctium_witness_statement"),
        ]:
            declarations = re.findall(
                rf'^scoped syntax (?:\([^)]*\)\s+)*"(\w+)".*? : {category}$',
                (ROOT / source).read_text().replace("\n  ", " "), re.M,
            )
            self.assertTrue(declarations, category)
            words = ", ".join(f"`{word}`" for word in sorted(set(declarations)))
            rows.append(f"| [{title}](../../{source}) | {words} |")
        table = (GUIDE / "cheat-sheet.md").read_text().split("## Names to avoid\n")[1]
        self.assertEqual(table.split("| --- | --- |\n")[1].split("\n\n")[0].splitlines(), rows)

    def test_reserved_locals(self):
        page = (GUIDE / "cheat-sheet.md").read_text()
        words = re.findall(r"`(\w+)`", page.split("Also avoid ")[1].split(" as local names")[0])
        self.assertEqual(words, ["member", "from", "by", "of", "write", "when", "struct"])
        source = (BALLOT / "Contract.lean").read_text()
        for word in words:
            with self.subTest(word=word):
                status, output = check(source.replace("as deadline", f"as {word}", 1))
                self.assertEqual(status, 1, output)
                self.assertIn(f"'{word}' is a reserved word", output)

    def test_ballot_source(self):
        contract = (BALLOT / "Contract.lean").read_text()
        tests = (BALLOT / "Tests.lean").read_text()
        page = (GUIDE / "ballot.md").read_text()
        block = dict(FENCE.findall(page))["lean ballot"]
        self.assertEqual(block, contract.split("entry vote uses voteArgs where\n")[1].split("    read root")[0])
        boundary = tests.split('unit "last second"')[1].split('unit "wrong sibling"')[0]
        self.assertEqual(re.findall(r"warp [0-9]+", boundary), ["warp 1893455999", "warp 1893456000"])
        path = page.split("## Check a two-leaf path")[1].split("## Seal and count")[0]
        excerpts = re.findall(r"`([^`\n]+)`", path)
        self.assertEqual(excerpts, ["acct 1", "digest (acct 1 ++ acct 2)",
                                    "persistentHashVector32([left, right])", "firstVote",
                                    "firstVote 3", "firstVote 2"])
        for excerpt in excerpts:
            self.assertIn(excerpt, contract if excerpt.startswith("persistent") else tests)

    def test_stepped_total(self):
        with linked_repository("stepped-") as work:
            contract = DEADLINE_BLOCKS["lean deadline"]
            guard = '    assert due, "too early"\n'
            self.assertEqual(contract.count(guard), 1)
            (work / "Contract.lean").write_text(contract.replace(guard, guard + STEPS))
            cutoff = 1893456000
            cases = [(cutoff, cutoff + offset, total) for offset, total in
                     [(0, 25), (99, 25), (100, 60), (199, 60), (200, 100)]]
            cases.append((1900000000, 1900000000, 25))
            steps = "".join(f"""    warp {second}
    let s ← call (← Deadline.deploy {deadline}) Deadline.claim
    unless Deadline.claim.total s == some {total} do throw "wrong total at {second}"
""" for deadline, second, total in cases)
            source = DEADLINE_TESTS.split("def tests")[0] + """def tests : List Test := [
  unit "stepped total" do
""" + steps + "]\n"
            (work / "Tests.lean").write_text(source)
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertIn("PASS unit stepped total", output)
            self.assertIn("Deadline.claim compiled replay: 6 accepted, 0 refused", output)

    def test_checkout(self):
        section = (GUIDE / "README.md").read_text().split("## Run from a source checkout\n")[1].split("\n## ")[0]
        commands = re.findall(r"`(\.lake/[^`]+)`", section)
        prefix = ".lake/build/bin/noctium "
        self.assertEqual(commands, [
            prefix + "check examples/Ballot/Contract.lean",
            prefix + "check examples/Ballot/Contract.lean --public",
            prefix + "test examples/Ballot",
        ])

        def run(command):
            result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            return output

        check, view, test = map(str.split, commands)
        run(check)
        self.assertIn("commitment", run(view))
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as folder:
            run([*check[:-2], "compile", check[-1], "--output", folder])
            manifest = json.loads(Path(folder, "noctium.json").read_text())
            public = [[i["name"] for i in c["inputs"] if i["visibility"] == "public"]
                      for c in manifest["circuits"]]
            self.assertCountEqual(public, [["voter", "sibling", "commitment"], ["left", "right", "total"]])
        output = run(test)
        for name in ("last second", "wrong sibling", "withheld opening", "zero yes votes",
                     "date bounds", "wrong secret", "early vote and late count", "bad commitment and retry",
                     "missing voter", "swapped roster", "same leaf twice"):
            self.assertIn(f"PASS unit {name}", output)
        self.assertIn("Ballot.vote compiled replay: 15 accepted, 7 refused by the circuit, 1 refused before the circuit", output)
        self.assertIn("Ballot.tally compiled replay: 4 accepted, 11 refused by the circuit, 1 refused before the circuit", output)


if __name__ == "__main__":
    unittest.main()
