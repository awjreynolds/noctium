import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check-claim-map.py"
CHECK = runpy.run_path(str(SCRIPT))
MAP = CHECK["MAP"]
CLAIM = CHECK["CLAIM"]


class ClaimMap(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        for folder in ("proofs", "examples", "runtime/examples/native_client"):
            (self.root / folder).parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(ROOT / folder, self.root / folder)
        for path in (MAP, CHECK["REPLAY"], "scripts/proofs/replay-either-key-localnet.sh",
                     "scripts/proofs/either-key-localnet.mjs", "scripts/check-claim-map.py"):
            target = self.root / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, target)
        self.map = json.loads((self.root / MAP).read_text())

    def run_checker(self):
        return subprocess.run([sys.executable, "-B", str(self.root / "scripts/check-claim-map.py")],
                              text=True, capture_output=True)

    def refuses(self, expected):
        result = self.run_checker()
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(expected, result.stderr)

    def save_map(self):
        (self.root / MAP).write_text(json.dumps(self.map))

    def source(self):
        return self.root / self.map["rows"][0]["lean"][0]["file"]

    def replace_theorem(self, replacement):
        path = self.source()
        text, count = re.subn(r"^theorem interface\b", replacement, path.read_text(), flags=re.M)
        self.assertEqual(count, 1)
        path.write_text(text)

    def test_current_claim(self):
        result = self.run_checker()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("PASS 9 claim rows", result.stdout)

    def test_renamed_theorem(self):
        self.replace_theorem("theorem renamed_interface")
        self.refuses("theorem not declared: EitherKeySource.interface")

    def test_commented_theorem(self):
        self.replace_theorem("-- theorem interface")
        self.refuses("theorem not declared: EitherKeySource.interface")

    def test_nested_block_comment_theorem(self):
        self.replace_theorem("/- outer /- theorem interface -/ -/\n-- theorem interface")
        self.refuses("theorem not declared: EitherKeySource.interface")

    def test_removed_row(self):
        self.map["rows"].pop()
        self.save_map()
        self.refuses("missing or unexpected claim row")

    def test_duplicate_row(self):
        self.map["rows"].append(self.map["rows"][0])
        self.save_map()
        self.refuses("repeated claim row")

    def test_changed_claim(self):
        path = self.root / CLAIM
        page = path.read_text()
        for old in ("Either code is enough.", "\n---\n", "Note of 29 December 2026"):
            with self.subTest(old=old):
                path.write_text(page.replace(old, f"One more promise. {old}", 1))
                self.refuses("claim SHA-256 changed")

    def test_note_below_the_recorded_page(self):
        path = self.root / CLAIM
        path.write_text(path.read_text() + "\nA later note.\n")
        self.assertEqual(self.run_checker().returncode, 0)

    def test_uncompiled_file(self):
        path = self.root / "proofs/NotReplayed.lean"
        path.write_text(self.source().read_text())
        self.map["rows"][0]["lean"][0]["file"] = "proofs/NotReplayed.lean"
        self.save_map()
        self.refuses("file not compiled by replay: proofs/NotReplayed.lean")

    def test_wrong_replay_mode(self):
        self.map["rows"][0]["lean"][0]["replay"] = "with --kernel"
        self.save_map()
        self.refuses("wrong replay mode: proofs/EitherKeySource.lean")

    def test_missing_network_check(self):
        path = self.root / self.map["rows"][1]["network"]["test"]
        source = path.read_text()
        named = {name for row in self.map["rows"] for name in row.get("network", {}).get("checks", [])}
        self.assertEqual(len(named), 7)
        for name in sorted(named):
            function = name.rpartition("::")[2]
            for replacement in (f"fn other_{function}(", f"// fn {function}("):
                changed, count = re.subn(rf"\bfn {function}\(", replacement, source)
                self.assertEqual(count, 1)
                path.write_text(changed)
                with self.subTest(check=name, replacement=replacement):
                    with self.assertRaisesRegex(ValueError, f"network check not declared: {name}"):
                        CHECK["verify"](self.root)

    def test_missing_network_file(self):
        for key in ("script", "readback", "test"):
            path = self.root / self.map["rows"][1]["network"][key]
            path.rename(path.with_suffix(".away"))
            with self.subTest(file=key):
                with self.assertRaisesRegex(ValueError, f"missing network {key}"):
                    CHECK["verify"](self.root)
            path.with_suffix(".away").rename(path)

    def test_changed_carrier_and_empty_reason(self):
        self.map["rows"][0]["carrier"] = "circuit"
        self.save_map()
        self.refuses("wrong carrier: 1. Stores only these three")
        self.map["rows"][0]["carrier"] = "source"
        self.map["rows"][0]["reason"] = " "
        self.save_map()
        self.refuses("missing verdict or reason: 1. Stores only these three")

    def test_network_row_without_its_citation(self):
        del self.map["rows"][1]["network"]
        self.save_map()
        self.refuses("missing network citation: 1. Starts running")

    def test_row_without_evidence(self):
        self.map["rows"][0]["lean"] = []
        self.save_map()
        self.refuses("no cited evidence or finding: 1. Stores only these three")

    def test_same_name_in_another_namespace(self):
        path = self.source()
        path.write_text(path.read_text().replace("namespace EitherKeySource\n", "namespace Other\n", 1))
        self.refuses("theorem not declared: EitherKeySource.interface")

    def test_replay_no_longer_compiles_a_file(self):
        path = self.root / CHECK["REPLAY"]
        line = "  module proofs/EitherKeyView.lean\n"
        self.assertEqual(path.read_text().count(line), 1)
        path.write_text(path.read_text().replace(line, "  # module proofs/EitherKeyView.lean\n"))
        self.refuses("file not compiled by replay: proofs/EitherKeyView.lean")


if __name__ == "__main__":
    unittest.main()
