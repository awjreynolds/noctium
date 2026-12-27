"""Exercise review output against the three public evidence snapshots."""

import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/diff-observer-evidence.py"
DIFF = runpy.run_path(str(SCRIPT))
PROFILE = "escrow-linked-evidence"
RAW = (DIFF["RECORDS"] / (PROFILE + ".json")).read_bytes()


def compare(data):
    return DIFF["compare"](PROFILE, json.dumps(data).encode())


class ObserverDiffTests(unittest.TestCase):
    def test_pinned_baselines(self):
        for profile in DIFF["PROFILES"]:
            with self.subTest(profile=profile):
                path = DIFF["RECORDS"] / (profile + ".json")
                result = DIFF["compare"](profile, path.read_bytes())
                self.assertTrue(result["bytesMatch"])
                self.assertEqual(result["changes"], [])
                for key in ("formatOnly", "kernelReplayed", "releaseApproved", "rootOrderChanged"):
                    self.assertFalse(result[key])

    def test_statement_changes_keep_both_sides(self):
        data = json.loads(RAW)
        root = data["evidence"][0]
        root.update(channel="wider audience", proposition="True", axioms=["sorryAx"])
        changes = compare(data)["changes"]
        self.assertEqual([c["kind"] for c in changes], ["channel", "proposition", "axioms"])
        for change in changes:
            self.assertEqual(change["declaration"], root["declaration"])
            self.assertEqual(change["after"], root[change["kind"]])
            self.assertNotEqual(change["before"], change["after"])

    def test_inventory_and_order(self):
        data = json.loads(RAW)
        self.assertTrue(compare(data)["formatOnly"])
        entries = data["evidence"]
        entries.reverse()
        result = compare(data)
        self.assertTrue(result["rootOrderChanged"])
        self.assertFalse(result["formatOnly"])
        entries[0]["declaration"] = "Different"
        self.assertEqual({c["kind"] for c in compare(data)["changes"]}, {"added", "removed"})

    def test_refuse_ambiguous_or_malformed_input(self):
        data = json.loads(RAW)
        data["evidence"].append(data["evidence"][0])
        for raw, reason in zip((json.dumps(data).encode(), b'{"evidence":[],' + RAW[1:],
                    RAW.replace(b'"schemaVersion":1', b'"schemaVersion":true'),
                    RAW.replace(b'"axioms":[', b'"axioms":[1,', 1)),
                               ("duplicate declaration", "duplicate field", "schema version", "axiom names"), strict=True):
            with self.assertRaisesRegex(ValueError, f"^invalid channel evidence: {reason}$"):
                DIFF["compare"](PROFILE, raw)

    def test_cli_status_and_invalid_input_redaction(self):
        parent = ROOT / "build/experiments"
        parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=parent) as work:
            path = Path(work) / "candidate.json"
            for raw, status in ((RAW, 0), (RAW + b" ", 1), (b"private-sentinel", 2)):
                path.write_bytes(raw)
                run = subprocess.run([sys.executable, "-B", SCRIPT, PROFILE, path], capture_output=True)
                self.assertEqual(run.returncode, status)
                self.assertNotIn(b"private-sentinel", run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
