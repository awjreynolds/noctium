"""Check how two independent builds of a pair run become the recorded digests."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import pair_builds

FIRST = {"scope": "sdk-pair-build", "run": "pair-result", "commit": "c" * 40, "checkout": "/one",
         "target": "/one/target", "clientSha256": "a" * 64, "auditorSha256": "b" * 64}
SECOND = {**FIRST, "checkout": "/two", "target": "/two/target"}


class PairBuilds(unittest.TestCase):
    def record(self, first, second):
        """Run the program on two files. Return the record that it leaves."""
        with TemporaryDirectory() as tmp:
            record, *files = (Path(tmp) / name for name in ("record.json", "first.json", "second.json"))
            record.write_text(json.dumps(dict.fromkeys(pair_builds.RUNS)))
            for path, build in zip(files, (first, second), strict=True):
                path.write_text(json.dumps(build))
            with patch.object(pair_builds, "RECORD", record), patch("builtins.print"), \
                    patch.object(sys, "argv", ["pair_builds.py", *map(str, files)]):
                self.before = record.read_bytes()
                try:
                    pair_builds.main()
                finally:
                    self.after = record.read_bytes()
            return json.loads(self.after)

    def test_two_equal_builds_are_recorded_for_their_run_only(self):
        self.assertEqual(self.record(FIRST, SECOND), {
            "pair-witness": None, "pair-result-recovery": None, "scalar-sdk": None,
            "pair-result": {"commit": "c" * 40, "clientSha256": "a" * 64, "auditorSha256": "b" * 64}})

    def test_builds_that_differ_or_are_not_independent_are_refused(self):
        for change, message in (({"clientSha256": "0" * 64}, "differ in clientSha256"),
                                ({"auditorSha256": "0" * 64}, "differ in auditorSha256"),
                                ({"commit": "d" * 40}, "different commit"),
                                ({"run": "pair-witness"}, "different run"),
                                ({"run": "scalar-sdk"}, "not the description"),
                                ({"checkout": "/one"}, "both builds used the checkout"),
                                ({"target": "/one/target"}, "both builds used the target"),
                                ({"auditorSha256": None}, "incomplete SDK build"),
                                ({"scope": "live"}, "not the description")):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, message):
                self.record(FIRST, {**SECOND, **change})
            self.assertEqual(self.before, self.after)

    def test_the_report_of_a_live_run_is_refused(self):
        report = {**SECOND, "node": {}, "browser": {}}
        with self.assertRaisesRegex(ValueError, "not the description"):
            self.record(FIRST, report)

    def test_a_changed_checkout_is_not_described(self):
        with patch.object(pair_builds, "git", side_effect=[" M runtime/src/lib.rs", "c" * 40]), \
                self.assertRaisesRegex(ValueError, "without changes"):
            pair_builds.describe("pair-result", FIRST, Path("target"))

    def test_only_the_recorded_program_may_run(self):
        digests = {name: FIRST[name] for name in pair_builds.RUNS["pair-result"]}
        with TemporaryDirectory() as tmp:
            record = Path(tmp) / "record.json"
            record.write_text(json.dumps({"pair-result": {"commit": "c" * 40, **digests}}))
            with patch.object(pair_builds, "RECORD", record):
                pair_builds.check("pair-result", digests)
                for name in digests:
                    with self.subTest(changed=name), self.assertRaisesRegex(ValueError, f"has {name} 0+, but"):
                        pair_builds.check("pair-result", {**digests, name: "0" * 64})
                with self.assertRaisesRegex(ValueError, "no reviewed"):
                    pair_builds.check("pair-witness", digests)

    def test_the_committed_record_is_empty_or_complete(self):
        record = json.loads(pair_builds.RECORD.read_bytes())
        self.assertEqual(set(record), set(pair_builds.RUNS))
        for run, build in record.items():
            with self.subTest(run=run):
                if build is None:
                    with self.assertRaisesRegex(ValueError, "no reviewed"):
                        pair_builds.check(run, dict.fromkeys(pair_builds.RUNS[run], "a" * 64))
                else:
                    self.assertTrue(pair_builds.is_digest(build["commit"], 40))
                    pair_builds.check(run, build)


if __name__ == "__main__":
    unittest.main()
