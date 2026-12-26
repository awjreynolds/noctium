"""Check that the target comes from the release list and that a profile must match all of it."""

import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
TARGETS = runpy.run_path(str(ROOT / "scripts/midnight_targets.py"))
CURRENT, LEDGER_9_RUNS = TARGETS["CURRENT"], TARGETS["LEDGER_9_RUNS"]


class MidnightTargetTests(unittest.TestCase):
    def test_the_tracked_profile_is_the_target_of_the_release_list(self):
        profile = json.loads((ROOT / CURRENT.profile_path).read_bytes())
        self.assertTrue(CURRENT.names_profile(profile))
        self.assertFalse(LEDGER_9_RUNS.names_profile(profile))

    def test_another_release_list_gives_another_target(self):
        releases = json.loads(TARGETS["RELEASES_PATH"].read_bytes())
        for release in releases["releases"]:
            if release["name"] == "ledger":
                release["version"] = "11.2.0.0"
            if release["name"] == "zkir":
                release.update(version="5.1.0", commit="a" * 40)
        target = TARGETS["listed_target"](releases)
        self.assertEqual(target, ("11.2.0.0", "5.1.0", "a" * 40))
        self.assertEqual(target.name, "midnight-ledger-11-zkir-5.1.0")
        self.assertEqual(target.ir_version, {"major": 5, "minor": 1})


if __name__ == "__main__":
    unittest.main()
