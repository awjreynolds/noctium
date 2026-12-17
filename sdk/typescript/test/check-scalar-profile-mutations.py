"""Negative controls for a freshly replayed SDK operation report."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import sys
import unittest

checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))


class Profile(unittest.TestCase):
    def test_join(self):
        result = checker["check"](profile, record, recovery)
        self.assertIs(result["releaseApproved"], False)
        self.assertEqual(result["scope"], "development-replay")

    def test_crossed_run(self):
        with self.assertRaisesRegex(ValueError, "recovery projection"):
            checker["check"](profile, record, record)
        with self.assertRaisesRegex(ValueError, "wrong localnet outcome"):
            checker["compare"](json.loads(profile), json.loads(recovery))

    def test_changed_run(self):
        original = json.loads(record)
        self.assertEqual((json.dumps(original, indent=2) + "\n").encode(), record)
        for field, value in (("droppedAcknowledgement", False), ("privateCommitsPerCall", 2),
                             ("contractStateSha256", "0" * 64), ("recovered", False)):
            changed = deepcopy(original)
            changed[1][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "localnet projection"):
                checker["check"](profile, (json.dumps(changed, indent=2) + "\n").encode(), recovery)

            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "wrong localnet outcome"):
                checker["compare"](json.loads(profile), changed)

    def test_crossed_identity(self):
        for index in range(4):
            changed = json.loads(profile)
            changed["roles"][index]["provenance"]["artifactSha256"]["noctium.json"] = "0" * 64
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, "crossed SDK identity"):
                checker["compare"](changed, json.loads(record))
        changed = json.loads(profile)
        changed["roles"][2:] = changed["roles"][2:][::-1]
        with self.assertRaisesRegex(ValueError, "missing role"):
            checker["compare"](changed, json.loads(record))

    def test_changed_role(self):
        original = json.loads(profile)
        render = checker["SCALAR"]["PROFILE"]["render_json"]
        self.assertEqual(render(original).encode(), profile)
        for mutation in ("omit", "swap", "observer", "premise", "artifact", "approval"):
            changed = deepcopy(original)
            roles = changed["roles"]
            if mutation == "omit":
                roles.pop()
            elif mutation == "swap":
                roles[2]["proofDeclaration"] = roles[3]["proofDeclaration"]
            elif mutation == "observer":
                roles[1]["policyDeclaration"] = "all-outcomes"
            elif mutation == "premise":
                roles[2]["policyNormalizedProposition"] = "True"
            elif mutation == "artifact":
                roles[0]["provenance"]["artifactSha256"]["noctium.json"] = "0" * 64
            else:
                changed["gates"][-1].update(status="checked", repairAction=None)
            with self.subTest(mutation=mutation), self.assertRaisesRegex(ValueError, "proof profile"):
                checker["check"](render(changed).encode(), record, recovery)


if __name__ == "__main__":
    profile = Path(sys.argv.pop(1)).read_bytes()
    record = checker["RECORD"].read_bytes()
    recovery = checker["RECOVERY"].read_bytes()
    unittest.main()
