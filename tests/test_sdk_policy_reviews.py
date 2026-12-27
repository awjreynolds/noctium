"""Bind six independently reviewed source policies to the verified SDK reports."""
import copy
import json
from pathlib import Path
import runpy
import shutil
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
COVERAGE = runpy.run_path(str(ROOT / "scripts/proofs/sdk-operation-coverage.py"))
CHECK = COVERAGE["check_policy_reviews"]
REVIEWS = COVERAGE["POLICY_REVIEWS"]


class PolicyReviews(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = self.root / REVIEWS
        self.raw = (ROOT / REVIEWS).read_bytes()
        self.record = json.loads(self.raw)
        self.reports = {}
        for operation, entry in self.record["operations"].items():
            checker = COVERAGE["CHECKERS"][operation]
            roles = [{"policyDeclaration": role["policyDeclaration"]} for role in checker["ROLES"]]
            self.reports[operation] = {"operation": operation, "roles": roles}
            for name in entry["support"]:
                dest = self.root / name
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / name, dest)
        # Use distinct canonical stand-ins for unit tests. The coverage CLI
        # independently exercises the full reports against the production pin.
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.repin_profiles()
        CHECK(self.root, self.reports)

    def repin_profiles(self):
        for op, entry in self.record["operations"].items():
            raw = COVERAGE["VERIFY"]["RENDER"]["render_json"](self.reports[op]).encode()
            entry["profileSha256"] = COVERAGE["SDK"]["digest"](raw)
        self.repin_review()

    def repin_review(self):
        raw = COVERAGE["SDK"]["encoded"](self.record)
        self.path.write_bytes(raw)
        self.enterContext(patch.dict(CHECK.__globals__, POLICY_PIN=COVERAGE["SDK"]["digest"](raw)))

    def test_changed_observer(self):
        next(iter(self.record["operations"].values()))["observer"] = "all outcomes"
        self.path.write_bytes(COVERAGE["SDK"]["encoded"](self.record))
        with self.assertRaisesRegex(ValueError, "differs from reviewed evidence"):
            CHECK(self.root, self.reports)

    def test_all_profiles_are_bound(self):
        for op in self.reports:
            with self.subTest(op=op):
                changed = copy.deepcopy(self.reports)
                changed[op]["additionalField"] = True
                with self.assertRaisesRegex(ValueError, "differs from the reviewed SDK policy"):
                    CHECK(self.root, changed)

    def test_crossed_declaration_after_profile_refresh(self):
        self.reports[COVERAGE["INIT_OP"]]["roles"][1]["policyDeclaration"] = "foreign"
        self.repin_profiles()
        with self.assertRaisesRegex(ValueError, "differs from the reviewed SDK policy"):
            CHECK(self.root, self.reports)

    def test_scope(self):
        for key, value in (("releaseApproved", True), ("registrySha256", "0" * 64)):
            with self.subTest(key=key), patch.dict(self.record, {key: value}):
                self.repin_review()
                with self.assertRaisesRegex(ValueError, "wrong SDK policy review scope"):
                    CHECK(self.root, self.reports)
        self.record["operations"].pop(COVERAGE["PAIR_OP"])
        self.repin_review()
        with self.assertRaisesRegex(ValueError, "wrong SDK policy review scope"):
            CHECK(self.root, self.reports)

    def test_every_support_file(self):
        for entry in self.record["operations"].values():
            for name in entry["support"]:
                with self.subTest(name=name):
                    path = self.root / name
                    data = path.read_bytes()
                    path.write_bytes(data + b" ")
                    with self.assertRaisesRegex(ValueError, "differs from reviewed evidence"):
                        CHECK(self.root, self.reports)
                    path.unlink()
                    with self.assertRaisesRegex(ValueError, "expected a regular file"):
                        CHECK(self.root, self.reports)
                    path.write_bytes(data)


if __name__ == "__main__":
    unittest.main()
