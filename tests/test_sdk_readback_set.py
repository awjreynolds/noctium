"""Keep the six native readbacks together wherever an SDK profile is reviewed."""
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = runpy.run_path(str(ROOT / "tests/sdk_readback_checkout.py"))
COVERAGE = runpy.run_path(str(ROOT / "scripts/proofs/sdk-operation-coverage.py"))
COUNTS = FIXTURE["COUNTS"]


class ReadbackSet(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.checkout = FIXTURE["Checkout"](Path(temporary.name))
        for target, values in ((COVERAGE["SDK"], {"ROOT": self.checkout.root}),
                               (COVERAGE["check_readbacks"].__globals__,
                                {"READBACKS": self.checkout.specs()})):
            patched = patch.dict(target, values)
            patched.start()
            self.addCleanup(patched.stop)

    def check(self, live):
        return COVERAGE["check_readbacks"](self.checkout.new, live=live)

    def test_the_reviewed_specifications_name_the_six_records(self):
        specs = COVERAGE["READBACKS"]
        self.assertEqual({Path(spec["RUNTIME"]).name: spec["COUNT"] for spec in specs}, COUNTS)
        self.assertEqual(Path(specs[0]["RUNTIME"]).name, "sdk-constructor-readback.json")

    def test_only_an_offline_profile_may_have_no_readbacks(self):
        for path in self.checkout.new.iterdir():
            path.unlink()
        self.assertEqual(self.check(live=False), {})
        with self.assertRaisesRegex(ValueError, "wrong SDK readback inventory"):
            self.check(live=True)

    def test_an_unexpected_record_is_refused(self):
        (self.checkout.new / "proof-profile.json").write_text("{}")
        self.check(live=True)
        extra = self.checkout.new / "sdk-spare-readback.json"
        extra.write_bytes((self.checkout.new / "sdk-scalar-readback.json").read_bytes())
        for live in (False, True):
            with self.subTest(live=live), self.assertRaisesRegex(
                    ValueError, "missing none, unexpected sdk-spare-readback"):
                self.check(live)

    def test_each_missing_or_old_record_is_refused(self):
        for live in (False, True):
            self.assertEqual(list(self.check(live)), list(COUNTS))
            for name in COUNTS:
                path = self.checkout.new / name
                good = path.read_bytes()
                with self.subTest(live=live, name=name):
                    path.unlink()
                    with self.assertRaisesRegex(ValueError, f"missing {name}, unexpected none"):
                        self.check(live)
                    path.write_bytes(good)
                    self.checkout.make_old(path)
                    with self.assertRaisesRegex(ValueError, f"^old record format: .*{name}"):
                        self.check(live)
                path.write_bytes(good)

    def test_current_records_do_not_stand_in_for_a_new_run(self):
        for name in COUNTS:
            (self.checkout.new / name).write_bytes((self.checkout.current / name).read_bytes())
        self.check(live=False)
        with self.assertRaisesRegex(ValueError, "^another commit"):
            self.check(live=True)


class CommittedRecords(unittest.TestCase):
    def test_the_committed_records_are_current(self):
        for spec in COVERAGE["READBACKS"]:
            with self.subTest(record=spec["RUNTIME"]):
                FIXTURE["NAMED"]["retained"](ROOT / spec["RUNTIME"], spec, ROOT)


if __name__ == "__main__":
    unittest.main()
