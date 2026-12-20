"""Keep retained SDK editions bound to their original application bytes."""
from pathlib import Path
import runpy
import unittest

checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
root = checker["ROOT"]
binding = "a" * 64
recover = checker["sha"]((root / "sdk/typescript/test/proof/recover.ts").read_bytes())
app_bytes = (root / "sdk/typescript/test/proof/app.ts").read_bytes()
current_app = checker["sha"](app_bytes)


class ApplicationPin(unittest.TestCase):
    def test_historical_edition_uses_original_application_pin(self):
        build = {"binding": binding,
                 "application": checker["HISTORICAL_APPLICATION_PIN"],
                 "recovery": "302a4d24d6db435c04f1cd021ae3841964ab57ea8b7095770fb4e8c11b5b7cbd"}
        checker["check_qualification_inputs"](build, binding, historical=True)
        with self.assertRaisesRegex(ValueError, "changed qualification inputs"):
            checker["check_qualification_inputs"]({**build, "recovery": recover}, binding, historical=True)
        with self.assertRaisesRegex(ValueError, "changed qualification inputs"):
            checker["check_qualification_inputs"](build, binding)

    def test_prior_followup_requires_original_application(self):
        build = {"binding": binding, "application": checker["FOLLOWUP_APPLICATION"], "recovery": recover}
        checker["check_qualification_inputs"](build, binding, historical=True, name=checker["FOLLOWUP_NAME"])
        with self.assertRaisesRegex(ValueError, "changed qualification inputs"):
            checker["check_qualification_inputs"](build, binding)
        with self.assertRaisesRegex(ValueError, "changed qualification inputs"):
            checker["check_qualification_inputs"]({**build, "application": current_app}, binding,
                                                   historical=True, name=checker["FOLLOWUP_NAME"])

    def test_live_edition_requires_current_application_bytes(self):
        build = {"binding": binding, "application": current_app, "recovery": recover}
        checker["check_qualification_inputs"](build, binding)
        with self.assertRaisesRegex(ValueError, "changed qualification inputs"):
            checker["check_qualification_inputs"]({**build, "recovery": "302a4d24d6db435c04f1cd021ae3841964ab57ea8b7095770fb4e8c11b5b7cbd"}, binding)
        with self.assertRaisesRegex(ValueError, "changed qualification inputs"):
            checker["check_qualification_inputs"](build, binding, historical=True)


if __name__ == "__main__":
    unittest.main()
