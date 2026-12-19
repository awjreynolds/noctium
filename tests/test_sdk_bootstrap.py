"""Offline retained checks for the browser restart and reporting inputs."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import json
import runpy
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT / "tests"), str(ROOT / "sdk/typescript/test"), *sys.path]):
    SDK = runpy.run_path(str(ROOT / "sdk/typescript/test/check-scalar-profile.py"))
    from replay_corpus import EDITION, audit_fields, progress_fields, verify_replay_workers

PINS = {
    "browserBootstrap": "c4bbd073a0662b17117474558c02cae6927993bda20c01eec50a4d76ac9b7545",
    "browserController": "869982e6428194775547dfa34ab081a8c6a09576674af7202361675330f1c550",
}
SUPPLEMENT = "dab82e43bafc323be9a9390f340c4bcf502b7c482d4eee5a3f34b5cc81350f81"


class BrowserBootstrap(unittest.TestCase):
    def setUp(self):
        def load(name):
            raw = SDK["head_report"](name)
            self.assertEqual(sha256(raw).hexdigest(), SDK["HEAD_REPORTS"][name])
            return json.loads(raw)

        self.historical = load("progress")
        self.fresh = load("bootstrap")

    def test_exact_browser_inputs_and_progress_scope(self):
        for key, file in (("browserBootstrap", "witness-smoke.html"), ("browserController", "run-localnet.py")):
            self.assertEqual(sha256((ROOT / "sdk/web/tests" / file).read_bytes()).hexdigest(), PINS[key])
        historical = audit_fields(self.historical)
        fresh = audit_fields(self.fresh, bootstrap=True)
        for key in ("toolVersions", "protocolVersions"):
            self.assertEqual(fresh[key], historical[key])
        self.assertNotEqual(fresh["publicReceipts"], historical["publicReceipts"])
        prior = progress_fields(self.historical)
        self.assertNotEqual(prior["sdkSupplementSha256"], SUPPLEMENT)
        self.assertEqual(progress_fields(self.fresh, bootstrap=True), dict(prior, **fresh, sdkSupplementSha256=SUPPLEMENT))

    def test_live_replay_requires_both_reviewed_worker_files(self):
        paths = {
            "nodeWorker": ROOT / "sdk/node/tests/localnet-replay.mjs",
            "browserWorker": ROOT / "sdk/web/tests/transaction-replay.mjs",
        }
        build = {name: sha256(path.read_bytes()).hexdigest() for name, path in paths.items()}
        verify_replay_workers(build)
        for name, path in paths.items():
            changed = sha256(path.read_bytes() + b"\n// Changed worker.\n").hexdigest()
            with self.subTest(worker=name), self.assertRaisesRegex(ValueError, "unexpected SDK replay worker"):
                verify_replay_workers(dict(build, **{name: changed}))

    def test_current_edition_does_not_depend_on_the_host_archive_hash(self):
        current = deepcopy(self.fresh)
        build = current["buildSha256"]
        build["archive"] = "7" * 64
        with self.assertRaises(ValueError):
            audit_fields(current, bootstrap=True, current_edition=True)
        build["scalarDevelopmentEdition"] = EDITION["RECORD_PIN"]
        with self.assertRaises(ValueError):
            audit_fields(current, bootstrap=True, current_edition=True)
        build["installedFiles"]["typescript/dist/binding.js"] = "7d45c1f44936ccc17af35a5ce07c16f595b14f5e230fe139b6e65fd12b75240d"
        audit_fields(current, bootstrap=True, current_edition=True)
        read_guard = deepcopy(current)
        read_guard["buildSha256"]["scalarDevelopmentEdition"] = EDITION["READ_GUARD_RECORD_PIN"]
        with self.assertRaises(ValueError):
            audit_fields(read_guard, bootstrap=True, read_guard_edition=True)
        read_guard["buildSha256"]["installedFiles"]["typescript/dist/binding.js"] = "df5c24ac06d2c8e2e577d5da2339a390e9d874c834e29f750b728b50c8f643c6"
        audit_fields(read_guard, bootstrap=True, read_guard_edition=True)
        with self.assertRaises(ValueError):
            audit_fields(read_guard, bootstrap=True, current_edition=True)
        with self.assertRaises(ValueError):
            audit_fields(current, bootstrap=True, current_edition=True, read_guard_edition=True)
        for choice in (False, 1, "true", None):
            with self.subTest(choice=choice), self.assertRaises(ValueError):
                audit_fields(current, bootstrap=True, current_edition=choice)

    def test_schema_selection_is_explicit(self):
        for check in (audit_fields, progress_fields):
            with self.subTest(check=check.__name__):
                with self.assertRaises(ValueError):
                    check(self.fresh)
                with self.assertRaises(ValueError):
                    check(self.historical, bootstrap=True)
                for mode in (None, 0, 1, "false"):
                    with self.subTest(mode=mode), self.assertRaises(ValueError):
                        check(self.fresh if mode else self.historical, bootstrap=mode)
                for key, pin in PINS.items():
                    historical = deepcopy(self.historical)
                    historical["buildSha256"][key] = pin
                    with self.subTest(extra=key), self.assertRaises(ValueError):
                        check(historical)

    def test_closed_bootstrap_inventory(self):
        for check in (audit_fields, progress_fields):
            for key, pin in PINS.items():
                changed = deepcopy(self.fresh)
                build = changed["buildSha256"]
                del build[key]
                with self.subTest(check=check.__name__, missing=key), self.assertRaises(ValueError):
                    check(changed, bootstrap=True)
                crossed = next(value for value in PINS.values() if value != pin)
                for bad in (crossed, "1" * 64, pin.upper(), None, True):
                    build[key] = bad
                    with self.subTest(check=check.__name__, field=key, value=bad), self.assertRaises(ValueError):
                        check(changed, bootstrap=True)
            for key in ("browserLauncher", "web/chunk-00000000.js"):
                changed = deepcopy(self.fresh)
                changed["buildSha256"][key] = PINS["browserBootstrap"]
                with self.subTest(check=check.__name__, extra=key), self.assertRaises(ValueError):
                    check(changed, bootstrap=True)

    def test_supplement_and_progress_claims_are_bound_to_the_run(self):
        old = self.historical["sdkSupplementSha256"]
        with self.assertRaises(ValueError):
            progress_fields(dict(self.historical, sdkSupplementSha256=SUPPLEMENT))
        for bad in (old, None, "1" * 64):
            with self.subTest(supplement=bad), self.assertRaises(ValueError):
                progress_fields(dict(self.fresh, sdkSupplementSha256=bad), bootstrap=True)
        for key in ("sdkSupplementSha256", "preparedProgressInterruptedOnBothHosts",
                    "committedProgressInterruptedOnBothHosts", "staleJournalRevisionRejectedOnBothHosts"):
            changed = self.fresh.copy()
            del changed[key]
            with self.subTest(missing=key), self.assertRaises(ValueError):
                progress_fields(changed, bootstrap=True)
            for bad in (False, 1):
                with self.subTest(field=key, value=bad), self.assertRaises(ValueError):
                    progress_fields(dict(self.fresh, **{key: bad}), bootstrap=True)


if __name__ == "__main__":
    unittest.main()
