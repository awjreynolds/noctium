"""Check how the named PairResult runner uses the live receipt auditor."""
from contextlib import nullcontext
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, call, patch

import replay_pair_results as runner

CLIENT, AUDITOR = "a" * 64, "b" * 64
RECORDED = {"clientSha256": CLIENT, "auditorSha256": AUDITOR}


class PairResultAudit(unittest.TestCase):
    def setUp(self):
        self.start = {"height": "1", "blockHash": "9" * 64}
        self.report = {"deployment": {"height": "2", "contractStateBytes": 1},
                       "call": {"height": "3", "contractStateBytes": 1}}
        self.pair = {"deployment": {"height": "2"}, "call": {"height": "3"}}
        self.work, self.target = Path("scratch"), Path("target")
        self.endpoint = runner.AUDIT["ENDPOINT"]

    def live(self, browser, recovery, checks):
        with patch.dict(runner.COUNTER["CHAIN"],
                        disposable_node=lambda *args, **kwargs: nullcontext(self.endpoint)), \
                patch.dict(runner.AUDIT, capture_start=lambda endpoint: self.start), \
                patch.object(runner, "host", return_value=self.report) as host, \
                patch.object(runner, "validate", return_value=self.pair) as validate, \
                patch.dict(runner.COUNTER, check_chain=checks.chain), \
                patch.dict(runner.PAIR, audit_pair=checks.audit):
            result = runner.live(self.work, self.target, browser, recovery=recovery)
            host.assert_called_once_with(self.work, self.target, self.endpoint, browser, recovery=recovery)
            validate.assert_called_once_with(self.report, browser, self.start, recovery=recovery)
            return result

    def test_both_hosts_check_chain_and_audit_receipts_in_each_mode(self):
        for recovery in (False, True):
            for browser in (False, True):
                with self.subTest(recovery=recovery, browser=browser):
                    checks = Mock()

                    row = {"start": self.start, "report": self.report}
                    self.assertEqual(self.live(browser, recovery, checks), (row, self.pair))
                    self.assertEqual(checks.mock_calls, [
                        call.chain([self.report["deployment"], self.report["call"]], self.start),
                        call.audit(self.target / "examples/sdk_pair_result_receipt_audit", self.endpoint,
                                   self.work / "pair-web/srs", self.pair),
                    ])

    def test_chain_rejection_stops_the_replay_before_the_audit(self):
        checks = Mock()
        checks.chain.side_effect = ValueError("chain rejected")

        with self.assertRaisesRegex(ValueError, "chain rejected"):
            self.live(False, False, checks)
        checks.audit.assert_not_called()

    def test_audit_rejection_stops_the_replay(self):
        checks = Mock()
        checks.audit.side_effect = ValueError("receipt rejected")

        with self.assertRaisesRegex(ValueError, "receipt rejected"):
            self.live(True, True, checks)


class NamedResultInputs(unittest.TestCase):
    def test_staged_web_files_match_the_qualified_build(self):
        pins = {key: "pin of " + key for key in runner.WEB.values()}
        files = {name: pins[key] for name, key in runner.WEB.items()}
        runner.check_stage(files, pins)
        for name in files:
            with self.subTest(asset=name), self.assertRaisesRegex(ValueError, "web asset " + name):
                runner.check_stage({**files, name: "changed"}, pins)

    def test_installed_inputs(self):
        prepared, installed, target = map(Path, ("prepared", "installed", "target"))
        pins = {"archive": "current", "installedFiles": {"app": "current"}}
        with patch.object(runner.build, "inputs", return_value=(b"op", pins, {})) as recorded, \
                patch.object(runner.build, "unrecorded_inputs", return_value=pins) as described, \
                patch.dict(runner.PAIR, file_digest=Mock(return_value="current")) as pair, \
                patch.object(runner, "verify_archive", return_value=pins["installedFiles"]) as verify:
            self.assertEqual(runner.inputs(prepared, installed, target), pins)
            recorded.assert_called_once_with(prepared, target)
            described.assert_not_called()
            self.assertEqual(runner.inputs(prepared, installed, target, recorded=False), pins)
            recorded.assert_called_once()
            verify.assert_called_with(installed, installed / "sdk.tgz")
            verify.return_value = {}
            with self.assertRaisesRegex(ValueError, "installed result files"):
                runner.inputs(prepared, installed, target)
            verify.return_value = pins["installedFiles"]
            pair["file_digest"].return_value = "other"
            with self.assertRaisesRegex(ValueError, "installed result archive"):
                runner.inputs(prepared, installed, target)


class RecordedBuild(unittest.TestCase):
    def replay(self, *, mode="live", recovery=False, client=CLIENT, auditor=AUDITOR, builds=None):
        """Run up to the first ledger, which stops the run."""
        name = "pair-result-recovery" if recovery else "pair-result"
        with TemporaryDirectory() as tmp:
            record = Path(tmp) / "builds.json"
            record.write_text(json.dumps({name: RECORDED} if builds is None else builds))
            with patch.object(runner, "inputs", return_value={"archive": "current", "installedFiles": {}}), \
                    patch.object(runner, "check_stage"), \
                    patch.object(runner.pair_builds, "RECORD", record), \
                    patch.object(runner.pair_builds, "git", side_effect=["", "c" * 40]), \
                    patch.object(runner, "stage", return_value=({}, {"pair.js": client})), \
                    patch.dict(runner.PAIR, file_digest=Mock(side_effect=[auditor, "archive"])), \
                    patch.object(runner, "live", side_effect=ValueError("ledger started")) as self.ledger, \
                    patch.dict(runner.os.environ, CARGO_TARGET_DIR="target"):
                return runner.run(*map(Path, ("prepared", "bundle", "installed", "work")), mode, recovery=recovery)

    def test_the_recorded_build_reaches_the_ledger(self):
        for recovery in (False, True):
            with self.subTest(recovery=recovery):
                with self.assertRaisesRegex(ValueError, "ledger started"):
                    self.replay(recovery=recovery)
                self.assertIsNone(self.replay(recovery=recovery, mode="preflight"))
                self.ledger.assert_not_called()

    def test_no_ledger_starts_without_the_recorded_client_and_auditor(self):
        other = "0" * 64
        crossed = {"pair-result": RECORDED, "pair-result-recovery": {**RECORDED, "clientSha256": other}}
        for case, message in (({"builds": {}}, "no reviewed clientSha256"),
                              ({"builds": crossed, "client": other}, "has clientSha256 " + other),
                              ({"client": other}, "has clientSha256 " + other),
                              ({"auditor": other}, "has auditorSha256 " + other)):
            for mode in ("live", "preflight"):
                with self.subTest(message=message, mode=mode), \
                        self.assertRaisesRegex(ValueError, message + ".*step R9P"):
                    self.replay(mode=mode, **case)
                self.ledger.assert_not_called()

    def test_each_mode_describes_its_own_build(self):
        for recovery, name in ((False, "pair-result"), (True, "pair-result-recovery")):
            with self.subTest(name=name):
                described = self.replay(mode="build", recovery=recovery, builds={})
                self.assertEqual((described["run"], described["clientSha256"], described["auditorSha256"]),
                                 (name, CLIENT, AUDITOR))
                self.ledger.assert_not_called()


if __name__ == "__main__":
    unittest.main()
