"""Exercise the PairWitness ledger boundary without starting a node."""
from contextlib import nullcontext
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

import replay_pair_hosts as runner

CLIENT, AUDITOR = "a" * 64, "b" * 64
RECORDED = {"clientSha256": CLIENT, "auditorSha256": AUDITOR}


class PairHosts(unittest.TestCase):
    def test_fresh_ledger_requires_chain_and_independent_audit(self):
        work, target = Path("scratch"), Path("target")
        endpoint = runner.PAIR["AUDIT"]["ENDPOINT"]
        start, pair = {"height": "1"}, {"deployment": {"height": "2"}, "call": {"height": "3"}}
        host = {"deployment": {"event": "Deploy"}, "call": {"event": "Call"}}
        for browser in (False, True):
            calls = Mock()
            validate = Mock(return_value=pair)
            with patch.dict(runner.COUNTER["CHAIN"], disposable_node=lambda *a, **kw: nullcontext(endpoint)), \
                    patch.dict(runner.PAIR["AUDIT"], capture_start=lambda url: start), \
                    patch.object(runner, "host", return_value=host) as execute, \
                    patch.dict(runner.EVIDENCE, validate_host=validate), \
                    patch.dict(runner.COUNTER, check_chain=calls.chain), \
                    patch.dict(runner.PAIR, audit_pair=calls.audit):
                self.assertEqual(runner.live(work, target, browser), ({"start": start, "report": host}, pair))
                validate.assert_called_once_with(host, browser, start)
                execute.assert_called_once_with(work, target, endpoint, browser)
                calls.chain.assert_called_once_with([host["deployment"], host["call"]], start)
                calls.audit.assert_called_once_with(target / "examples/sdk_pair_witness_receipt_audit",
                                                    endpoint, work / "pair-web/srs", pair)
                calls.audit.side_effect = ValueError("proof rejected")
                with self.assertRaisesRegex(ValueError, "proof rejected"):
                    runner.live(work, target, browser)

    def test_a_run_needs_the_recorded_sdk_build_and_a_description_does_not(self):
        paths = Path("prepared"), Path("bundle"), Path("target")
        with patch.object(runner.build, "inputs", return_value=(b"op", {"archive": "recorded"}, {})) as recorded, \
                patch.object(runner.build, "unrecorded_inputs", return_value={"archive": "new"}), \
                patch.dict(runner.REPLAY, bundle_inputs=Mock()):
            self.assertEqual(runner.inputs(*paths), {"archive": "recorded"})
            recorded.assert_called_once_with(paths[0], paths[2])
            self.assertEqual(runner.inputs(*paths, recorded=False), {"archive": "new"})
            recorded.side_effect = ValueError("no reviewed archive")
            with self.assertRaisesRegex(ValueError, "no reviewed archive"):
                runner.inputs(*paths)

    def replay(self, auditors, distinct=None, *, client=CLIENT, recorded=RECORDED, mode="live"):
        """Run both hosts with the given builds, without a node. Return the result and the ledger mock."""
        with TemporaryDirectory() as tmp:
            record = Path(tmp) / "builds.json"
            record.write_text(json.dumps({"pair-witness": recorded}))
            with patch.object(runner, "inputs", return_value={"archive": "current", "installedFiles": {}}), \
                    patch.object(runner.build, "verify_stage"), patch.object(runner.build, "checked"), \
                    patch.object(runner.pair_builds, "RECORD", record), \
                    patch.object(runner.pair_builds, "git", side_effect=["", "c" * 40]), \
                    patch.object(runner, "stage", return_value=(dict.fromkeys(runner.DRIVERS, "pin"),
                                                                {"pair.js": client})), \
                    patch.dict(runner.PAIR, file_digest=Mock(side_effect=auditors)), \
                    patch.dict(runner.EVIDENCE, validate_distinct=distinct or Mock()), \
                    patch.object(runner, "live", side_effect=[("node row", "node pair"),
                                                              ("browser row", "browser pair")]) as self.ledger, \
                    patch.dict(runner.os.environ, CARGO_TARGET_DIR="target"):
                return runner.run(Path("prepared"), Path("bundle"), Path("work"), mode)

    def test_both_hosts_are_compared_and_the_build_is_reported(self):
        distinct = Mock()
        result = self.replay([AUDITOR, AUDITOR], distinct)
        distinct.assert_called_once_with(["node pair", "browser pair"])
        self.assertEqual((result["node"], result["browser"]), ("node row", "browser row"))
        self.assertEqual((result["archiveSha256"], result["clientSha256"], result["auditorSha256"]),
                         ("current", CLIENT, AUDITOR))
        self.assertIs(result["releaseCredit"], False)

    def test_a_reused_receipt_or_a_changed_auditor_stops_the_run(self):
        with self.assertRaisesRegex(ValueError, "reused receipt"):
            self.replay([AUDITOR, AUDITOR], Mock(side_effect=ValueError("reused receipt")))
        with self.assertRaisesRegex(ValueError, "changed PairWitness SDK inputs"):
            self.replay([AUDITOR, "other"])

    def test_no_ledger_starts_without_the_recorded_client_and_auditor(self):
        other = "0" * 64
        for case, message in (({"recorded": None}, "no reviewed clientSha256"),
                              ({"recorded": {"clientSha256": CLIENT}}, "no reviewed auditorSha256"),
                              ({"client": other}, "has clientSha256 " + other),
                              ({"auditors": [other]}, "has auditorSha256 " + other)):
            for mode in ("live", "preflight"):
                with self.subTest(message=message, mode=mode), \
                        self.assertRaisesRegex(ValueError, message + ".*step R9P"):
                    self.replay(**{"auditors": [AUDITOR, AUDITOR], "mode": mode, **case})
                self.ledger.assert_not_called()

    def test_a_build_names_its_digests_and_starts_no_ledger(self):
        described = self.replay([AUDITOR], recorded=None, mode="build")
        self.assertEqual((described["run"], described["clientSha256"], described["auditorSha256"]),
                         ("pair-witness", CLIENT, AUDITOR))
        self.ledger.assert_not_called()


if __name__ == "__main__":
    unittest.main()
