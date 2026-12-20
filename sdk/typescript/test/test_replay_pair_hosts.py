"""Exercise the PairWitness ledger boundary and offline evidence without starting a node."""
from copy import deepcopy
from contextlib import nullcontext
import json
from pathlib import Path
import unittest
from unittest.mock import Mock, patch

import replay_pair_hosts as runner


class PairHosts(unittest.TestCase):
    def setUp(self):
        self.raw = runner.RECORD.read_bytes()
        self.report = json.loads(self.raw)

    def reject(self, report):
        raw = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
        with self.assertRaises(ValueError):
            runner.review(raw, runner.build.sha(raw))

    def test_retained_build_and_scope(self):
        pairs = runner.review(self.raw, runner.PIN)
        self.assertEqual(len(pairs), 2)
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            runner.review(self.raw, "0" * 64)
        for field, value in (("schemaVersion", True), ("releaseCredit", 0), ("entrypoint", "other"),
                             ("archiveSha256", "a" * 64), ("clientSha256", "0" * 64),
                             ("auditorSha256", "1" * 64), ("bindingSha256", "2" * 64),
                             ("manifestSha256", "3" * 64), ("privateValue", "sensitive")):
            with self.subTest(field=field):
                self.reject({**self.report, field: value})
        for name in runner.DRIVERS:
            with self.subTest(driver=name):
                self.reject({**self.report, "drivers": {**self.report["drivers"], name: "c" * 64}})

    def test_offline_checks_both_host_rows(self):
        for host in ("node", "browser"):
            with self.subTest(host=host):
                row = self.report[host]
                self.reject({**self.report, host: {**row, "context": []}})
                changed = deepcopy(self.report)
                changed[host]["report"]["call"]["contractStateSha256"] = "0" * 64
                self.reject(changed)
        crossed = deepcopy(self.report)
        crossed["browser"] = deepcopy(crossed["node"])
        crossed["browser"]["report"].update(passed=True, workerRestarted=True)
        self.reject(crossed)

    def test_fresh_ledger_requires_chain_and_independent_audit(self):
        work, target = Path("scratch"), Path("target")
        endpoint = runner.PAIR["AUDIT"]["ENDPOINT"]
        for browser in (False, True):
            row = self.report["browser" if browser else "node"]
            host = row["report"]
            calls = Mock()
            expected = runner.EVIDENCE["validate_host"](host, browser, row["start"])
            with patch.dict(runner.COUNTER["CHAIN"], disposable_node=lambda *a, **kw: nullcontext(endpoint)), \
                    patch.dict(runner.PAIR["AUDIT"], capture_start=lambda url: row["start"]), \
                    patch.object(runner, "host", return_value=host) as execute, \
                    patch.dict(runner.COUNTER, check_chain=calls.chain), \
                    patch.dict(runner.PAIR, audit_pair=calls.audit):
                self.assertEqual(runner.live(work, target, browser), (row, expected))
                execute.assert_called_once_with(work, target, endpoint, browser)
                calls.chain.assert_called_once_with([host["deployment"], host["call"]], row["start"])
                calls.audit.assert_called_once_with(target / "examples/sdk_pair_witness_receipt_audit",
                                                    endpoint, work / "pair-web/srs", expected)
                calls.audit.side_effect = ValueError("proof rejected")
                with self.assertRaisesRegex(ValueError, "proof rejected"):
                    runner.live(work, target, browser)

    def test_named_edition(self):
        raw = runner.NAMED_RECORD.read_bytes()
        current = json.loads(raw)
        pairs = runner.review(raw, runner.NAMED_PIN, named=True)
        self.assertEqual(len(pairs), 2)
        for field in ("archiveSha256", "clientSha256", "auditorSha256", "node", "browser"):
            with self.subTest(field=field):
                old = {**current, field: self.report[field]}
                changed = (json.dumps(old, sort_keys=True, indent=2) + "\n").encode()
                with self.assertRaises(ValueError):
                    runner.review(changed, runner.build.sha(changed), named=True)
        with self.assertRaises(ValueError):
            runner.review(raw, runner.NAMED_PIN)
        with self.assertRaises(ValueError):
            runner.review(self.raw, runner.PIN, named=True)

    def test_live_build_selection(self):
        prepared, bundle, target = Path("prepared"), Path("bundle"), Path("target")
        with patch.object(runner.build, "verify_qualification", return_value="op"), \
                patch.object(runner.build, "build_identity", return_value={"archive": "current"}), \
                patch.object(runner.build, "capture_versions", return_value={}), \
                patch.object(Path, "read_bytes", return_value=b"{}"), \
                patch.dict(runner.REPLAY, bundle_inputs=Mock()), \
                patch.object(runner.build, "compare_build") as compare:
            runner.inputs(prepared, bundle, target)
            compare.assert_called_once_with({"archive": "current"}, {}, {}, "op", name="named-crash")

    def test_preflight_rejects_prior_binaries(self):
        with patch.object(runner, "inputs", return_value={"archive": "current", "installedFiles": {}}), \
                patch.object(runner.build, "verify_stage"), patch.object(runner.build, "checked"), \
                patch.object(runner, "stage") as stage, patch.dict(runner.PAIR, file_digest=Mock()) as pair, \
                patch.object(runner, "live") as live, patch.dict(runner.os.environ, CARGO_TARGET_DIR="target"):
            for auditor, client, message in [(runner.AUDITOR, runner.NAMED_CLIENT, "auditor"),
                                             (runner.NAMED_AUDITOR, runner.CLIENT, "generated client")]:
                pair["file_digest"].return_value = auditor
                stage.return_value = (dict.fromkeys(runner.DRIVERS, "pin"), {"pair.js": client})
                with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                    runner.run(Path("prepared"), Path("bundle"), Path("work"), preflight=True)
            live.assert_not_called()
