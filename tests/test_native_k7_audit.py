"""Offline native K7 report and orchestration tests. No ledger or proof verification."""
from contextlib import contextmanager
import copy
import io
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/replay-native-k7-audit.py"))
FINALITY = CHECK["FINALITY"]


def record(name):
    return json.loads((ROOT / "docs/development" / (name + ".json")).read_bytes())


class NativeK7AuditTests(unittest.TestCase):
    def setUp(self):
        self.reports = {
            "rust": record("rust-typed-witness-localnet-receipt"),
            "cpp": record("cpp-scalar-k7-recovery"),
        }

    def test_raw_projection_for_all_native_receipt_shapes(self):
        sources = [self.reports["cpp"], record("android-localnet-receipt"),
                   *record("swift-localnet-receipts")["runs"]]
        for report in sources:
            pair = CHECK["project"](report)
            self.assertEqual(set(pair), {"deployment", "call"})
            for role, row in pair.items():
                self.assertEqual(set(row), FINALITY["FIELDS"])
                self.assertEqual(row, {k: report[role][k] for k in FINALITY["FIELDS"]})

    def test_receipt_mutations(self):
        for host, source in self.reports.items():
            call = "receipt" if host == "rust" else "call"
            for key, value in (
                ("event", "Deploy"), ("height", "08"), ("extrinsicIndex", True),
                ("contractStateBytes", 1482.0), ("contractStateSha256", "0" * 64),
                ("intentId", source["deployment"]["intentId"]), ("intentId", "a"),
                ("transactionId", source["deployment"]["transactionId"]),
                ("outcome", "partial"), ("privateJournal", "sentinel"),
            ):
                bad = copy.deepcopy(source)
                bad[call][key] = value
                with self.subTest(host=host, field=key), self.assertRaises(ValueError):
                    CHECK["host_pair"](host, bad)

    def test_host_evidence_is_required(self):
        for host, source in self.reports.items():
            fields = dict(manifestSha256="1" * 64, circuitSha256="0" * 64, k=7.0)
            if host == "rust":
                fields.update(privateCommitAfterFinality=1, privateCommits=True, privateRevision="r1",
                              providerCalls=source["providerCalls"][:-1], witnessControlSha256="0" * 64)
                for key, value in (("journalReloaded", 1), ("broadcasts", True), ("boundary", "ordinary"),
                                   ("recoveredSha256", "1" * 64), ("submittedSha256", "2" * 64)):
                    bad = copy.deepcopy(source)
                    bad["recovery"][key] = value
                    with self.subTest(host=host, field=key), self.assertRaises(ValueError):
                        CHECK["host_pair"](host, bad)
            else:
                fields.update(recoveredAfterLostAck=1, sameTransactionBytes=False, providerCallCount=5.0,
                              recoveredTransactionId="0" * 64, sourcePrivateValueMatched=None)
            for key, value in fields.items():
                with self.subTest(host=host, field=key), self.assertRaises(ValueError):
                    CHECK["host_pair"](host, {**source, key: value})

    def test_cross_host_reuse(self):
        pairs = {k: CHECK["host_pair"](k, v) for k, v in self.reports.items()}
        CHECK["distinct"](pairs)
        for field in ("contractAddress", "transactionId", "extrinsicHash"):
            crossed = copy.deepcopy(pairs)
            crossed["cpp"]["call"][field] = pairs["rust"]["call"][field]
            with self.subTest(field=field), self.assertRaises(ValueError):
                CHECK["distinct"](crossed)
        with self.assertRaises(ValueError):
            CHECK["distinct"]({"rust": pairs["rust"]})

    @patch("sys.stderr", new=io.StringIO())
    def test_optional_receipts_are_closed_and_keep_the_submission_boundary(self):
        swift = record("swift-localnet-receipts")["runs"][0]
        for host, source in [("swift", swift), ("android", record("android-localnet-receipt"))]:
            pair = {key: source[key] for key in ("deployment", "call")}
            self.reports[host] = pair
            with self.assertRaises(ValueError):
                CHECK["host_pair"](host, dict(pair, extra="sentinel"))
        seen = []

        @contextmanager
        def ledger(prefix):
            seen.append(prefix)
            yield prefix

        def verify(_endpoint, pair, *_args, **_kwargs):
            return pair

        with patch.dict(CHECK["CHAIN"], disposable_node=ledger), patch.dict(
                FINALITY, capture_start=lambda _: {}, verify=verify):
            for extras in [[], ["swift"], ["android"], ["swift", "android"]]:
                with self.subTest(extras=extras):
                    seen.clear()
                    hosts = ["rust", "cpp", *extras]
                    runners = {name: (lambda _, h=name: self.reports[h]) for name in hosts}
                    result = CHECK["audit"](runners, "auditor", "srs")
                    self.assertEqual(seen, ["noctium-k7-" + host + "-" for host in hosts])
                    self.assertEqual(set(result["receipts"]), set(hosts))
                    if not extras:
                        self.assertNotIn("recovery", result)
                        self.assertIs(result["recoveredSameTransactionAfterLostAcknowledgement"], True)
                        continue
                    self.assertNotIn("recoveredSameTransactionAfterLostAcknowledgement", result)
                    for host in hosts:
                        evidence = result["recovery"][host]
                        if host in extras:
                            self.assertEqual(evidence["boundary"], "acknowledgedSubmit")
                            self.assertIs(evidence["seedless"], True)
                            self.assertNotIn("callbacks", evidence)
                        else:
                            self.assertEqual(evidence["boundary"], "lostSubmitAcknowledgement")
                            self.assertEqual(evidence["callbacks"], 5)
            with self.assertRaises(ValueError):
                CHECK["audit"]({"rust": None, "cpp": None, "unknown": None}, None, None)

    @patch("sys.stderr", new=io.StringIO())
    def test_package_loss_requires_one_discarded_dispatch_on_each_host(self):
        swift = record("swift-localnet-receipts")["runs"][0]
        for host, source in [("swift", swift), ("android", record("android-localnet-receipt"))]:
            pair = {key: source[key] for key in ("deployment", "call")}
            dropped = dict(pair, submitReplyDiscarded=True, callSubmitDispatches=1)
            self.reports[host] = dropped
            with self.assertRaises(ValueError):
                CHECK["host_pair"](host, dropped)
            for bad in [pair, dict(dropped, extra=True), dict(dropped, submitReplyDiscarded=1),
                        dict(dropped, submitReplyDiscarded=False), dict(dropped, callSubmitDispatches=True),
                        dict(dropped, callSubmitDispatches=0), dict(dropped, callSubmitDispatches=2)]:
                with self.subTest(host=host, keys=bad.keys()), self.assertRaises(ValueError):
                    CHECK["host_pair"](host, bad, drop_package_submit=True)

        @contextmanager
        def ledger(prefix):
            yield prefix

        with patch.dict(CHECK["CHAIN"], disposable_node=ledger), patch.dict(
                FINALITY, capture_start=lambda _: {}, verify=lambda _, pair, *a, **kw: pair):
            runners = {key: (lambda _, h=key: self.reports[h]) for key in self.reports}
            result = CHECK["audit"](runners, "auditor", "srs", drop_package_submit=True)
            for host, platform in CHECK["OPTIONAL"].items():
                self.assertEqual(result["recovery"][host],
                                 dict(boundary="lostSubmitAcknowledgement", callSubmitDispatches=1,
                                      seedless=True, platform=platform))
                with self.assertRaisesRegex(ValueError, "package recovery selection"):
                    CHECK["audit"]({k: r for k, r in runners.items() if k != host},
                                   "auditor", "srs", drop_package_submit=True)

    def test_exact_single_rust_selector_without_skips_or_duplicate_report(self):
        success = ("test " + CHECK["SELECTOR"] + " ... ok\n").encode()
        row = json.dumps(self.reports["rust"]).encode() + b"\n"
        self.assertEqual(CHECK["rust_report"](row + success), self.reports["rust"])
        for output in (row, success, row + row + success, row + success * 2, b'{"k":7,"k":8}\n' + success):
            with self.assertRaises(ValueError):
                CHECK["rust_report"](output)

    @patch("sys.stderr", new=io.StringIO())
    def test_order_redaction_and_propagation(self):
        log = []
        start = {"height": "0", "blockHash": FINALITY["GENESIS"]}

        @contextmanager
        def ledger(prefix):
            log.append("open")
            try:
                yield prefix
            finally:
                log.append("close")

        def capture(endpoint):
            log.append("capture")
            return start

        def verify(endpoint, pair, auditor, srs, **kwargs):
            log.append("verify")
            self.assertIs(kwargs["start"], start)
            self.assertEqual((auditor, srs), ("auditor", "srs"))
            return pair

        def runner(host):
            def run(endpoint):
                self.assertIn(host, endpoint)
                log.append(host)
                return dict(self.reports[host], debugPayload="private-sentinel")
            return run

        runners = {key: runner(key) for key in self.reports}
        with patch.dict(CHECK["CHAIN"], disposable_node=ledger), patch.dict(
                FINALITY, capture_start=capture, verify=verify):
            result = CHECK["audit"](runners, "auditor", "srs")
            self.assertEqual(log, ["open", "capture", "rust", "verify", "close",
                                   "open", "capture", "cpp", "verify", "close"])
            public = json.dumps(result)
            for field in ("private-sentinel", '"privateValue"', "sourceResult", "intentId"):
                self.assertNotIn(field, public)
            log.clear()
            with patch.dict(FINALITY, verify=lambda *_args, **_opts: self.fail("rejected")):
                with self.assertRaisesRegex(AssertionError, "rejected"):
                    CHECK["audit"](runners, "auditor", "srs")
            self.assertEqual(log, ["open", "capture", "rust", "close"])


if __name__ == "__main__":
    unittest.main()
