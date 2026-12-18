"""Offline controls for current and retained SDK journal-rejection evidence."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import patch

ROOT = next(parent for parent in Path(__file__).resolve().parents
            if (parent / "sdk/typescript/test/replay_corpus.py").is_file())
with patch.object(sys, "path", [str(ROOT / "tests"), str(ROOT / "sdk/typescript/test"), *sys.path]):
    SDK = runpy.run_path(str(ROOT / "sdk/typescript/test/check-scalar-profile.py"))
    import replay_corpus as corpus

WORKERS = {
    "nodeWorker": ROOT / "sdk/node/tests/localnet-replay.mjs",
    "browserWorker": ROOT / "sdk/web/tests/transaction-replay.mjs",
}
PROGRESS_FLAGS = (
    "preparedProgressInterruptedOnBothHosts",
    "committedProgressInterruptedOnBothHosts",
    "staleJournalRevisionRejectedOnBothHosts",
)


def report(name):
    raw = SDK["head_report"](name)
    if sha256(raw).hexdigest() != SDK["HEAD_REPORTS"][name]:
        raise ValueError(f"unexpected retained {name} report")
    return json.loads(raw)


class WorkerPinSeparation(unittest.TestCase):
    def test_live_worker_validation_rejects_the_historical_browser(self):
        live = {name: sha256(path.read_bytes()).hexdigest() for name, path in WORKERS.items()}
        corpus.verify_replay_workers(live)
        old = report("read-guard")["buildSha256"]
        self.assertNotEqual(live["browserWorker"], old["browserWorker"])
        with self.assertRaisesRegex(ValueError, "unexpected SDK replay worker"):
            corpus.verify_replay_workers(dict(live, browserWorker=old["browserWorker"]))

    def test_historical_reports_do_not_follow_a_live_worker_update(self):
        cases = (
            ("progress", corpus.progress_fields),
            ("bootstrap", lambda summary: corpus.progress_fields(summary, bootstrap=True)),
            ("read-guard", corpus.read_guard_fields),
        )
        live = dict(corpus.REPLAY_WORKERS, browserWorker="1" * 64, nodeWorker="2" * 64)
        with patch.dict(corpus.REPLAY_WORKERS, live):
            corpus.verify_replay_workers(live)
            for name, validate in cases:
                with self.subTest(report=name):
                    summary = report(name)
                    validate(summary)
                    crossed = deepcopy(summary)
                    crossed["buildSha256"]["browserWorker"] = live["browserWorker"]
                    with self.assertRaises(ValueError):
                        validate(crossed)


class JournalRejectionReport(unittest.TestCase):
    def setUp(self):
        self.read_guard = report("read-guard")
        self.journal = report("journal-rejection")

    def test_projection_preserves_read_guard_edition_scope(self):
        projection = corpus.audit_fields(self.journal, bootstrap=True, read_guard_edition=True)
        with self.assertRaises(ValueError):
            corpus.audit_fields(self.journal, bootstrap=True, current_edition=True)
        self.assertEqual(
            corpus.journal_rejection_fields(self.journal),
            dict(projection, sdkSupplementSha256=self.journal["sdkSupplementSha256"],
                 **dict.fromkeys(PROGRESS_FLAGS, True)),
        )
        self.assertNotEqual(self.journal["publicReceipts"], self.read_guard["publicReceipts"])

    def test_crossed_artifact_and_worker_pins_fail_on_both_reports(self):
        for validate, summary, other in (
            (corpus.journal_rejection_fields, self.journal, self.read_guard),
            (corpus.read_guard_fields, self.read_guard, self.journal),
        ):
            for keys in (
                ("browserWorker",),
                ("browserAdapter",),
                ("archive",),
                ("installedFiles",),
                ("browserWorker", "browserAdapter", "archive", "installedFiles"),
            ):
                with self.subTest(check=validate.__name__, keys=keys):
                    original = summary["buildSha256"]
                    substituted = other["buildSha256"]
                    self.assertTrue(all(original[key] != substituted[key] for key in keys))
                    crossed = deepcopy(summary)
                    crossed["buildSha256"].update((key, substituted[key]) for key in keys)
                    with self.assertRaises(ValueError):
                        validate(crossed)

    def test_retained_journal_report_does_not_follow_a_live_worker_update(self):
        expected = corpus.journal_rejection_fields(self.journal)
        live = dict(corpus.REPLAY_WORKERS, browserWorker="1" * 64, nodeWorker="2" * 64)
        with patch.dict(corpus.REPLAY_WORKERS, live):
            corpus.verify_replay_workers(live)
            with self.assertRaisesRegex(ValueError, "unexpected SDK replay worker"):
                corpus.verify_replay_workers(self.journal["buildSha256"])
            self.assertEqual(corpus.journal_rejection_fields(self.journal), expected)

    def test_required_progress_claims_are_strict_booleans(self):
        for field in PROGRESS_FLAGS:
            missing = self.journal.copy()
            del missing[field]
            with self.subTest(field=field, mode="missing"), self.assertRaises(ValueError):
                corpus.journal_rejection_fields(missing)
            for invalid in (False, 1, "true"):
                with self.subTest(field=field, invalid=invalid), self.assertRaises(ValueError):
                    corpus.journal_rejection_fields(dict(self.journal, **{field: invalid}))


class TerminalLossReport(unittest.TestCase):
    def test_retained_terminal_family_dispatch_uses_both_workers(self):
        names = ("journal-rejection", "terminal-loss", "terminal-crossed", "terminal-node-crossed")
        node_crossed_name = "terminal-node-crossed"
        records = {name: report(name) for name in names}
        node_crossed = corpus.TERMINAL_NODE_CROSSED_WORKERS
        chrome_crossed = records["terminal-crossed"]["buildSha256"]
        self.assertIn(node_crossed_name, corpus.RETAINED_SCENARIO_NAMES)
        self.assertEqual(node_crossed["browserWorker"], chrome_crossed["browserWorker"])
        self.assertNotEqual(node_crossed["nodeWorker"], chrome_crossed["nodeWorker"])

        with patch.dict(corpus.REPLAY_WORKERS, dict.fromkeys(WORKERS, "0" * 64)):
            for name, summary in records.items():
                self.assertEqual(corpus.retained_receipt_fields(summary),
                                 corpus.retained_receipt_fields(summary, expected=name))
                for other in names:
                    if other != name:
                        with self.subTest(report=name, expected=other), self.assertRaises(ValueError):
                            corpus.retained_receipt_fields(summary, expected=other)

        mixed = deepcopy(records["terminal-loss"])
        # Neither report uses the new Node worker with the old terminal-loss browser worker.
        mixed["buildSha256"]["nodeWorker"] = node_crossed["nodeWorker"]
        for expected in (None, "terminal-loss", node_crossed_name):
            with self.subTest(expected=expected), self.assertRaises(ValueError):
                corpus.retained_receipt_fields(mixed, expected=expected)

    def test_terminal_crossed_requires_the_new_browser_and_same_node_worker(self):
        old = report("terminal-loss")
        new = report("terminal-crossed")
        field = corpus.TERMINAL_LOSS_CLAIM
        self.assertIs(corpus.terminal_crossed_fields(new)[field], True)
        for key in ("archive", "installedFiles", "nodeWorker"):
            self.assertEqual(old["buildSha256"][key], new["buildSha256"][key])
        for invalid in (False, 1, "true", None):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                corpus.terminal_crossed_fields({**new, field: invalid})
        for validate, original, other in (
            (corpus.terminal_crossed_fields, new, old),
            (corpus.terminal_loss_fields, old, new),
        ):
            crossed = deepcopy(original)
            crossed["buildSha256"]["browserWorker"] = other["buildSha256"]["browserWorker"]
            with self.subTest(check=validate.__name__), self.assertRaises(ValueError):
                validate(crossed)

    def test_one_package_but_distinct_drivers(self):
        before = report("journal-rejection")
        after = report("terminal-loss")
        for field in ("archive", "installedFiles", "browserAdapter"):
            self.assertEqual(before["buildSha256"][field], after["buildSha256"][field])
        for validate, original, other in (
            (corpus.terminal_loss_fields, after, before),
            (corpus.journal_rejection_fields, before, after),
        ):
            validate(original)
            for worker in WORKERS:
                crossed = deepcopy(original)
                crossed["buildSha256"][worker] = other["buildSha256"][worker]
                with self.subTest(worker=worker, check=validate.__name__), self.assertRaises(ValueError):
                    validate(crossed)

    def test_terminal_claim_requires_exact_true_and_new_workers(self):
        field = corpus.TERMINAL_LOSS_CLAIM
        terminal = report("terminal-loss")
        self.assertIs(corpus.terminal_loss_fields(terminal)[field], True)
        del terminal[field]
        with self.assertRaises(ValueError):
            corpus.terminal_loss_fields(terminal)
        for invalid in (1, False, "true", None):
            with self.subTest(value=invalid), self.assertRaises(ValueError):
                corpus.terminal_loss_fields({**terminal, field: invalid})
        with self.assertRaises(ValueError):
            corpus.journal_rejection_fields({**report("journal-rejection"), field: True})


if __name__ == "__main__":
    unittest.main()
