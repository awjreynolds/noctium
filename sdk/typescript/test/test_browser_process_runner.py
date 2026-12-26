"""Check the live runner's audit order with an isolated browser page and no ledger."""
from contextlib import nullcontext
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import Mock, patch

import replay_browser_process as process
import replay_browser_interruption as worker

RUNS = runpy.run_path(str(worker.ROOT / "tests/synthetic_scalar_runs.py"))
BUILD = {"buildSha256": {}, "toolVersions": {}}


class LiveProcessRunner(unittest.TestCase):
    def test_audit_and_provider_trace_required_inside_ledger(self):
        rows, first = RUNS["continuation"]("runner"), RUNS["start"]("runner")
        events = []

        class Ledger:
            def __enter__(self):
                events.append("open")
                return "endpoint"

            def __exit__(self, *_):
                events.append("close")

        def verify(endpoint, pending, auditor, srs, *, start):
            self.assertEqual((endpoint, pending, start), ("endpoint", rows, first))
            self.assertEqual(auditor.name, "sdk_scalar_receipt_audit")
            self.assertEqual(srs.name, "srs")
            events.append("audit")
            return pending

        def trace(pending):
            self.assertEqual(pending, rows)
            events.append("trace")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            web = root / "web"
            web.mkdir()
            schedule = Mock()
            schedule.verify.side_effect = trace
            fake = {"capture_start": lambda _: first, "verify_continuation": verify}
            with (patch.object(process.runpy, "run_path", return_value={"disposable_node": lambda *a, **k: Ledger()}),
                  patch.object(worker, "prepared", return_value=nullcontext((b"op", {}, BUILD, root, web, root))),
                  patch.dict(process.os.environ, CHROME="test-chrome"),
                  patch.dict(worker.FINALITY, fake),
                  patch.object(process.server, "run", return_value=({}, schedule)),
                  patch.object(process, "projection", return_value=rows) as projection):
                actual = process.run(root)
            projection.assert_called_once_with(b"op", {}, {})
            self.assertEqual(events, ["open", "trace", "audit", "close"])
            self.assertEqual(actual, process.report(first, rows, worker.harness(), process.drivers(), BUILD))
            self.assertFalse((web / "browser-process.html").exists())


if __name__ == "__main__":
    unittest.main()
