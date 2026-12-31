"""Test that a network run keeps its record when the audit after it fails."""

from contextlib import nullcontext
import json
import os
from pathlib import Path
import runpy
import shlex
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

from test_long_checks import ROOT, checks

EVERY_PULL_REQUEST = True


class NetworkRecords(unittest.TestCase):
    def test_failed_audit_keeps_record(self):
        runner = runpy.run_path(str(ROOT / "scripts/proofs/replay-usual-localnet.py"))
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.addCleanup(os.chdir, ROOT)
        work = Path(folder.name).resolve()
        out = work / "result"
        os.chdir(work)
        out.mkdir()
        checks.link_results(out)

        def run_test(name, env):
            if name.endswith("::network"):
                (env["work"] / "capture.json").write_text(json.dumps({"rows": [{"id": "M.mint"}]}))
            else:
                self.assertTrue(name.endswith("::verify::audit"))
                raise SystemExit("audit failed")

        for suite in ("usual-network", "client-network"):
            command = next(cmd for cmd in checks.SUITES[suite] if "replay-usual-localnet.py" in cmd)
            with (self.subTest(suite=suite),
                  mock.patch.object(sys, "argv", shlex.split(command)[2:]),
                  mock.patch.dict(runner["main"].__globals__, WORK=work,
                                  prepare=lambda path, client: {"work": path}, run_test=run_test),
                  mock.patch.dict(runner["BOUNDED"], disposable_node=nullcontext)):
                with self.assertRaisesRegex(SystemExit, "audit failed"):
                    runner["main"]()
                record = json.loads((out / checks.EVIDENCE[suite]).read_text())
                self.assertEqual(record["capture"]["rows"], [{"id": "M.mint"}])
                self.assertEqual("clients" in record["capture"], suite == "client-network")


if __name__ == "__main__":
    unittest.main()
