"""Local checks for disposable token bundles and exact Rust test selection."""

from contextlib import redirect_stderr
import io
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/replay-confidential-token-full-bundles.py"
MAIN = runpy.run_path(str(SCRIPT))["main"]
MODULE = MAIN.__globals__


class BundleReplayTests(unittest.TestCase):
    def test_owned_work_removed_on_success_failure_and_interrupt(self):
        root = ROOT / "build/experiments"
        root.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root) as work:
            default = Path(work) / "retained"
            default.mkdir()
            marker = default / "manifest-pins.json"
            marker.write_text("existing")
            for failure in (None, RuntimeError, KeyboardInterrupt):
                with self.subTest(failure=failure):
                    created = []

                    def simulate(args, output):
                        self.assertTrue(args.check_mint_failure)
                        self.assertEqual(output.parent.parent, Path(work))
                        created.append(output.parent)
                        output.mkdir()
                        (output / "key").write_text("one run")
                        if failure:
                            raise failure()

                    with patch.dict(MODULE, DEFAULT_OUT=default, qualify=simulate), \
                            patch.object(sys, "argv", [str(SCRIPT), "--check-mint-failure"]):
                        if failure:
                            with self.assertRaises(failure):
                                MAIN()
                        else:
                            MAIN()
                    self.assertEqual(len(created), 1)
                    self.assertFalse(created[0].exists())
                    self.assertEqual(marker.read_text(), "existing")

    def test_no_ambiguous_retention_or_skipped_keygen(self):
        for extra in (["--output", "build/explicit"], ["--preflight-only"]):
            with self.subTest(extra=extra), self.assertRaises(SystemExit) as error, \
                    patch.object(sys, "argv", [str(SCRIPT), "--check-mint-failure", *extra]), \
                    redirect_stderr(io.StringIO()):
                MAIN()
            self.assertEqual(error.exception.code, 2)

    def test_require_named_rust_test_and_exact_count(self):
        def check(stdout):
            def fake(*args, **kwargs):
                self.assertEqual(args[-4:], ("check_me", "--", "--ignored", "--exact"))
                return subprocess.CompletedProcess(args, 0, stdout, "")

            with patch.dict(MODULE, run=fake):
                MODULE["exact_test"]({}, ["--lib"], "check_me")

        good = "test check_me ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored;\n"
        check(good)
        for stdout in ("", good * 2, "test extra ... ok\n" + good,
                       good.replace("check_me", "other"), good.replace("1 passed", "0 passed"),
                       good.replace("1 passed", "2 passed")):
            with self.subTest(stdout=stdout), self.assertRaises(RuntimeError):
                check(stdout)


if __name__ == "__main__":
    unittest.main()
