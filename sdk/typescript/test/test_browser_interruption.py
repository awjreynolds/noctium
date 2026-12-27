"""Check the browser interruption report on synthetic receipts, without a ledger."""
from copy import deepcopy
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

import replay_browser_interruption as browser

RUNS = runpy.run_path(str(browser.ROOT / "tests/synthetic_scalar_runs.py"))
BUILD = {"buildSha256": {"archive": "a" * 64}, "toolVersions": {"chrome": "1.2.3.4"}}


class BrowserInterruption(unittest.TestCase):
    def setUp(self):
        self.rows, self.start = RUNS["continuation"]("browser"), RUNS["start"]("browser")

    def test_the_report_names_its_build_and_harness(self):
        report = browser.report(self.start, self.rows, browser.harness(), BUILD)
        self.assertEqual({key: report[key] for key in BUILD}, BUILD)
        self.assertEqual(report["harnessSha256"], browser.harness())
        self.assertIs(report["releaseApproved"], False)

    def test_finality_and_start(self):
        late = {"height": self.rows["deployment"]["height"], "blockHash": "1" * 64}
        with self.assertRaisesRegex(ValueError, "deployment before or at start$"):
            browser.report(late, self.rows, {}, BUILD)
        crossed = [{**self.rows, "call": self.rows["secondCall"], "secondCall": self.rows["call"]}]
        for role in self.rows:
            changed = deepcopy(self.rows)
            changed[role]["contractStateSha256"] = "0" * 64
            crossed += [changed, {key: row for key, row in self.rows.items() if key != role}]
        for rows in crossed:
            with self.assertRaisesRegex(ValueError, "state digest$" if len(rows) == 3 else "continuation fields$"):
                browser.report(self.start, rows, {}, BUILD)

    def test_live_projection_requires_all_flags(self):
        host = dict.fromkeys(browser.FLAGS, True)
        host["followupReceipt"] = self.rows["secondCall"]
        pair = {key: self.rows[key] for key in ("deployment", "call")}
        with patch.object(browser, "check_live_host", return_value=pair) as live:
            self.assertEqual(browser.projection(b"op", host, {}), self.rows)
            live.assert_called_once_with(b"op", "browser", host, True, {}, browser.FINALITY["validate"])
            for key in browser.FLAGS:
                for bad in (1, False, None):
                    with self.subTest(key=key, bad=bad), self.assertRaisesRegex(ValueError, "missing interrupted"):
                        browser.projection(b"op", {**host, key: bad}, {})

    def test_no_ledger_starts_without_the_recorded_build(self):
        started = []
        node = {"disposable_node": lambda *_, **__: started.append("node")}
        with tempfile.TemporaryDirectory() as scratch, \
                patch.object(browser, "verify_qualification", return_value=b"op"), \
                patch.object(browser, "build_identity", return_value={}), \
                patch.object(browser, "compare_build", side_effect=ValueError("no reviewed archive")), \
                patch.object(browser.runpy, "run_path", return_value=node), \
                patch.dict(browser.os.environ, CARGO_TARGET_DIR=scratch):
            (Path(scratch) / "protocols.json").write_text("{}")
            with self.assertRaisesRegex(ValueError, "no reviewed archive"):
                browser.run(Path(scratch))
        self.assertEqual(started, [])

    def test_stage_rejects_corruption_links_and_extra_files(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch).resolve()
            web = root / "web"
            web.mkdir()
            target = web / "mode.json"
            expected = {target.name: browser.sha(b"original")}
            target.write_bytes(b"original")
            browser.verify_stage(web, expected)
            target.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "^changed browser input: served asset$"):
                browser.verify_stage(web, expected)
            target.write_bytes(b"original")
            extra = web / "extra"
            extra.touch()
            with self.assertRaisesRegex(ValueError, "unexpected served"):
                browser.verify_stage(web, expected)
            extra.unlink()
            target.rename(root / "original")
            target.symlink_to(root / "original")
            with self.assertRaisesRegex(ValueError, "linked input"):
                browser.verify_stage(web, expected)

    def test_driver_change_during_preparation(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch).resolve()
            drivers = browser.harness()
            web = root / "web"
            web.mkdir()
            for source in browser.HARNESS.values():
                (root / source).write_bytes((browser.HERE / source).read_bytes())
            with patch.object(browser, "HERE", root):
                browser.stage_drivers(web, drivers)
                browser.verify_stage(web, drivers)
                for source in browser.HARNESS.values():
                    path = root / source
                    original = path.read_bytes()
                    path.write_bytes(original + b" ")
                    with self.assertRaisesRegex(ValueError, "^changed browser input: driver$"):
                        browser.stage_drivers(web, drivers)
                    path.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
