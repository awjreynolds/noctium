"""Plant faults in the kept run of the three hosts, and ask what its page still confirms."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import test_host_run as full

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
RESULTS = runpy.run_path(str(ROOT / "scripts/host-results.py"))
SCOPE = RESULTS["table"].__globals__
HEAD = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
LINK = "https://github.com/awjreynolds/noctium/actions/runs/1"


def a_run():
    """Return the small record of a complete stand-in record, at a commit of this history."""
    raw = json.dumps(full.a_record()).encode()
    return RESULTS["kept"](raw, LINK, full.COMMIT) | {"commit": HEAD}


def confirmed(run):
    """Return each host and result that the program confirms."""
    return {(host, result.title) for host, states in RESULTS["table"](run).items()
            for result, state in zip(SCOPE["RESULTS"], states, strict=True) if state == "confirmed"}


class HostResults(unittest.TestCase):
    def setUp(self):
        self.run_ = a_run()
        self.all = confirmed(self.run_)

    def test_every_result_with_a_check_is_confirmed_and_no_other(self):
        for result in RESULTS["RESULTS"]:
            for host in RESULTS["HOSTS"]:
                with self.subTest(result=result.title, host=host):
                    self.assertEqual((host, result.title) in self.all,
                                     host in result.cases and bool(result.checks))
            self.assertNotEqual(bool(result.checks), bool(result.missing), result.title)

    def test_the_page_of_this_checkout_is_the_one_that_the_program_writes(self):
        self.assertEqual(RESULTS["PAGE"].read_text(), RESULTS["page"](RESULTS["current"]()))

    def test_a_host_without_a_run_is_unconfirmed(self):
        self.assertEqual(confirmed(None), set())
        self.assertNotIn("| confirmed", RESULTS["page"](None))
        for case in RESULTS["CHECK"]["CASES"]:
            run = deepcopy(self.run_)
            del run["counts"][case]
            lost = {(host, result.title) for result in RESULTS["RESULTS"] if result.checks
                    for host, cases in result.cases.items() if case in cases}
            with self.subTest(case=case):
                self.assertTrue(lost)
                self.assertEqual(confirmed(run), self.all - lost)

    def test_a_missing_or_other_count_confirms_no_result_of_its_case(self):
        for case, counts in self.run_["counts"].items():
            for name in counts:
                for value in (None, "unconfirmed", 99 if name != "storeRetries" else 0):
                    run = deepcopy(self.run_)
                    run["counts"][case][name] = value
                    if value is None:
                        del run["counts"][case][name]
                    with self.subTest(case=case, name=name, value=value):
                        self.assertLess(confirmed(run), self.all)

    def test_a_record_of_another_commit_is_refused_or_unconfirmed(self):
        raw = json.dumps(full.a_record()).encode()
        with self.assertRaisesRegex(SystemExit, "the record is of another commit"):
            RESULTS["kept"](raw, LINK, full.OTHER)
        run = self.run_ | {"commit": full.OTHER}
        self.assertEqual(confirmed(run), set())
        self.assertIn("The commit of the run is not in this history.", RESULTS["page"](run))

    def test_a_run_of_another_target_node_contract_or_without_a_link_is_unconfirmed(self):
        places = [(name,) for name in ("run", "commit", "recordSha256", "target", "node", "build")]
        places += [("target", name) for name in self.run_["target"]]
        places += [("node", name) for name in ("image", "version", "ledger")]
        places += [("build", name) for name in ("circuitSha256", "verifierKeySha256")]
        for *above, name in places:
            for gone in (False, True):
                run = deepcopy(self.run_)
                holder = run[above[0]] if above else run
                holder[name] = {} if isinstance(holder[name], dict) else "other"
                if gone:
                    del holder[name]
                with self.subTest(place=(*above, name), gone=gone):
                    self.assertEqual(confirmed(run), set())
                    self.assertIn("Every result is unconfirmed:", RESULTS["page"](run))

    def test_a_result_whose_check_was_removed_is_unconfirmed(self):
        result = RESULTS["RESULTS"][0]
        for checks in ((), ((RESULTS["RUN_CHECK"], "def no_such_check("),)):
            changed = RESULTS["Result"](result.title, result.issue, result.cases, checks)
            with self.subTest(checks=checks), patch.dict(SCOPE, RESULTS=(changed,)):
                self.assertEqual(confirmed(self.run_), set())

    def test_a_paused_host_has_no_total_and_no_column(self):
        case = RESULTS["Result"]("One result", 99, {"swift": ("rust-restart",), "rust": ("rust-restart",)},
                                 ((RESULTS["RUN_CHECK"], "def check_chain("),))
        with patch.dict(SCOPE, RESULTS=(case,), HOSTS={"rust": "Rust", "swift": "Swift"}):
            results = RESULTS["table"](self.run_)
            self.assertEqual(results["swift"], ["confirmed"])
            self.assertEqual(RESULTS["counted"](results), {"rust": (1, 1)})
            self.assertNotIn("Swift", RESULTS["page"](self.run_))

    def test_only_a_checked_record_with_a_link_is_kept(self):
        with TemporaryDirectory() as directory:
            record, small = Path(directory) / "record.json", Path(directory) / "small.json"
            record.write_text(json.dumps(full.a_record()))
            with patch.dict(SCOPE, KEPT=small):
                with self.assertRaisesRegex(SystemExit, "no link to a run"):
                    RESULTS["keep"](record, "https://example.com/1", full.COMMIT)
                RESULTS["keep"](record, LINK, full.COMMIT)
                self.assertEqual(RESULTS["current"]() | {"commit": HEAD}, self.run_)
                small.unlink()
                broken = full.a_record()
                del broken["cases"]["node-lost"]
                record.write_text(json.dumps(broken))
                with self.assertRaisesRegex(SystemExit, "node-lost did not run"):
                    RESULTS["keep"](record, LINK, full.COMMIT)
                self.assertFalse(small.exists())


if __name__ == "__main__":
    unittest.main()
