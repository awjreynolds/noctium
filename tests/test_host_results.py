"""Plant faults in the kept run of the three hosts, and ask what its page still confirms."""
from copy import deepcopy
from dataclasses import replace
import hashlib
import json
from pathlib import Path
import re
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
BEFORE = "33f9fd3e0a5324212ad94dc50cf699243f508c8c"
EMPTY = hashlib.sha256(b"").hexdigest()


def a_run():
    """Return the small record of a complete stand-in record, at a commit of this history."""
    raw = json.dumps(full.a_record()).encode()
    return RESULTS["kept"](raw, LINK, full.COMMIT) | {"commit": HEAD}


def rows(run):
    """Return the title, the issue and the word for Rust, Node and Chrome of each row on the page."""
    found = re.findall(r"^\| ([^|]+) \| \[#(\d+)\]\([^)]+\) \| ([^|]+) \| ([^|]+) \| ([^|]+) \|",
                       RESULTS["page"](run), re.M)
    return [(title, int(issue), *words) for title, issue, *words in found]


def confirmed(run):
    """Return each host and row that the page confirms."""
    return {(host, title) for title, _, *words in rows(run)
            for host, word in zip(("rust", "node", "chrome"), words, strict=True) if word == "confirmed"}


def of(hosts, *titles):
    return {(host, title) for host in hosts.split() for title in titles}


YES, NO, OUT = "confirmed", "unconfirmed", "not asked"
NORMAL = "A normal answer: each call is final on the node"
LOST = "A lost answer: each call is final on the node"
APP_FILES = "The same app files in all four app cases"
FINAL = "The same final states: deployment and first call on all hosts, second call on Node and Chrome"
OLD = "Old writes are refused"
RACE = ("Two workers: one broadcast and one private update", "Two workers: the sealed bytes stay the same",
        "Two workers: the old writer is refused",
        "Two workers: a cached receipt, no second broadcast, no new private commit")
REQUIRED = [
    ("One package archive, with the same digest before and after the run", 2673, OUT, YES, YES),
    ("The package files that each host loaded", 2673, OUT, YES, YES),
    ("The generated client is the unchanged output of the compiler", 2673, OUT, YES, YES),
    (APP_FILES, 2673, OUT, YES, YES),
    ("The callbacks in the expected order", 2673, YES, YES, YES),
    ("A declined approval is a refusal", 2673, YES, YES, YES),
    ("Nothing is sent after the refusal", 2673, YES, YES, YES),
    (NORMAL, 2673, OUT, YES, YES),
    (LOST, 2673, YES, YES, YES),
    ("After a restart the host finds its call again", 2673, YES, YES, YES),
    (OLD, 2673, OUT, YES, YES),
    ("One private update for the first call", 2673, YES, YES, YES),
    ("One private update for the second call of the app", 2673, OUT, YES, YES),
    ("A person reviewed the run", 2673, OUT, NO, NO),
    ("The circuit size comes from the bundle", 1657, YES, OUT, YES),
    ("The rows of the node agree with the receipts", 1657, YES, OUT, YES),
    (FINAL, 1657, YES, YES, YES),
    *((title, 1657, OUT, OUT, YES) for title in RACE)]
APP_ROWS = [title for title, _, _, node, _ in REQUIRED if node == YES]
APP_ONLY = [title for title in APP_ROWS if title not in (NORMAL, LOST)]
RESTARTED = [title for title, _, rust, *_ in REQUIRED if rust == YES]
COMPARED = of("node chrome", APP_FILES) | of("rust node chrome", FINAL)
NEEDED = {
    "node-normal": of("node", NORMAL, *APP_ONLY) | COMPARED,
    "node-lost": of("node", LOST, *APP_ONLY) | COMPARED,
    "chrome-normal": of("chrome", NORMAL, *APP_ONLY) | COMPARED,
    "chrome-lost": of("chrome", LOST, *APP_ONLY) | COMPARED,
    "rust-restart": of("rust", *RESTARTED) | of("rust node chrome", FINAL),
    "chrome-restart": of("chrome", *(title for title in RESTARTED if title != LOST))
                      | of("rust node chrome", FINAL),
    "chrome-two-workers": of("chrome", *RACE)}


class HostResults(unittest.TestCase):
    def setUp(self):
        self.run_ = a_run()
        self.all = confirmed(self.run_)

    def test_the_page_has_each_required_row_with_its_words(self):
        self.assertEqual(rows(self.run_), REQUIRED)
        earlier = deepcopy(self.run_)
        del earlier["appEvidence"], earlier["packageFiles"]
        for name in full.CHECK["APP_CASES"]:
            del earlier["counts"][name]["secondPrivateUpdates"]
        gaps = ("The package files that each host loaded", "One private update for the second call of the app")
        self.assertEqual(confirmed(earlier), self.all - of("node chrome", *gaps))
        for title in gaps:
            self.assertIn("- " + title, RESULTS["page"](earlier))
            self.assertNotIn("- " + title, RESULTS["page"](self.run_))

    def test_a_kept_run_needs_the_measured_files_and_revisions(self):
        for name in full.CHECK["APP_CASES"]:
            for key in ("privateRevisions", "loaded"):
                run = deepcopy(self.run_)
                del run["appEvidence"][name][key]
                self.assertEqual(confirmed(run), self.all - NEEDED[name])

    def test_a_removed_row_is_missed_on_the_page(self):
        fewer = tuple(result for result in RESULTS["RESULTS"] if result.title != OLD)
        with patch.dict(SCOPE, RESULTS=fewer):
            found = rows(self.run_)
        self.assertEqual([row for row in REQUIRED if row not in found], [(OLD, 2673, OUT, YES, YES)])

    def test_a_row_of_the_wrong_case_is_noticed(self):
        wrong = tuple(replace(result, cases={"node": ("node-lost",), "chrome": ("chrome-lost",)})
                      if result.title == NORMAL else result for result in RESULTS["RESULTS"])
        with patch.dict(SCOPE, RESULTS=wrong):
            self.assertIn(("node", NORMAL), self.without("node-normal"))
            self.assertNotEqual(self.without("node-normal"), self.all - NEEDED["node-normal"])

    def without(self, case):
        """Return what the page confirms when one case did not run."""
        run = deepcopy(self.run_)
        del run["counts"][case]
        return confirmed(run)

    def test_a_missing_case_withdraws_its_rows_and_each_comparison_with_it(self):
        self.assertEqual(NEEDED.keys(), RESULTS["CHECK"]["CASES"].keys())
        for case, lost in NEEDED.items():
            with self.subTest(case=case):
                self.assertLessEqual(lost, self.all)
                self.assertEqual(self.without(case), self.all - lost)

    def test_missing_counts_confirm_nothing(self):
        for value in (None, [], "other", {}):
            with self.subTest(value=value):
                self.assertEqual(confirmed(self.run_ | {"counts": value}), set())
        del self.run_["counts"]
        self.assertEqual(confirmed(self.run_), set())

    def test_a_missing_build_digest_withdraws_each_host_that_used_it(self):
        used = {"bundle": "rust node chrome", "package": "node chrome", "client": "node chrome"}
        for name, hosts in used.items():
            for value in (None, 7, "other", "0" * 64, EMPTY):
                run = deepcopy(self.run_)
                run["build"][name] = value
                if value is None:
                    del run["build"][name]
                with self.subTest(name=name, value=value):
                    kept = {row for row in self.all if row[0] not in hosts.split()}
                    self.assertEqual(confirmed(run), kept - of("rust", FINAL))
                    self.assertIn("unconfirmed", RESULTS["page"](run).split("| Node | ")[1].split("\n")[0])

    def test_a_commit_without_the_suite_or_an_empty_digest_is_no_run(self):
        for change, reason in (({"commit": BEFORE}, "had no host suite"),
                               ({"recordSha256": "0" * 64}, "no correct recordSha256"),
                               ({"recordSha256": EMPTY}, "no correct recordSha256")):
            with self.subTest(change=change):
                self.assertEqual(confirmed(self.run_ | change), set())
                self.assertIn(reason, RESULTS["page"](self.run_ | change))
        subprocess.run(["git", "merge-base", "--is-ancestor", BEFORE, "HEAD"], cwd=ROOT, check=True)

    def test_the_page_shows_the_digest_and_how_to_check_it(self):
        page = RESULTS["page"](self.run_)
        for text in (self.run_["recordSha256"], "gh run view 1 --json displayTitle,conclusion",
                     "gh run download 1", "cannot be known offline",
                     "Later edits of a host or the compiler do not"):
            self.assertIn(text, page)

    def test_since_names_the_rust_host_and_the_releases(self):
        for path in ("midnight-releases.json", "runtime/tests/typed_witness_localnet.rs"):
            self.assertIn(path, RESULTS["SOURCES"])
        source = (ROOT / "runtime/tests/typed_witness_localnet.rs").read_text()
        for part in re.findall(r'#\[path = "([^"]+)"\]', source):
            path = f"runtime/tests/{part}"
            self.assertTrue(any(path == name or path.startswith(name + "/") for name in RESULTS["SOURCES"]), path)
        for name in RESULTS["SOURCES"]:
            self.assertTrue((ROOT / name).exists(), name)

    def test_the_page_of_this_checkout_is_the_one_that_the_program_writes(self):
        self.assertEqual(RESULTS["PAGE"].read_text(), RESULTS["page"](RESULTS["current"]()))

    def test_a_host_without_a_run_is_unconfirmed(self):
        self.assertEqual(confirmed(None), set())
        self.assertNotIn("| confirmed", RESULTS["page"](None))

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
            changed = replace(result, checks=checks)
            with self.subTest(checks=checks), patch.dict(SCOPE, RESULTS=(changed,)):
                self.assertEqual(confirmed(self.run_), set())

    def test_a_paused_host_has_no_total_and_no_column(self):
        case = RESULTS["Result"]("One result", 99, {"swift": ("rust-restart",), "rust": ("rust-restart",)},
                                 ((RESULTS["RUN_CHECK"], "def check_chain("),))
        with patch.dict(SCOPE, RESULTS=(case,), HOSTS={"rust": "Rust", "swift": "Swift"},
                        USED={"rust": ("bundle",), "swift": ("bundle",)}):
            results = RESULTS["table"](self.run_)
            self.assertEqual(results["swift"], ["confirmed"])
            self.assertEqual(RESULTS["counted"](results), {"rust": (1, 1)})
            self.assertNotIn("Swift", RESULTS["page"](self.run_))

    def test_only_a_checked_record_with_a_link_is_kept(self):
        with TemporaryDirectory() as directory:
            record, small = Path(directory) / "record.json", Path(directory) / "small.json"
            whole = full.replaced(full.a_record(), full.COMMIT, HEAD)
            record.write_text(json.dumps(whole))
            with patch.dict(SCOPE, KEPT=small):
                with self.assertRaisesRegex(SystemExit, "no link to a run"):
                    RESULTS["keep"](record, "https://example.com/1", HEAD)
                RESULTS["keep"](record, LINK, HEAD)
                self.assertEqual(rows(RESULTS["current"]()), REQUIRED)
                small.unlink()
                record.write_text(json.dumps(full.replaced(whole, HEAD, BEFORE)))
                with self.assertRaisesRegex(SystemExit, "had no host suite"):
                    RESULTS["keep"](record, LINK, BEFORE)
                self.assertFalse(small.exists())
                broken = deepcopy(whole)
                del broken["cases"]["node-lost"]
                record.write_text(json.dumps(broken))
                with self.assertRaisesRegex(SystemExit, "node-lost did not run"):
                    RESULTS["keep"](record, LINK, HEAD)
                self.assertFalse(small.exists())


if __name__ == "__main__":
    unittest.main()
