import copy
import json
import runpy
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/factory-queue-snapshot.py"
replay = runpy.run_path(str(SCRIPT))["replay"]
MAIN = "1" * 40
HEAD = "2" * 40
NEW_HEAD = "3" * 40


def ok(body):
    return {"status": 200, "complete": True, "body": body}


def pull(number, head=HEAD, base=MAIN):
    return {"number": number, "draft": False, "head": {"sha": head}, "base": {"sha": base, "ref": "main"}}


def checks(head, status="completed", conclusion="success"):
    return ok({"total_count": 1, "check_runs": [{
        "id": 11, "name": "Compiler", "head_sha": head,
        "status": status, "conclusion": conclusion,
    }]})


def issue(number, owners=(), labels=()):
    return {
        "number": number,
        "assignees": [{"login": name} for name in owners],
        "labels": [{"name": name} for name in labels],
    }


def fixture():
    return {
        "main": ok({"object": {"sha": MAIN}}),
        "pulls": ok([pull(40)]),
        f"checks/{HEAD}": checks(HEAD),
        "reviews/40": ok([]),
        "issues": ok([
            issue(1, owners=("awjreynolds",)),
            issue(2, labels=("ready",)),
            issue(3, owners=("someone-else",), labels=("ready",)),
            {**issue(40, labels=("ready",)), "pull_request": {}},
        ]),
        "blockers/1": ok([]),
        "blockers/2": ok([{"number": 1, "state": "open"}]),
    }


class FactoryQueueSnapshotTests(unittest.TestCase):
    def setUp(self):
        self.capture = fixture()
        self.previous = replay(self.capture, "awjreynolds")
        self.assertEqual(self.previous["status"], "initial")

    def compare(self, capture):
        return replay(capture, "awjreynolds", self.previous)

    def test_unchanged_ignores_page_order_and_unrelated_metadata(self):
        modified = copy.deepcopy(self.capture)
        modified["issues"]["body"].reverse()
        modified["issues"]["body"][-1]["title"] = "Unrelated edit"
        report = self.compare(modified)
        self.assertEqual(report["status"], "unchanged")
        self.assertEqual(report["logical_requests"], 7)
        self.assertEqual(report["baseline_requests"], 27)
        self.assertEqual([i["number"] for i in report["snapshot"]["issues"]], [1, 2])
        self.assertEqual(report["snapshot"]["candidates"], {
            "compact": {"numbers": [], "count": 0},
            "fallback": {"numbers": [], "count": 0},
        })

    def test_ready_candidates_use_labels_owners_and_native_blockers(self):
        for number, labels in (
            (9, ("ready", "compact-parity")),
            (4, ("compact-parity", "ready")),
            (8, ("ready",)),
            (5, ("ready",)),
        ):
            self.capture["issues"]["body"].append(issue(number, labels=labels))
            self.capture[f"blockers/{number}"] = ok([])
        self.capture["issues"]["body"].append(
            issue(7, owners=("someone-else",), labels=("ready", "compact-parity"))
        )
        ordered = self.compare(self.capture)
        self.assertEqual(ordered["snapshot"]["candidates"], {
            "compact": {"numbers": [4, 9], "count": 2},
            "fallback": {"numbers": [5, 8], "count": 2},
        })
        self.assertEqual(ordered["logical_requests"], 11)
        shuffled = copy.deepcopy(self.capture)
        shuffled["issues"]["body"].reverse()
        report = self.compare(shuffled)
        self.assertEqual(report["snapshot"]["candidates"], ordered["snapshot"]["candidates"])
        self.assertEqual(report["logical_requests"], ordered["logical_requests"])

    def test_new_pull_reuses_the_exact_head_read(self):
        self.capture["pulls"]["body"].insert(0, pull(41))
        self.capture["reviews/41"] = ok([])
        report = self.compare(self.capture)
        self.assertEqual(report["status"], "changed")
        self.assertEqual(report["logical_requests"], 8)
        self.assertEqual([p["number"] for p in report["snapshot"]["pulls"]], [40, 41])

    def test_same_head_ci_and_review_are_compared_independently(self):
        changed_ci = copy.deepcopy(self.capture)
        changed_ci[f"checks/{HEAD}"] = checks(HEAD, "in_progress", None)
        self.assertEqual(self.compare(changed_ci)["status"], "changed")
        self.capture["reviews/40"] = ok([{
            "id": 7, "commit_id": HEAD, "state": "CHANGES_REQUESTED",
        }])
        self.assertEqual(self.compare(self.capture)["status"], "changed")

    def test_same_sha_draft_and_target_changes_wake_independently(self):
        for key in ("draft", "ref"):
            with self.subTest(key=key):
                changed = copy.deepcopy(self.capture)
                pull = changed["pulls"]["body"][0]
                if key == "draft":
                    pull["draft"] = True
                else:
                    pull["base"]["ref"] = "release"
                self.assertEqual(self.compare(changed)["status"], "changed")

    def test_incomplete_pull_state_is_unknown(self):
        for key in ("draft", "ref"):
            with self.subTest(key=key):
                changed = copy.deepcopy(self.capture)
                pull = changed["pulls"]["body"][0]
                (pull if key == "draft" else pull["base"]).pop(key)
                report = self.compare(changed)
                self.assertEqual(report["status"], "unknown")
                self.assertNotIn("snapshot", report)

    def test_moved_head_and_base_are_compared_independently(self):
        changed_head = copy.deepcopy(self.capture)
        changed_head["pulls"] = ok([pull(40, head=NEW_HEAD)])
        changed_head[f"checks/{NEW_HEAD}"] = checks(NEW_HEAD)
        del changed_head[f"checks/{HEAD}"]
        self.assertEqual(self.compare(changed_head)["status"], "changed")
        self.capture["pulls"] = ok([pull(40, base=NEW_HEAD)])
        self.assertEqual(self.compare(self.capture)["status"], "changed")

    def test_native_blocker_closes_without_a_dependent_issue_edit(self):
        self.capture["blockers/2"]["body"][0]["state"] = "closed"
        report = self.compare(self.capture)
        self.assertEqual(report["status"], "changed")
        self.assertEqual(report["snapshot"]["issues"][1]["blockers"], [[1, "closed"]])
        self.assertEqual(report["snapshot"]["candidates"]["fallback"], {
            "numbers": [2], "count": 1,
        })
        self.assertEqual(report["logical_requests"], 7)

    def test_claim_by_someone_else_removes_the_candidate(self):
        self.capture["issues"]["body"][1]["assignees"] = [{"login": "someone-else"}]
        report = self.compare(self.capture)
        self.assertEqual(report["status"], "changed")
        self.assertEqual([i["number"] for i in report["snapshot"]["issues"]], [1])

    def test_403_and_429_stop_without_retry_or_partial_snapshot(self):
        for status in (403, 429):
            with self.subTest(status=status):
                self.capture[f"checks/{HEAD}"] = {"status": status}
                report = self.compare(self.capture)
                self.assertEqual(report["status"], "unknown")
                self.assertEqual(report["request"], f"checks/{HEAD}")
                self.assertEqual(report["reason"], f"HTTP {status}")
                self.assertEqual(report["logical_requests"], 3)
                self.assertNotIn("snapshot", report)
                self.assertNotIn("candidates", report)

    def test_blocker_http_failure_never_reports_zero_candidates(self):
        for status in (403, 429):
            with self.subTest(status=status):
                capture = copy.deepcopy(self.capture)
                capture["blockers/2"] = {"status": status}
                report = self.compare(capture)
                self.assertEqual(report["status"], "unknown")
                self.assertEqual(report["request"], "blockers/2")
                self.assertEqual(report["logical_requests"], 7)
                self.assertNotIn("snapshot", report)

    def test_missing_page_and_wrong_head_report_unknown(self):
        self.capture["issues"]["complete"] = False
        incomplete = self.compare(self.capture)
        self.assertEqual(incomplete["status"], "unknown")
        self.assertNotIn("snapshot", incomplete)
        self.capture["issues"]["complete"] = True
        self.capture[f"checks/{HEAD}"] = checks(NEW_HEAD)
        self.assertEqual(self.compare(self.capture)["status"], "unknown")
        self.capture[f"checks/{HEAD}"] = checks(HEAD)
        self.capture[f"checks/{HEAD}"]["body"]["total_count"] = 2
        self.assertEqual(self.compare(self.capture)["status"], "unknown")
        del self.capture[f"checks/{HEAD}"]
        self.assertEqual(self.compare(self.capture)["status"], "unknown")

    def test_cli_compact_output_and_invalid_capture(self):
        with tempfile.TemporaryDirectory() as directory:
            capture_path = Path(directory) / "capture.json"
            previous_path = Path(directory) / "previous.json"
            capture_path.write_text(json.dumps(self.capture))
            first = subprocess.check_output([sys.executable, str(SCRIPT), str(capture_path)])
            previous_path.write_bytes(first)
            next_report = subprocess.check_output([
                sys.executable, str(SCRIPT), str(capture_path), "--previous", str(previous_path),
            ])
            report = json.loads(next_report)
            self.assertEqual(report["status"], "unchanged")
            self.assertEqual(len(next_report.splitlines()), 1)
            snapshot = json.dumps(report["snapshot"], separators=(",", ":"), sort_keys=True)
            self.assertEqual(report["snapshot_bytes"], len(snapshot.encode()))
            capture_path.write_text("{")
            invalid = subprocess.check_output([sys.executable, str(SCRIPT), str(capture_path)])
            self.assertEqual(json.loads(invalid)["status"], "unknown")


if __name__ == "__main__":
    unittest.main()
