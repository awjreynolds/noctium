#!/usr/bin/env python3
"""Reconcile public Noctium GitHub responses without making network requests.

The capture maps logical requests to {"status": 200, "complete": true, "body": ...}.
Bodies have the GitHub REST shape. Concatenate all pages before marking a list
complete. Use these keys for the canonical repository:

  main           git/ref/heads/main
  pulls          pulls?state=open
  checks/<sha>   commits/<sha>/check-runs
  reviews/<pr>   pulls/<pr>/reviews
  issues         issues?state=open (pull request entries are ignored)
  blockers/<id>  issues/<id>/dependencies/blocked_by

Pull records require the draft flag and base branch ref as well as head and base SHAs.
Run with --previous to compare against a complete report from the last tick.
Request counts are logical reads of this complete capture, not HTTP traffic.
Candidates use captured labels, assignees, and native blockers only. Claims
still need live assignment-request and implementation PR checks.
"""

import argparse
import json
import sys
from pathlib import Path


BASELINE_REQUESTS = 27


def encode(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True, ensure_ascii=False).encode()


def field(body, name, expected_type):
    value = body[name]
    if type(value) is not expected_type:
        raise ValueError(f"invalid {name}")
    return value


class Capture:
    def __init__(self, responses):
        self.responses = responses
        self.request = ""
        self.count = 0
        self.body_bytes = 0

    def read(self, name, body_type):
        self.request = name
        self.count += 1
        response = self.responses[name]
        status = field(response, "status", int)
        if status != 200:
            raise ValueError(f"HTTP {status}")
        if response["complete"] is not True:
            raise ValueError("incomplete response")
        body = field(response, "body", body_type)
        self.body_bytes += len(encode(body))
        return body


def exact_head_checks(capture, head):
    body = capture.read(f"checks/{head}", dict)
    runs = field(body, "check_runs", list)
    if field(body, "total_count", int) != len(runs):
        raise ValueError("incomplete check runs")
    checks = []
    for run in runs:
        if field(run, "head_sha", str) != head:
            raise ValueError("check head does not match requested head")
        conclusion = run["conclusion"]
        if conclusion is not None and not isinstance(conclusion, str):
            raise ValueError("invalid check conclusion")
        checks.append([
            field(run, "id", int),
            field(run, "name", str),
            field(run, "status", str),
            conclusion,
        ])
    return sorted(checks, key=lambda check: check[0])


def pull_requests(capture):
    pulls = []
    checks_by_head = {}
    for pull in capture.read("pulls", list):
        number = field(pull, "number", int)
        head = field(pull["head"], "sha", str)
        base = field(pull["base"], "sha", str)
        base_ref = field(pull["base"], "ref", str)
        if not base_ref:
            raise ValueError("empty base ref")
        draft = field(pull, "draft", bool)
        if head not in checks_by_head:
            checks_by_head[head] = exact_head_checks(capture, head)
        reviews = [
            [field(review, "id", int), field(review, "commit_id", str), field(review, "state", str)]
            for review in capture.read(f"reviews/{number}", list)
        ]
        pulls.append({
            "number": number,
            "head": head,
            "base": base,
            "base_ref": base_ref,
            "draft": draft,
            "checks": checks_by_head[head],
            "reviews": sorted(reviews, key=lambda review: review[0]),
        })
    return sorted(pulls, key=lambda pull: pull["number"])


def queue_issues(capture, assignee):
    issues = []
    for issue in capture.read("issues", list):
        if "pull_request" in issue:
            continue
        owners = sorted(field(owner, "login", str) for owner in field(issue, "assignees", list))
        labels = sorted(field(label, "name", str) for label in field(issue, "labels", list))
        if assignee not in owners and (owners or "ready" not in labels):
            continue
        number = field(issue, "number", int)
        blockers = []
        for blocker in capture.read(f"blockers/{number}", list):
            state = field(blocker, "state", str)
            if state not in ("open", "closed"):
                raise ValueError("invalid dependency state")
            blockers.append([field(blocker, "number", int), state])
        issues.append({
            "number": number,
            "owners": owners,
            "labels": labels,
            "blockers": sorted(blockers, key=lambda blocker: blocker[0]),
        })
    return sorted(issues, key=lambda issue: issue["number"])


def ready_candidates(issues):
    lanes = {"compact": [], "fallback": []}
    for issue in issues:
        if issue["owners"] or "ready" not in issue["labels"]:
            continue
        if any(state == "open" for _, state in issue["blockers"]):
            continue
        lane = "compact" if "compact-parity" in issue["labels"] else "fallback"
        lanes[lane].append(issue["number"])
    return {
        lane: {"numbers": sorted(numbers), "count": len(numbers)}
        for lane, numbers in lanes.items()
    }


def replay(responses, assignee, previous=None):
    capture = Capture(responses)
    try:
        main = field(capture.read("main", dict)["object"], "sha", str)
        snapshot = {
            "main": main,
            "pulls": pull_requests(capture),
            "issues": queue_issues(capture, assignee),
        }
        snapshot["candidates"] = ready_candidates(snapshot["issues"])
        if previous is None:
            status = "initial"
        else:
            status = "unchanged" if snapshot == field(previous, "snapshot", dict) else "changed"
        result = {"status": status, "snapshot": snapshot, "snapshot_bytes": len(encode(snapshot))}
    except (KeyError, TypeError, ValueError) as error:
        result = {"status": "unknown", "request": capture.request, "reason": str(error)}
    return {
        **result,
        "logical_requests": capture.count,
        "baseline_requests": BASELINE_REQUESTS,
        "projected_body_bytes": capture.body_bytes,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    parser.add_argument("--assignee", default="awjreynolds")
    parser.add_argument("--previous", type=Path)
    args = parser.parse_args()
    try:
        responses = json.loads(args.capture.read_text())
        previous = json.loads(args.previous.read_text()) if args.previous else None
        if args.previous and not isinstance(previous, dict):
            raise ValueError("invalid previous report")
        result = replay(responses, args.assignee, previous)
    except (OSError, ValueError) as error:
        result = {"status": "unknown", "logical_requests": 0, "reason": str(error)}
    sys.stdout.buffer.write(encode(result) + b"\n")


if __name__ == "__main__":
    main()
