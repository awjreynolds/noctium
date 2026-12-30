import difflib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import time

import pending_evidence as evidence

ROOT = evidence.ROOT
SITE = runpy.run_path(str(ROOT / "scripts/build-site.py"))
COUNTS = "site/native-counts.json"
REVIEWED = "site/reviewed.json"
NATIVE = "docs/compatibility/native-220.json"
PAGES = {"index.html", "guarantees/index.html", "guarantees/index.md.txt"}


def regular(path):
    if not path.is_file() or path.is_symlink():
        raise ValueError(f"expected a regular site file: {path}")
    return path.read_bytes()


def proposal(work, head):
    evidence.check(ROOT)
    old = {p: subprocess.check_output(["git", "show", head + ":" + p], cwd=ROOT) for p in (COUNTS, REVIEWED)}
    reviewed = json.loads(old[REVIEWED], object_pairs_hook=evidence.unique)
    before = SITE["render"](json.loads(old[COUNTS], object_pairs_hook=evidence.unique))
    if SITE["digests"](before) != reviewed:
        raise ValueError("unreviewed site change before updating native figures")
    counts = SITE["native_counts"]()
    after = SITE["render"](counts)
    measured = SITE["digests"](after)
    if set(reviewed) != set(measured) or any(measured[p] != reviewed[p] for p in reviewed.keys() - PAGES):
        raise ValueError("unreviewed site change outside the native figures")
    data = old[REVIEWED]
    for page in sorted(PAGES & reviewed.keys()):
        pin = reviewed[page].encode()
        if data.count(pin) != 1:
            raise ValueError("ambiguous reviewed page digest")
        data = data.replace(pin, measured[page].encode())
    files = {COUNTS: (json.dumps(counts, indent=2, sort_keys=True) + "\n").encode(), REVIEWED: data}
    request = dict(step="R16-site", revision=head, run=work.name, session=os.environ["NOCTIUM_REFRESH_SESSION"],
                   register=evidence.digest(regular(ROOT / NATIVE)), pending=evidence.digest(regular(ROOT / evidence.LIST)),
                   previous={p: evidence.digest(b) for p, b in old.items()},
                   proposed={p: evidence.digest(b) for p, b in files.items()})
    changes = [(name, old[name].decode(), raw.decode()) for name, raw in files.items()]
    changes.extend((page, before[page], after[page]) for page in sorted(PAGES))
    patch = "".join(line for name, left, right in changes for line in difflib.unified_diff(
        left.splitlines(True), right.splitlines(True), "a/" + name, "b/" + name))
    return old, files, request, patch


def verify(work, request):
    approval = json.loads(regular(work / "approval.json"), object_pairs_hook=evidence.unique)
    reviewer = approval.get("reviewer")
    if not isinstance(reviewer, str) or not reviewer.strip() or approval != {
            **request, "reviewer": reviewer, "decision": "approved"}:
        raise ValueError("review must approve these native figures and pages")


def verify_result(work, head, allowed):
    _, files, request, _ = proposal(work, head)
    verify(work, request)
    if allowed != [COUNTS, REVIEWED] or any(regular(ROOT / p) != b for p, b in files.items()):
        raise ValueError("approved site files changed before commit")
    SITE["build"]()


def main(work):
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    old, files, request, patch = proposal(work, head)
    review = work / "review-pins"
    review.mkdir(exist_ok=True)
    (review / "request.json").write_text(json.dumps(request, indent=2) + "\n")
    for name, raw in files.items():
        (review / Path(name).name).write_bytes(raw)
    (review / "proposed.patch").write_text(patch)
    print("REVIEW native figures", work.name, flush=True)
    deadline = time.monotonic() + 3600
    while not (work / "approval.json").exists():
        if os.getenv("NOCTIUM_WAIT_FOR_SITE_REVIEW") != "1" or time.monotonic() >= deadline:
            return 78
        time.sleep(2)
    if time.monotonic() >= deadline:
        return 78
    verify(work, request)
    if proposal(work, head) != (old, files, request, patch) or any(regular(ROOT / p) != b for p, b in old.items()):
        raise ValueError("site inputs changed during review")
    for name, raw in files.items():
        if raw != old[name]:
            path = work / Path(name).name
            path.write_bytes(raw)
            path.replace(ROOT / name)
    SITE["build"]()
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
