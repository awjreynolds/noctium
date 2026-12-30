"""Bind the independent deployment decision to one finished run and its source review."""
import os
from pathlib import Path
import runpy
import sys

from review_claim_workload import digest, encoded, parse, regular

ROOT = Path(__file__).resolve().parents[1]
LEDGER = "docs/development/private-claim-ledger-review-2026-12-18.json"
WRITER = runpy.run_path(str(ROOT / "scripts/proofs/record-claim-pins.py"))


def resume_work(marker):
    saved = parse(regular(marker))
    work = marker.parent / saved["work"]
    if (work.parent != marker.parent or not work.name.startswith("R9d-deployment.") or work.is_symlink()
            or digest(regular(work / "review-pins/request.json")) != saved["request"]):
        raise ValueError("source identity")
    return work


def request(work):
    run = work / "run"
    ledger = regular(work.parent / "R6-a5.current/review")
    source = parse(ledger)["artifactAudit"]
    spec = parse(regular(run / "public/specification.json"))
    if (source["externalAuthoritySha256"], source["sourceCommit"], source["sourceTree"]) != (
            spec["authoritySha256"], spec["sourceCommit"], spec["sourceTree"]):
        raise ValueError("source identity")
    return dict(step="R9d-deployment", session=os.environ["NOCTIUM_REFRESH_SESSION"], run=work.name,
                constructor=digest(regular(run / "public/constructor.json")),
                pins=WRITER["pins_of_run"](run, ledger))


def approved(work, expected):
    review = work / "review-pins"
    raw = regular(review / "request.json")
    if raw != encoded(expected):
        raise ValueError("source identity")
    if not (review / "approval.json").exists():
        return False
    decision = parse(regular(review / "approval.json"))
    reviewer = decision.get("reviewer") if isinstance(decision, dict) else None
    if (not isinstance(reviewer, str) or not reviewer.strip() or reviewer.strip() in (
            work.name, expected["step"], "run-private-claim.py", "review_claim_deployment.py")
            or decision != dict(decision="approved", reviewer=reviewer, requestSha256=digest(raw))
            or not (review / "ledger.json").is_file()
            or digest(regular(review / "ledger.json")) != expected["pins"]["ledgerReview"]):
        raise ValueError("source identity")
    return True


def verify_result(work):
    expected = request(work)
    if (not approved(work, expected) or WRITER["PINS"]["claim_pins"]() != expected["pins"]
            or digest(regular(ROOT / LEDGER)) != expected["pins"]["ledgerReview"]):
        raise ValueError("source identity")


def main(work):
    review = work / "review-pins"
    review.mkdir(exist_ok=True)
    path = review / "request.json"
    expected = request(work)
    if not path.exists():
        if (review / "approval.json").exists():
            raise ValueError("source identity")
        path.write_bytes(encoded(expected))
    elif approved(work, expected):
        return 0
    print("REVIEW PrivateClaim deployment", path)
    return 78


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
