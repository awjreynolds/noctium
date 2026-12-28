import difflib
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
PINS = runpy.run_path(str(ROOT / "scripts/record_pins.py"))
MATRIX = "docs/compatibility/zkir-feature-matrix.json"
REPORT = "docs/development/private-claim-rust-offline.json"
HOLDER = "scripts/record-pins/claim-workload.json"
RECORD = "tests/private-claim-current.json"
HISTORY = "../development/private-claim-hosts-all-2026-12-26.json"
CURRENT = "../development/private-claim-rust-offline.json"
BASE = "65697b4e042524c6014d41f9f71a7a028cb5bfc74276e398fe75994d68a286a9"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def regular(path):
    if not path.is_file() or path.is_symlink():
        raise ValueError("expected regular claim workload file")
    return path.read_bytes()


def encoded(value):
    return (json.dumps(value, indent=2) + "\n").encode()


def parse(raw):
    return json.loads(raw, object_pairs_hook=PINS["unique"])


def pins(root=ROOT):
    return PINS["load"]("claim-workload", {"matrix", "report"}, root)


def event_heights(root):
    path = Path("tests/standard-helper-event-localnet-evidence.json")
    raw = regular(root / path)
    if digest(raw) != PINS["pins_of"]("live-receipts", root)[path.stem]:
        raise ValueError("wrong helper event receipt digest")
    receipts = parse(raw)["receipts"]
    heights = [receipts[name]["height"] for name in ("deployment", "active", "inactive")]
    if not all(type(value) is int for value in heights):
        raise ValueError("wrong helper event heights")
    return heights


def matrix_bytes(raw, heights, root=ROOT):
    matrix = parse(raw)
    claim = matrix["evidenceRegister"]["E-NATIVE4-CLAIM"]
    if encoded(matrix) != raw or claim["refs"][-1] not in (HISTORY, CURRENT):
        raise ValueError("unexpected claim workload citation")
    claim["refs"][-1] = HISTORY
    claim["ledgerHeights"] = [25, 28]
    helper = matrix["evidenceRegister"]["E-NATIVE321-HELPER-EVENTS"]
    helper["ledgerHeights"] = [30, 33, 36]
    if digest(encoded(matrix)) != BASE:
        raise ValueError("changed matrix outside the claim reference and claim and helper heights")
    claim["refs"][-1] = CURRENT
    claim["ledgerHeights"] = heights
    helper["ledgerHeights"] = event_heights(root)
    return encoded(matrix)


def validate(report, record, pin):
    material = record["material"]
    rust = report["hosts"]["rust"]
    state = report["stateReplay"]
    events = record["audit"]["observations"]
    if (set(report["hosts"]) != {"rust"} or report["reviewedRecordSha256"] != pin
            or report["deploymentSha256"] != record["deploymentSha256"]
            or report["auditedSourceCommit"] != record["audit"]["sourceAudit"]["sourceCommit"]
            or report["operation"] != record["operation"] or report["operation"] != "PrivateClaim.claim"
            or report["nativeManifestSha256"] != material["manifestSha256"]
            or report["circuitSha256"] != material["callCircuitSha256"]
            or any(report[key] != material[key] for key in ("planSha256", "proverKeySha256", "verifierKeySha256"))
            or rust["manifestSha256"] != material["manifestSha256"] or rust["operation"] != report["operation"]
            or rust["proofParametersSha256"] != material["srsSha256"] or rust["status"] != "proved"
            or not all(rust[key] is True for key in ("proofVerified", "wrongSecretRejected",
                                                     "alteredPlanRefused", "alteredVerifierRefused"))
            or any(rust[key] is not False for key in ("submitted", "transactionSubmitted", "funded"))
            or any(report[key] is not False for key in ("statementEquivalenceChecked", "independentProofRevalidation",
                                                       "newFinalityVerified", "releaseApproved"))):
        raise ValueError("wrong Rust claim evidence")
    if ([event["event"] for event in events] != ["Deploy", "Call"]
            or [event["contractStateSha256"] for event in events] != [
                state["initialStateSha256"], state["finalStateSha256"]]
            or not all(type(event["height"]) is int for event in events)
            or not all(state[key] is True for key in ("initialAccepted", "replayRejected", "exactStateTransition",
                                                      "trailingBytesRefused", "stateUnchangedOnRejection"))
            or state["negativeCases"] != ["secret", "path", "direction", "root", "nullifier"]
            or state["negativeControls"] != 5 or state["nodeInvoked"] is not False):
        raise ValueError("wrong Rust claim state replay")
    return [event["height"] for event in events]


def proposal(work, head):
    old = {p: subprocess.check_output(["git", "show", head + ":" + p], cwd=ROOT) for p in (REPORT, MATRIX, HOLDER)}
    if parse(old[HOLDER]) != {"matrix": digest(old[MATRIX]), "report": digest(old[REPORT])}:
        raise ValueError("wrong previous claim workload pins")
    raw = regular(ROOT / RECORD)
    if (raw != regular(work.parent / "R9d-deployment.current/run/records/private-claim-current.json")
            or digest(raw) != PINS["claim_pins"](ROOT)["private-claim-current"]):
        raise ValueError("wrong current claim deployment")
    report = regular(work / "offline")
    heights = validate(parse(report), parse(raw), digest(raw))
    matrix = matrix_bytes(old[MATRIX], heights)
    files = {REPORT: report, MATRIX: matrix, HOLDER: encoded({"matrix": digest(matrix), "report": digest(report)})}
    request = dict(step="R9d-Private-claim", revision=head, run=work.name, session=os.environ["NOCTIUM_REFRESH_SESSION"],
                   record=digest(raw), previous={p: digest(b) for p, b in old.items()},
                   proposed={p: digest(b) for p, b in files.items()})
    return old, files, request


def verify(work, request):
    approval = parse(regular(work / "approval.json"))
    reviewer = approval.get("reviewer")
    if not isinstance(reviewer, str) or not reviewer.strip() or approval != {
            **request, "reviewer": reviewer, "decision": "approved"}:
        raise ValueError("review must approve the exact Rust claim report and matrix")


def verify_result(work, head, allowed):
    try:
        _, files, request = proposal(work, head)
        verify(work, request)
    except (KeyError, TypeError, IndexError, AttributeError) as error:
        raise ValueError("claim review inputs changed before commit") from error
    if allowed != [REPORT, MATRIX, HOLDER] or any(regular(ROOT / p) != b for p, b in files.items()):
        raise ValueError("approved claim files changed before commit")


def main(work):
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    old, files, request = proposal(work, head)
    review = work / "review-pins"
    review.mkdir(exist_ok=True)
    (review / "request.json").write_text(json.dumps(request, indent=2) + "\n")
    for name, raw in files.items():
        (review / Path(name).name).write_bytes(raw)
    (review / "proposed.patch").write_text("".join(
        line for name, raw in files.items() for line in difflib.unified_diff(
            old[name].decode().splitlines(True), raw.decode().splitlines(True), "a/" + name, "b/" + name)))
    print("REVIEW Rust claim workload", work.name, flush=True)
    deadline = time.monotonic() + 3600
    while not (work / "approval.json").exists():
        if os.getenv("NOCTIUM_WAIT_FOR_CLAIM_REVIEW") != "1" or time.monotonic() >= deadline:
            return 78
        time.sleep(2)
    if time.monotonic() >= deadline:
        return 78
    verify(work, request)
    if proposal(work, head) != (old, files, request) or any(regular(ROOT / p) != b for p, b in old.items()):
        raise ValueError("claim inputs changed during review")
    for name, raw in files.items():
        if raw != old[name]:
            path = work / Path(name).name
            path.write_bytes(raw)
            path.replace(ROOT / name)
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
