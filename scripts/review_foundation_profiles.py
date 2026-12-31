import difflib
import json
import os
import runpy
from pathlib import Path
import subprocess
import sys
import time

import evidence_hosted
import pending_evidence as evidence
from reconcile_pending import REFRESH

ROOT = evidence.ROOT
HOLDER = "scripts/record-pins/foundation-profiles.json"
OPERATIONS = {"PrivateClaim.claim": "private", "BoundedScalars.apply": "bounded"}
FILES = {f"{name}.{ext}": f"{folder}/proof-profile.{ext}"
         for name, folder in OPERATIONS.items() for ext in ("json", "md")}
SUPPORT = ("source.json", "strict.json", "strict.stderr", "opcodes.json", "strict-completeness.json")
RECEIPT = "docs/development/bounded-scalars-funded-receipt.json"


def regular(path):
    if path.is_symlink() or not path.is_file() or path.stat().st_size > 2**20:
        raise ValueError(f"missing or invalid Foundation input {path}")
    return path.read_bytes()


def parse(raw):
    return json.loads(raw, object_pairs_hook=evidence.unique)


RENDER = runpy.run_path(str(ROOT / "scripts/proofs/proof-profile-v1.py"))
PRIVATE_BODY = "6f5682e27d17c0eb7e4e09f5c6fdfb37955a180cace1082f74e7811b5c2c4d54"
BOUNDED_BODY = "f97dfba5681370efed3ebb8417361a44532ffb6af11ed359aa7cf7100854ccea"


def bounded_pass(result):
    """Return the funded receipt and its digest, or refuse a run that does not stand for this round."""
    if result.keys() == {"hosted"}:
        row = result["hosted"]
        if row != evidence_hosted.row_of(ROOT, "R9d-Bounded"):
            raise ValueError("wrong current R9d-Bounded pass")
        if reason := evidence_hosted.problem(ROOT, "R9d-Bounded", row):
            raise ValueError(reason)
        return funded_receipt(row["commit"])
    state = REFRESH["STATE"]
    saved = evidence.read(state / "R9d-Bounded.json")
    work = state / result["work"]
    outputs = evidence.read(ROOT / evidence.GRAPH)["R9d-Bounded"]["outputs"]
    if (work.parent != state or not work.name.startswith("R9d-Bounded.") or work.is_symlink()
            or (state / "R9d-Bounded.current").resolve() != work.resolve()
            or (state / "R9d-Bounded.pending").exists() or result["open"] or saved["open"]
            or saved["session"] != REFRESH["digest"](os.environ["NOCTIUM_REFRESH_SESSION"])
            or saved["inputs"] != result["inputs"] or saved["proofHead"] != result["proofHead"]
            or saved["log"] != str((work / "step.log").relative_to(state))
            or saved["sha256"] != result["log"] or evidence.digest((work / "step.log").read_bytes()) != result["log"]
            or saved["outputs"] != result["outputs"] or REFRESH["paths_digest"](outputs) != result["outputs"]):
        raise ValueError("wrong current R9d-Bounded pass")
    return funded_receipt(result["proofHead"])


def funded_receipt(revision):
    raw = regular(ROOT / RECEIPT)
    receipt = parse(raw)
    if receipt["compilerRevision"] != revision:
        raise ValueError("wrong funded compiler revision")
    return receipt, evidence.digest(raw)


def bounded_body(report, receipt, pin):
    roles = [role["provenance"]["relatedEvidenceSha256"] for role in report["roles"]]
    if {row.get("fundedReceipt") for row in roles if row} != {pin}:
        raise ValueError("wrong BoundedScalars funded receipt")
    for row in roles:
        if row:
            row["fundedReceipt"] = "current"
    gate, = (gate for gate in report["gates"] if gate["name"] == "funded-receipt-reference")
    marker = f"at block {receipt['inclusionHeight']} from compiler revision {receipt['compilerRevision']}."
    if gate["evidence"].count(marker) != 1:
        raise ValueError("wrong funded block or compiler revision")
    gate["evidence"] = gate["evidence"].replace(marker, "at the reviewed block and compiler revision.")
    return evidence.digest(RENDER["render_json"](report).encode())


def proposal(work, head, result):
    previous = subprocess.check_output(["git", "show", head + ":" + HOLDER], cwd=ROOT)
    if set(parse(previous)) != set(FILES):
        raise ValueError("wrong previous Foundation inventory")
    files = {name: regular(work / "profiles" / name) for name in (*FILES, *SUPPORT)}
    pins = {name: evidence.digest(files[name]) for name in FILES}
    receipt, receipt_pin = bounded_pass(result)
    if files["source.json"] != files["strict.json"]:
        raise ValueError("crossed Foundation policies")
    for name in OPERATIONS:
        report = parse(files[name + ".json"])
        if (report["operation"] != name or RENDER["render_json"](report).encode() != files[name + ".json"]
                or RENDER["render_markdown"](report).encode() != files[name + ".md"]):
            raise ValueError("crossed Foundation operation or rendering")
        if name == "BoundedScalars.apply":
            if bounded_body(report, receipt, receipt_pin) != BOUNDED_BODY:
                raise ValueError("changed BoundedScalars profile outside the funded run")
        elif pins[name + ".json"] != PRIVATE_BODY:
            raise ValueError("changed PrivateClaim profile")
    raw = (json.dumps(pins, sort_keys=True, indent=2) + "\n").encode()
    request = dict(step="R6-a", run=work.name, session=os.environ["NOCTIUM_REFRESH_SESSION"],
                   revision=head, previous=evidence.digest(previous), proposed=evidence.digest(raw),
                   receipt=receipt_pin, bounded=result, support={name: evidence.digest(files[name]) for name in SUPPORT})
    return previous, raw, request


def verify(work, request):
    approval = parse(regular(work / "approval.json"))
    reader = approval.get("reviewer")
    if not isinstance(reader, str) or not reader.strip() or approval != {
            **request, "decision": "approved", "reviewer": reader}:
        raise ValueError("review must approve this Foundation profile pair")


def verify_result(work, head, allowed, result):
    previous, raw, request = proposal(work, head, result)
    verify(work, request)
    if (allowed != [HOLDER] or regular(ROOT / HOLDER) != raw
            or evidence.digest(regular(work / "completeness")) != request["support"]["strict-completeness.json"]):
        raise ValueError("approved Foundation inputs changed before commit")


def main(work, scratch):
    if os.environ["NOCTIUM_RECORD_STEP"] != "R6-a":
        raise ValueError("wrong Foundation writer")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    result = parse(os.environ["NOCTIUM_BOUNDED_PASS"])
    profiles = work / "profiles"
    profiles.mkdir()
    review = work / "review-pins"
    review.mkdir(exist_ok=True)
    for name in (*FILES, *SUPPORT):
        data = regular(scratch / FILES.get(name, name))
        (profiles / name).write_bytes(data)
        (review / name).write_bytes(data)
    previous, raw, request = proposal(work, head, result)
    (review / "request.json").write_text(json.dumps(request, indent=2) + "\n")
    (review / "proposed.patch").write_text("".join(difflib.unified_diff(
        previous.decode().splitlines(True), raw.decode().splitlines(True), "a/" + HOLDER, "b/" + HOLDER)))
    print("REVIEW Foundation profiles", work.name, flush=True)
    deadline = time.monotonic() + 3600
    while not (work / "approval.json").exists():
        if os.getenv("NOCTIUM_WAIT_FOR_FOUNDATION_REVIEW") != "1" or time.monotonic() >= deadline:
            return 78
        time.sleep(2)
    if time.monotonic() >= deadline:
        return 78
    verify(work, request)
    if (proposal(work, head, result) != (previous, raw, request) or regular(ROOT / HOLDER) != previous
            or any(regular(profiles / n) != regular(scratch / FILES.get(n, n)) for n in (*FILES, *SUPPORT))):
        raise ValueError("Foundation inputs changed during review")
    temporary = work / "approved-pins.json"
    temporary.write_bytes(raw)
    temporary.replace(ROOT / HOLDER)
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]), Path(sys.argv[2])))
