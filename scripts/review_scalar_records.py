import difflib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import time

import pending_evidence as evidence
import record_pins as records
from reconcile_pending import REFRESH

ROOT = records.ROOT
COLD = runpy.run_path(str(ROOT / "scripts/proofs/rebuild-sdk-scalar.py"))
DEPLOYED = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-deployed-identity.py"))
WRITERS = {"R8-rebuild": "sdk-rebuild", "R8-write": "sdk-edition"}


def regular(path):
    if not path.is_file() or path.is_symlink():
        raise ValueError(f"missing regular file {path}")
    return path.read_bytes()


def parse(raw):
    return json.loads(raw, object_pairs_hook=records.unique)


def rebuild(work):
    raw = regular(work / "rebuild")
    first = parse(raw)
    quotation = regular(work / "quotation")
    COLD["check_pair"](first, parse(quotation), COLD["restart_identity"](os.environ["NOCTIUM_SDK_RESTART"]))
    bundle = regular(work.parent / "R5.current/prepared/fixture/bundle/manifest.json")
    op = DEPLOYED["OPERATION"]
    files = first["emissionSha256"]
    row = {"zkir": op + ".zkir", "plan": op + ".impact.json"}
    artifacts = {name: files["WitnessSource/" + name] for name in
                 (*row.values(), op + ".witness.json", op + ".witness.control.json")}
    key = DEPLOYED["bind_bundle"](row, artifacts, parse(bundle))
    if key != first["keyRegeneration"]["verifierKeySha256"]:
        raise ValueError("R5 verifier key differs from the restart")
    return (raw, bundle), evidence.digest(quotation)


def edition(work, revision):
    raw = regular(work / "edition")
    summary = parse(regular(work / "measurement").splitlines()[-1])
    record = parse(raw)
    if (summary.get("record") != str(work / "edition") or summary.get("sha256") != evidence.digest(raw)
            or type(summary.get("comparedWithEarlier")) is not bool or record["commit"] != revision
            or record["schema"] != "noctium-sdk-scalar-edition" or record["releaseApproved"] is not False
            or record["operation"] != DEPLOYED["OPERATION"]
            or record["registrySha256"] != COLD["SDK"]["registry_pin"]
            or record["bundle"]["manifestSha256"] != DEPLOYED["PINS"][DEPLOYED["BUNDLE"]]):
        raise ValueError("different scalar edition measurement")
    records.verify_products("R8-rebuild", ROOT)
    return (raw,), REFRESH["product_digest"](work, ["report", "measurement"])


def proposal(step, work, head=None):
    owner = WRITERS[step]
    revision = REFRESH["git"]("rev-parse", "HEAD")
    inputs, proof = rebuild(work) if step == "R8-rebuild" else edition(work, revision)
    files = dict(zip(records.OWNERS[owner], inputs, strict=True))
    pins = {path: evidence.digest(raw) for path, raw in files.items()}
    files[f"{records.PINS}/{owner}.json"] = (json.dumps(pins, indent=2, sort_keys=True) + "\n").encode()
    if head is not None and revision != head:
        raise ValueError("wrong scalar review revision")
    before = {path: regular(ROOT / path) if head is None else
              subprocess.check_output(["git", "show", head + ":" + path], cwd=ROOT) for path in files}
    request = dict(step=step, session=os.environ["NOCTIUM_REFRESH_SESSION"], run=work.name, revision=revision,
                   proof=proof, previous={p: evidence.digest(b) for p, b in before.items()},
                   proposed={p: evidence.digest(b) for p, b in files.items()})
    return request, before, files


def approved(request, decision):
    reader = decision.get("reviewer")
    if not isinstance(reader, str) or not reader.strip() or decision != {
            **request, "decision": "approved", "reviewer": reader}:
        raise ValueError("review must approve the exact current scalar records")


def verify_result(step, work, head, outputs):
    request, _, files = proposal(step, work, head)
    approved(request, parse(regular(work / "approval.json")))
    if set(files) != set(outputs) or any(regular(ROOT / path) != raw for path, raw in files.items()):
        raise ValueError("approved scalar records changed before commit")


def main(step, work):
    if os.environ["NOCTIUM_RECORD_STEP"] != step:
        raise ValueError("wrong scalar writer")
    request, before, files = proposal(step, work)
    review = work / "review-pins"
    review.mkdir(exist_ok=True)
    REFRESH["save"](review / "request.json", request)
    diff = []
    for path, raw in files.items():
        (review / Path(path).name).write_bytes(raw)
        diff.extend(difflib.unified_diff(before[path].decode().splitlines(True), raw.decode().splitlines(True),
                                         "a/" + path, "b/" + path))
    (review / "proposed.patch").write_text("".join(diff))
    print("REVIEW scalar records", step, work.name, flush=True)
    approval = work / "approval.json"
    deadline = time.monotonic() + 3600
    while not approval.exists():
        if os.getenv("NOCTIUM_WAIT_FOR_SCALAR_REVIEW") != "1" or time.monotonic() >= deadline:
            return 78
        time.sleep(2)
    if time.monotonic() >= deadline:
        return 78
    approved(request, parse(regular(approval)))
    if proposal(step, work) != (request, before, files):
        raise ValueError("scalar inputs changed during review")
    pins = files.pop(f"{records.PINS}/{WRITERS[step]}.json")
    (work / "approved-pins.json").write_bytes(pins)
    for path, raw in files.items():
        temporary = work / ("approved-" + Path(path).name)
        temporary.write_bytes(raw)
        temporary.replace(ROOT / path)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], Path(sys.argv[2])))
