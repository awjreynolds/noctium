"""Check the observer report and its complete theorem dependency closure."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

SCHEDULES = "266c95b034c3f09d25941fe45e30bc6e2cf2271c59f1da31ff694a4ca32626c9"
REPORT = "afd4f99785a6dc0cc3225becd4e8930ee41c7e1e25f4f0ad44722db8fdab499e"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "029056c6e589a4a74aae3b26126c62d56a71a2f83b0d2be91125f1fb57d345d6"


def check(path, expected):
    with path.open("rb") as stream:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
    if actual != expected:
        raise ValueError(f"Changed observer input {path.name} ({actual}). Review before updating the pin.")


def audit_report(directory, exporter, *, module, stem, report_pin, model_pin, proofs_pin):
    """Authenticate the entire root list before exporting and replaying its dependency closure."""
    report = directory / "report.json"
    check(report, report_pin)
    roots = [row["declaration"] for row in json.loads(report.read_bytes())["evidence"]]
    model, proofs = directory / f"{stem}-model.ndjson", directory / f"{stem}-proofs.ndjson"
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    for path, names, pin in [(model, axioms, model_pin), (proofs, roots + axioms, proofs_pin)]:
        with path.open("xb") as stream:
            subprocess.run([exporter, module, "--", *names], stdout=stream, check=True)
        check(path, pin)
    subprocess.run(["lean", "--run", "scripts/proofs/AuditObserverExport.lean", report, model, proofs],
                   check=True)
    for path, pin in [(model, model_pin), (proofs, proofs_pin), (report, report_pin)]:
        check(path, pin)


def replay(directory, exporter):
    schedules = directory / "driver.tsv"
    check(schedules, SCHEDULES)
    audit_report(directory, exporter, module="ObserverEvidence", stem="observer",
                 report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    check(schedules, SCHEDULES)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), sys.argv[2])
