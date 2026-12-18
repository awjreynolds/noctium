"""Check the observer report and its complete theorem dependency closure."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

SCHEDULES = "266c95b034c3f09d25941fe45e30bc6e2cf2271c59f1da31ff694a4ca32626c9"
REPORT = "bdf9fc4090cdad2a8fbf6b929d07c40016c13e42204b50315d478b3e6cb6e81b"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "e6767c0152627e86638dde81e5f221da153885c728cac334f80a3b1e80638e08"


def check(path, expected):
    with path.open("rb") as stream:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
    if actual != expected:
        raise ValueError(f"Changed observer input {path.name} ({actual}). Review before updating the pin.")


def replay(directory, exporter):
    report, schedules = directory / "report.json", directory / "driver.tsv"
    check(schedules, SCHEDULES)
    check(report, REPORT)
    roots = [row["declaration"] for row in json.loads(report.read_bytes())["evidence"]]
    model, proofs = directory / "observer-model.ndjson", directory / "observer-proofs.ndjson"
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    for path, names, pin in [(model, axioms, MODEL), (proofs, roots + axioms, PROOFS)]:
        with path.open("xb") as stream:
            subprocess.run([exporter, "ObserverEvidence", "--", *names], stdout=stream, check=True)
        check(path, pin)
    subprocess.run(["lean", "--run", "scripts/proofs/AuditObserverExport.lean", report, model, proofs],
                   check=True)
    for path, pin in [(model, MODEL), (proofs, PROOFS), (schedules, SCHEDULES), (report, REPORT)]:
        check(path, pin)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), sys.argv[2])
