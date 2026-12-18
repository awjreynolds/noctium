#!/usr/bin/env python3
"""Offline observer controls. Optional read-only inputs: [--current] REPORT MODEL PROOFS SCHEDULES."""

import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-observer-export.py"))
AUDIT = ROOT / "scripts/proofs/AuditObserverExport.lean"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
FIXTURE = """
namespace ObserverControls
def ordinary : Prop := True
theorem first : ordinary := True.intro
theorem second (p q : Prop) (same : p ↔ q) : p = q := propext same
axiom unchecked : True
theorem contaminated : True := unchecked
end ObserverControls
"""


def row(name, *axioms):
    return {"channel": "fixture", "declaration": "ObserverControls." + name, "axioms": axioms}


ROWS = [row("first"), row("second", "propext")]


def report(rows):
    return json.dumps({"schemaVersion": 1, "evidence": rows}).encode()


def export(exporter, path, names, module="ObserverEvidence"):
    with path.open("xb") as stream:
        subprocess.run([exporter, module, "--", *names, *AXIOMS], stdout=stream,
                       timeout=60, check=True)


def audit(work, model, proofs, rows, expected):
    trial = work / "trial.json"
    trial.write_bytes(report(rows))
    result = subprocess.run(["lean", "--run", AUDIT, trial, model, proofs], text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    if result.returncode == 0 or expected not in result.stdout:
        raise AssertionError(f"expected rejection {expected!r}, received {result.stdout}")


def controls(work, exporter):
    source = work / "ObserverEvidence.lean"
    source.write_text(FIXTURE)
    subprocess.run(["lean", "-o", "ObserverEvidence.olean", source.name],
                   cwd=work, check=True, timeout=60)
    model, proofs = work / "model.ndjson", work / "proofs.ndjson"
    export(exporter, model, [])
    export(exporter, proofs, [item["declaration"] for item in ROWS])
    current = work / "ObserverCurrentEvidence.lean"
    current.write_text("import ObserverEvidence\ntheorem ObserverControls.third : True := True.intro\n")
    subprocess.run(["lean", "-o", "ObserverCurrentEvidence.olean", current.name],
                   cwd=work, check=True, timeout=60)
    expanded = ROWS + [row("third")]
    current_proofs = work / "expanded.ndjson"
    export(exporter, current_proofs, [item["declaration"] for item in expanded], "ObserverCurrentEvidence")
    schedules = b"prepared\tretained\n"
    inputs = {"REPORT": report(ROWS), "SCHEDULES": schedules,
              "MODEL": model.read_bytes(), "PROOFS": proofs.read_bytes(),
              "CURRENT_REPORT": report(expanded), "CURRENT_PROOFS": current_proofs.read_bytes()}
    pins = {name: hashlib.sha256(data).hexdigest() for name, data in inputs.items()}
    if pins["MODEL"] != CHECKER["MODEL"]:
        raise AssertionError("fixture exported a different trusted axiom model")

    # Scope the synthetic pins to this process. Exercise the production replay,
    # including its exporter calls and the unmodified Lean verifier.
    def replay(label, rows=ROWS, traces=schedules, current=False, **changed):
        directory = work / label
        directory.mkdir()
        (directory / "report.json").write_bytes(report(rows))
        (directory / "driver.tsv").write_bytes(traces)
        with patch.dict(CHECKER["replay"].__globals__, pins | changed):
            CHECKER["replay"](directory, exporter, current=current)

    replay("valid")
    replay("expanded", rows=expanded, current=True)
    # A nonempty subset would still have well-typed roots. The outer report
    # pin supplies completeness and also authenticates channel assignments.
    for label, path, mutation in [
        ("historical-as-current", "report.json", {"current": True}),
        ("current-as-historical", "report.json", {"rows": expanded}),
        ("historical-proof-pin", "observer-current-proofs.ndjson",
         {"current": True, "rows": expanded, "CURRENT_PROOFS": pins["PROOFS"]}),
        ("current-proof-pin", "observer-proofs.ndjson", {"PROOFS": pins["CURRENT_PROOFS"]}),
        ("removed-row", "report.json", {"rows": ROWS[:-1]}),
        ("changed-channel", "report.json", {"rows": [ROWS[0] | {"channel": "other"}, ROWS[1]]}),
        ("removed-schedule", "driver.tsv", {"traces": b""}),
        ("wrong-model", "observer-model.ndjson", {"MODEL": pins["PROOFS"]}),
        ("wrong-closure", "observer-proofs.ndjson", {"PROOFS": pins["MODEL"]}),
    ]:
        try:
            replay(label, **mutation)
        except ValueError as error:
            if not str(error).startswith(f"Changed observer input {path} ("):
                raise
        else:
            raise AssertionError(f"accepted {label}")

    # Reach the inner checker directly, beyond the report and export pins.
    for rows, reason in [
        ([], "empty observer report"),
        ([ROWS[0], ROWS[0]], "invalid observer root ObserverControls.first"),
        ([row("ordinary")], "expected observer theorem ObserverControls.ordinary"),
        ([row("second")], "observer axiom mismatch ObserverControls.second"),
        ([row("first", "propext")], "observer axiom mismatch ObserverControls.first"),
    ]:
        audit(work, model, proofs, rows, reason)
    missing = work / "missing.ndjson"
    export(exporter, missing, [ROWS[0]["declaration"]])
    audit(work, model, missing, ROWS, "missing_proof: ObserverControls.second")
    contaminated = work / "contaminated.ndjson"
    export(exporter, contaminated, ["ObserverControls.contaminated"])
    audit(work, model, contaminated, [row("contaminated", "ObserverControls.unchecked")],
          "forbidden_axiom: ObserverControls.unchecked")
    print("Observer controls passed two replays, nine pin refusals and seven kernel checker refusals.")


def main(args):
    if args:
        current = args[0] == "--current"
        if current:
            args = args[1:]
        if len(args) != 4:
            raise SystemExit("usage: check-observer-export.py [--current] REPORT MODEL PROOFS SCHEDULES")
        prefix = "CURRENT_" if current else ""
        for path, key in zip(args, [prefix + "REPORT", "MODEL", prefix + "PROOFS", "SCHEDULES"], strict=True):
            CHECKER["check"](Path(path), CHECKER[key])
        print("All four supplied files match the selected observer profile.")
    os.chdir(ROOT)
    parent = ROOT / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    exporter = subprocess.check_output(["lake", "env", "which", "leanexport"], text=True).strip()
    imports = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    with TemporaryDirectory(prefix="observer-controls.", dir=parent) as scratch:
        with patch.dict(os.environ, {"LEAN_PATH": scratch + os.pathsep + imports}):
            controls(Path(scratch), exporter)


if __name__ == "__main__":
    main(sys.argv[1:])
