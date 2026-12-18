"""Reject changed mint certified pair reports before invoking Lean export."""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "scripts/proofs/check-mint-certified-evidence.py"
PAIR = "OpenZeppelinPort.ConfidentialTokenMintCertifiedPair"
REVIEWED = "OpenZeppelinPort.ConfidentialTokenMintDeploymentBoundary.reviewed_credit"
MODULUS_PREMISE = "Eq.{1} ctx.modulus Noctium.Field.modulus"


def encode(report):
    return (json.dumps(report, ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n").encode()


def mutations(report):
    roots = {row["declaration"]: index for index, row in enumerate(report["evidence"])}
    source = roots[f"{PAIR}.source_calls"]
    credit = roots[f"{PAIR}.committed_credit"]
    reviewed = roots[REVIEWED]

    missing = deepcopy(report)
    del missing["evidence"][reviewed]
    yield "missing reviewed credit role", missing

    swapped = deepcopy(report)
    first, second = swapped["evidence"][source], swapped["evidence"][credit]
    first["declaration"], second["declaration"] = second["declaration"], first["declaration"]
    yield "swapped certified pair declarations", swapped

    altered = deepcopy(report)
    row = altered["evidence"][reviewed]
    assert row["proposition"].count(MODULUS_PREMISE) == 1, "expected one field modulus premise"
    row["proposition"] = row["proposition"].replace(MODULUS_PREMISE, "True")
    yield "altered field modulus premise", altered

    bad_axiom = deepcopy(report)
    bad_axiom["evidence"][reviewed]["axioms"].append("sorryAx")
    yield "unapproved claimed axiom", bad_axiom


def invoke(work, report, exporter):
    work.mkdir()
    (work / "report.json").write_bytes(report)
    return subprocess.run(
        [sys.executable, "-B", CHECKER, work, exporter],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=30,
    )


def controls(path):
    retained = path.read_bytes()
    report = json.loads(retained)
    assert encode(report) == retained, "control encoding changed the retained report bytes"

    experiments = ROOT / "build/experiments"
    experiments.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="mint-certified-evidence-controls.", dir=experiments) as scratch:
        directory = Path(scratch)
        exporter = directory / "leanexport"
        exporter.write_text('#!/bin/sh\n: > "$0.called"\nexit 61\n')
        exporter.chmod(0o700)
        marker = exporter.with_suffix(".called")

        result = invoke(directory / "authentic", retained, exporter)
        assert marker.is_file(), f"authentic report did not reach exporter\n{result.stdout}{result.stderr}"
        assert result.returncode != 0, "checker accepted the failed exporter"
        marker.unlink()

        for index, (label, changed) in enumerate(mutations(report)):
            trial = directory / f"changed-{index}"
            candidate = encode(changed)
            assert candidate != retained, label
            result = invoke(trial, candidate, exporter)
            assert result.returncode != 0, f"checker accepted {label}"
            assert not marker.exists(), f"{label} reached the exporter"
            assert set(trial.iterdir()) == {trial / "report.json"}, f"{label} created an export"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    controls(parser.parse_args().report)
    print("Rejected four mint certified pair report mutations before export.")
