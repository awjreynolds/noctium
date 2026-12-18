"""Check the retained 17-row escrow observer report before any export runs."""

import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import tempfile
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-observer-export.py"))
REPORT_PIN = "fe311b28176d35aaa0ba4e094529e9a2a05be89fbdf134fe6d66f1f31933633b"


def encoded(report):
    return (json.dumps(report, ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n").encode()


def mutations(report, source, committed):
    crossed = deepcopy(report)
    left, right = (crossed["evidence"][index] for index in (source, committed))
    left["channel"], right["channel"] = right["channel"], left["channel"]
    yield "crossed channels", crossed

    missing = deepcopy(report)
    del missing["evidence"][committed]
    yield "missing root", missing

    altered = deepcopy(report)
    altered["evidence"][source]["proposition"] = "True"
    yield "altered proposition", altered

    bad_axiom = deepcopy(report)
    bad_axiom["evidence"][committed]["axioms"].append("sorryAx")
    yield "bad claimed axiom", bad_axiom


def controls(path):
    experiments = ROOT / "build/experiments"
    experiments.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="escrow-linked-report-controls.", dir=experiments) as scratch:
        work = Path(scratch)
        trial = work / "report.json"
        retained = path.read_bytes()
        trial.write_bytes(retained)
        CHECKER["check"](trial, REPORT_PIN)
        report = json.loads(retained)
        rows = report["evidence"]
        assert report["schemaVersion"] == 1 and len({row["declaration"] for row in rows}) == len(rows) == 17
        assert encoded(report) == retained, "control encoding changed the authentic report bytes"
        counts = Counter(row["channel"] for row in rows)
        assert counts == {"vault.linked-transition": 8, "vault.successful-source-claim-and-ledgers": 4,
                          "vault.committed-pair": 5}
        roots = {row["declaration"]: index for index, row in enumerate(rows)}
        source = roots["Noctium.EligibilityEscrowLinkedPrivacy.successful_observation"]
        committed = roots["Noctium.EligibilityEscrowCommittedComparison.committed_observations_eq_iff"]
        for label, changed in mutations(report, source, committed):
            candidate = encoded(changed)
            assert candidate != retained, label
            trial.write_bytes(candidate)
            with patch("subprocess.run", side_effect=AssertionError(f"{label} reached the exporter")):
                try:
                    # These controls stop at the report pin, before either export pin is used.
                    CHECKER["audit_report"](work, "unused-exporter", module="EscrowLinkedEvidence",
                                            stem="escrow-linked", report_pin=REPORT_PIN,
                                            model_pin=None, proofs_pin=None)
                except ValueError as error:
                    expected = f"Changed observer input report.json ({sha256(candidate).hexdigest()})."
                    if not str(error).startswith(expected):
                        raise
                else:
                    raise AssertionError(f"accepted {label}")
            assert list(work.iterdir()) == [trial], f"{label} created an export"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    controls(parser.parse_args().report)
    print("Pinned escrow report accepted. Four changed reports rejected before export.")
