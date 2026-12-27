"""Check escrow report pins and route the two evidence modes before export."""

import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile
from unittest.mock import Mock, call, patch


ROOT = Path(__file__).resolve().parents[1]
WRAPPER = ROOT / "scripts/proofs/check-escrow-linked-evidence.py"
AUDITOR = ROOT / "scripts/proofs/check-observer-export.py"
RUN_PATH = runpy.run_path
CHECKER = RUN_PATH(str(AUDITOR))
REPORT_PIN = "fe311b28176d35aaa0ba4e094529e9a2a05be89fbdf134fe6d66f1f31933633b"
EXPORTER = "unused-exporter"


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


def refuse_before_export(work, candidate, invoke, label):
    trial = work / "report.json"
    trial.write_bytes(candidate)
    with patch.dict(os.environ, NOCTIUM_PIN_REVIEW=""), patch(
        "subprocess.run", side_effect=AssertionError(f"{label} reached the exporter")
    ):
        try:
            invoke()
        except ValueError as error:
            expected = f"Changed observer input report.json ({sha256(candidate).hexdigest()})."
            if not str(error).startswith(expected):
                raise
        else:
            raise AssertionError(f"accepted {label}")
    assert list(work.iterdir()) == [trial], f"{label} created an export"


def run_mode(work, flags):
    with patch.object(sys, "argv", [str(WRAPPER), str(work), EXPORTER, *flags]):
        RUN_PATH(str(WRAPPER), run_name="__main__")


def routing_controls(work):
    routes = (
        ((), "EscrowLinkedEvidence", "escrow-linked-evidence", REPORT_PIN,
         "e3fc8c3a0d24c103a60ef5bf7ad677e8792479b41f2f5f77452fdf590001421a"),
        (("--atomic-pair",), "EscrowAtomicPairEvidence", "escrow-atomic-pair-evidence-candidate",
         "342c7d3a6104e16a7e87064e82dc00eef551bce17f7137d908f6c2d5a7c590e6",
         "ca05308f49f15c8efff9ec42c274a082afc8201a7ae7f6b8ce61d3822047afdb"),
    )
    retained = [ROOT / "docs/development" / (route[2] + ".json") for route in routes]
    for index, (flags, module, stem, report_pin, proofs_pin) in enumerate(routes):
        (work / "report.json").write_bytes(retained[index].read_bytes())
        check = Mock(wraps=CHECKER["check"])

        def audit_input(directory, _exporter, *, report_pin, **_pins):
            CHECKER["check"](directory / "report.json", report_pin)

        audit = Mock(side_effect=audit_input)
        with (
            patch.object(runpy, "run_path", return_value={"check": check, "audit_report": audit}) as loader,
            patch("subprocess.run", side_effect=AssertionError(f"{stem} launched an external process")),
        ):
            run_mode(work, flags)
        loader.assert_called_once_with(str(AUDITOR))
        assert check.call_args_list == [call(retained[index], report_pin)] * 2
        audit.assert_called_once_with(work, EXPORTER, module=module, stem=stem, report_pin=report_pin,
                                      model_pin=CHECKER["MODEL"], proofs_pin=proofs_pin)

        refuse_before_export(work, retained[1 - index].read_bytes(), lambda: run_mode(work, flags),
                             f"crossed report for {stem}")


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
            # These controls stop at the report pin, before either export pin is used.
            refuse_before_export(work, candidate, lambda: CHECKER["audit_report"](
                work, EXPORTER, module="EscrowLinkedEvidence", stem="escrow-linked", report_pin=REPORT_PIN,
                model_pin=None, proofs_pin=None), label)
        routing_controls(work)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    controls(parser.parse_args().report)
    print("Checked both escrow pin routes. Four changed reports and both crossed reports rejected before export.")
