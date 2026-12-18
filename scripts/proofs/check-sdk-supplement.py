"""Replay the SDK elaboration, reconstruction and caller proofs independently of the boundary edition."""
from pathlib import Path
import runpy
import sys

SCHEDULES = "e4e9493388a5dc48ef8daa5759b61a1e249dd8aa0f47b6328c45d96136cf8b27"
REPORT = "e20a8120d0bd266535e29067d6e614401774d64a85e2df9dd807d28f4dfe2cf0"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "39378ebda07488056402ab1d11088a183e86162862836fe34879dd443c5b8d57"


def replay(directory, exporter):
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    schedules = directory / "driver.tsv"
    verifier["check"](schedules, SCHEDULES)
    verifier["audit_report"](directory, exporter, module="SDKSupplementEvidence", stem="sdk-supplement",
                             report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    verifier["check"](schedules, SCHEDULES)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), sys.argv[2])
