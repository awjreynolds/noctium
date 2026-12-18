"""Replay the SDK elaboration, reconstruction and caller proofs independently of the boundary edition."""
from pathlib import Path
import runpy
import sys

SCHEDULES = "e4e9493388a5dc48ef8daa5759b61a1e249dd8aa0f47b6328c45d96136cf8b27"
CALLBACKS = "f22c5900b057b5dc6429b6065ecbeb10a55df389d9e997e6c8c2cfd978bfa751"
REPORT = "91ddd2aabeb05b1db9d1210aafad406e7c3d5e6b5ef262761957f8f09e4f0e03"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "d591f98b1617701628380ab646cb3c692fecf837914848d88fa16dd0dd32b959"


def replay(directory, exporter):
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    schedules = directory / "driver.tsv"
    callbacks = directory / "callbacks.tsv"
    verifier["check"](schedules, SCHEDULES)
    verifier["check"](callbacks, CALLBACKS)
    verifier["audit_report"](directory, exporter, module="SDKSupplementEvidence", stem="sdk-supplement",
                             report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    verifier["check"](schedules, SCHEDULES)
    verifier["check"](callbacks, CALLBACKS)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), sys.argv[2])
