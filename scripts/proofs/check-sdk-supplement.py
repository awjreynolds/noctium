"""Replay the SDK elaboration, reconstruction and caller proofs independently of the boundary edition."""
from pathlib import Path
import runpy
import sys

SCHEDULES = "e4e9493388a5dc48ef8daa5759b61a1e249dd8aa0f47b6328c45d96136cf8b27"
CALLBACKS = "f22c5900b057b5dc6429b6065ecbeb10a55df389d9e997e6c8c2cfd978bfa751"
PENDING = "62a4c86b3ce2c893d90e5c124226d9c35802768a11cb46093d350b4a0be0dbc2"
REPORT = "dab82e43bafc323be9a9390f340c4bcf502b7c482d4eee5a3f34b5cc81350f81"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "92aebf505be5c28dd7e18e619a364301e37e95138a5e89bb351c7868386dcfb1"


def replay(directory, exporter):
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    schedules = directory / "driver.tsv"
    callbacks = directory / "callbacks.tsv"
    pending = directory / "pending.tsv"
    verifier["check"](schedules, SCHEDULES)
    verifier["check"](callbacks, CALLBACKS)
    verifier["check"](pending, PENDING)
    verifier["audit_report"](directory, exporter, module="SDKSupplementEvidence", stem="sdk-supplement",
                             report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    verifier["check"](schedules, SCHEDULES)
    verifier["check"](callbacks, CALLBACKS)
    verifier["check"](pending, PENDING)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), sys.argv[2])
