"""Replay the SDK elaboration, reconstruction and caller proofs independently of the boundary edition."""
from pathlib import Path
import runpy
import sys

SCHEDULES = "e4e9493388a5dc48ef8daa5759b61a1e249dd8aa0f47b6328c45d96136cf8b27"
REPORT = "28f976a0306cbb53023099cd6e71bba28e2582cfbaa934489ce08abb788af348"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "f086df73182861d43ee9f57f0d05ede3da3b2ac66ab71f046cac6860d99b4d81"


def replay(directory, exporter):
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    schedules = directory / "driver.tsv"
    verifier["check"](schedules, SCHEDULES)
    verifier["audit_report"](directory, exporter, module="SDKSupplementEvidence", stem="sdk-supplement",
                             report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    verifier["check"](schedules, SCHEDULES)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), sys.argv[2])
