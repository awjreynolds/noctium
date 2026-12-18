"""Replay the SDK elaboration, reconstruction and caller proofs independently of the boundary edition."""
from pathlib import Path
import runpy
import sys

SCHEDULES = "e4e9493388a5dc48ef8daa5759b61a1e249dd8aa0f47b6328c45d96136cf8b27"
REPORT = "c98668df91f39a2cfe2ce40585ecb108f8851f14509b53fe0342354230a9cee2"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "868a24c4c607d9e263314d193ac2d0911deacd9ca5fc686164a625b300dcdc07"


def replay(directory, exporter):
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    schedules = directory / "driver.tsv"
    verifier["check"](schedules, SCHEDULES)
    verifier["audit_report"](directory, exporter, module="SDKSupplementEvidence", stem="sdk-supplement",
                             report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    verifier["check"](schedules, SCHEDULES)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), sys.argv[2])
