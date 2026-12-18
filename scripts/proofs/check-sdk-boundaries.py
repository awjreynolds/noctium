"""Independent pins for the SDK approval, scalar ABI, statement, receipt and recovery theorems."""
from pathlib import Path
import runpy
import sys

REPORT = "14696003295b9b9a31e9235a46be8d207ccd401b5eed02bf316e9745471e291a"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "77762a5cc90cc329c263985928b9917c70be7c4eba4039baa801eac71813f1e9"
RETRY_REPORT = "26d040c2c0a573ae219012bed59dbdfbeeb3f8730e4c9b474ecbdc2687598f33"
RETRY_PROOFS = "bcd5d3607376832be634302295352c9331f35bb1c4f140ac805de42e2a2627ea"


def replay(directory, exporter):
    audit = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))["audit_report"]
    audit(directory, exporter, module="SDKBoundaryEvidence", stem="sdk-boundaries",
          report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    audit(directory / "retry", exporter, module="SDKRetryEvidence", stem="sdk-retry",
          report_pin=RETRY_REPORT, model_pin=MODEL, proofs_pin=RETRY_PROOFS)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), sys.argv[2])
