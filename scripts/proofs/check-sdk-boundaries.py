"""Independent pins for the SDK approval, scalar ABI, statement, receipt and recovery theorems."""
from pathlib import Path
import runpy
import sys

REPORT = "14696003295b9b9a31e9235a46be8d207ccd401b5eed02bf316e9745471e291a"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "77762a5cc90cc329c263985928b9917c70be7c4eba4039baa801eac71813f1e9"
RETRY_REPORT = "26d040c2c0a573ae219012bed59dbdfbeeb3f8730e4c9b474ecbdc2687598f33"
RETRY_PROOFS = "bcd5d3607376832be634302295352c9331f35bb1c4f140ac805de42e2a2627ea"
SUBMISSION_REPORT = "8d66d19ea3deb10ed892ef046790248d9d3a48d7377c7e9483cf40a50930b51b"
SUBMISSION_PROOFS = "3fdb91eafe027cc0ab86b510f0b25b2382bf0bb706bd91dc2df1811cd7580cb1"


def submission(directory, exporter):
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    retained = Path(__file__).resolve().parents[2] / "docs/development/sdk-submission-race.json"
    verifier["check"](retained, SUBMISSION_REPORT)
    verifier["audit_report"](directory, exporter, module="SDKSubmissionEvidence", stem="sdk-submission",
                             report_pin=SUBMISSION_REPORT, model_pin=MODEL, proofs_pin=SUBMISSION_PROOFS)
    verifier["check"](retained, SUBMISSION_REPORT)


def replay(directory, exporter):
    audit = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))["audit_report"]
    audit(directory, exporter, module="SDKBoundaryEvidence", stem="sdk-boundaries",
          report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    audit(directory / "retry", exporter, module="SDKRetryEvidence", stem="sdk-retry",
          report_pin=RETRY_REPORT, model_pin=MODEL, proofs_pin=RETRY_PROOFS)
    submission(directory / "submission", exporter)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), sys.argv[2])
