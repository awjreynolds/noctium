"""Replay the constructor decimal ABI evidence and check its exhaustive frame corpus."""
import argparse
from pathlib import Path
import runpy

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKInitializerABI.lean"
SOURCE_SHA256 = "92c52e2e42fcf101f942ddbbe091703b9729e75802036a2afb3d010c38341811"
FRAME = "contracts/ConstructorPreflight.lean"
FRAME_SHA256 = "423a633263754e2ce4c7a3455cb492c9dce44587e4e25f755e813e79137e6211"
SUPPORT = {
    "Noctium/Verification/ImpactDecimal.lean":
        "ec28a7db165f042786a71b2188caa17ef82e53e49f4a1e699a08b02c7238237d",
    "scripts/proofs/SDKInitializerABI.lean":
        "9bdc5164e06232594e72f41a2d0c6434c44303fc7ab75f3ceec6f5916cfe1b45",
}
PLAN = "ConstructorPreflight.inspect.impact.json"
PLAN_SHA256 = "25afc511782450e97bd0bae1c6f48a656cd4d537408cd210960326409c2f0466"
RETAINED = "docs/development/sdk-initializer-abi.json"
REPORT = "214629283359f8b24d91929bbc4fb60e38154b7096ebf494c6c393909cc59461"
PROOFS = "0f3903d598ff4191ccb3f5592742044560409e900a2571414bb55dc18758b85b"


def check_inputs(root):
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def check_frames(path):
    with path.open("rb") as stream:
        for seed in range(1 << 16):
            expected = b'{"seedValue":"%d"}\n' % seed
            if stream.readline() != expected:
                raise ValueError(f"Missing or noncanonical constructor ABI frame for seed {seed}.")
        if stream.read(1):
            raise ValueError("Unexpected data after the final constructor ABI frame.")


def replay(directory, exporter, artifact):
    root = Path(__file__).resolve().parents[2]
    check_inputs(root)
    VERIFIER["check"](artifact, PLAN_SHA256)
    check_frames(directory / "lean.jsonl")
    VERIFIER["audit_report"](directory, exporter, module="proofs.SDKInitializerABI",
                             stem="initializer-abi", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    VERIFIER["check"](artifact, PLAN_SHA256)
    check_frames(directory / "lean.jsonl")
    check_inputs(root)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    parser.add_argument("exporter")
    parser.add_argument("artifact", type=Path)
    args = parser.parse_args()
    replay(args.directory, args.exporter, args.artifact)
