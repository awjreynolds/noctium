"""Replay the constructor decimal ABI evidence and check its exhaustive frame corpus."""
import argparse
from pathlib import Path
import runpy

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKInitializerABI.lean"
SOURCE_SHA256 = "92c52e2e42fcf101f942ddbbe091703b9729e75802036a2afb3d010c38341811"
FRAME = "tests/ConstructorPreflight.lean"
FRAME_SHA256 = "79982e251aa13c526f827a5a74a160e368745ef0f82ffa1bd76cb42ca3b9834c"
SUPPORT = {
    "Noctium/Verification/ImpactDecimal.lean":
        "ec28a7db165f042786a71b2188caa17ef82e53e49f4a1e699a08b02c7238237d",
    "scripts/proofs/SDKInitializerABI.lean":
        "f3dbd728f56f0947ff7833b726df62a050f96f515554c151641f0a210988980f",
}
PLAN = "ConstructorPreflight.inspect.impact.json"
PLAN_SHA256 = "2a3fffcb67e6bb6a2d256ec726bd92a4b61f1a40580e1cf40a723441ef869998"
RETAINED = "docs/development/sdk-initializer-abi.json"
REPORT = "214629283359f8b24d91929bbc4fb60e38154b7096ebf494c6c393909cc59461"
PROOFS = "a27cc0f584e76cf53e3865daa4f03716d066e3c2550c772d2429c680f17a2d2a"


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
