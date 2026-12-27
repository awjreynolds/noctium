"""Join one lowering check, one privacy check and one claim proof into the two claim records.

  record-private-claim-evidence.py --lowering DIR --privacy DIR --claim-proof FILE

DIR is the --output-dir of check-private-claim-lowering.py, and of check-private-claim-privacy.py
with --native-checker. FILE is the output of tests/private-claim-lowering-checker.mjs with a ZKIR
CLI. All three must come from this commit, its compiler and the current target.
"""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
CURRENT = runpy.run_path(str(ROOT / "scripts/midnight_targets.py"))["CURRENT"]
COMMITTED_COMPILER = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))[
    "committed_compiler"]
REPLAY = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))
ReplayError, WRITE = REPLAY["ReplayError"], REPLAY["write_json"]
SOURCE = ROOT / "examples/PrivateClaim.lean"
LOWERING_RECORD = "tests/private-claim-lowering-evidence.json"
PRIVACY_RECORD = "tests/private-claim-privacy-evidence.json"
LOWERING_FILES = {"artifactSha256": "emitted/claimRelation.zkir",
                  "proofExportSha256": "proof-closure.ndjson"}
PRIVACY_FILES = {"planSha256": "emitted/PrivateClaim.claim.impact.json",
                 "callSha256": "emitted/PrivateClaim.claim.zkir",
                 "proofExportSha256": "proof-closure.ndjson",
                 "trustedModelSha256": "trusted-model.ndjson",
                 "auditSha256": "audit.json",
                 "nativeCheckerSha256": "native-checker.json"}
CASES = {"valid-source-claim": True, "wrong-direction": False, "non-boolean-direction": False,
         "wrong-root": False, "wrong-nullifier": False, "wrong-final-impact-return": False,
         "missing-root-assert-admits-wrong-root": True,
         "swapped-path-rejects-original-witness": False,
         "swapped-path-admits-different-relation": True}


def contents(path):
    try:
        return path.read_bytes()
    except FileNotFoundError:
        raise ReplayError(f"{path} is missing") from None


def digest(path):
    return hashlib.sha256(contents(path)).hexdigest()


def read(path):
    try:
        return json.loads(contents(path))
    except ValueError as error:
        raise ReplayError(f"{path} is not one JSON value: {error}") from None


def require(part, report, name, expected):
    if report.get(name) != expected:
        raise ReplayError(f"{part}: {name} is {report.get(name)}, expected {expected}")


def check_run(part, report, identity):
    """Refuse a part of a changed checkout, another commit, another compiler or another target."""
    run = report.get("run")
    if run is None:
        raise ReplayError(f"{part}: the output does not name its run")
    require(part, run, "uncommittedChanges", [])
    for name in ("commit", "compilerDigest"):
        require(part, run, name, identity[name])
    require(part, run, "target", identity["target"]["profile"])


def check_files(part, directory, report, files):
    """Refuse a summary of another source or of files that changed after it."""
    require(part, report, "sourceSha256", digest(SOURCE))
    for name, file in files.items():
        require(part, report, name, digest(directory / file))


def check_proof(claim):
    accepted = {case["id"]: case["checkerAccepted"] for case in claim["cases"]}
    if accepted != CASES:
        changed = sorted(name for name in {*accepted, *CASES}
                         if accepted.get(name) != CASES.get(name))
        raise ReplayError(f"claim proof: other results or no result for {changed}")
    if "proof" not in claim:
        raise ReplayError("claim proof: the output has no proof, run it with a ZKIR CLI")
    require("claim proof", claim["proof"], "otherVerifierKeyRefused", True)


def body(report):
    return {name: value for name, value in report.items()
            if name not in ("run", "retainedArtifacts")}


def join(lowering_directory, privacy_directory, claim_file, identity):
    """Return both records, refusing incomplete parts and parts that do not belong together."""
    lowering = read(lowering_directory / "summary.json")
    privacy = read(privacy_directory / "summary.json")
    claim = read(claim_file)
    for part, report in (("lowering", lowering), ("privacy", privacy), ("claim proof", claim)):
        check_run(part, report, identity)
    require("lowering", lowering, "status", "passed")
    require("privacy", privacy, "status",
            "formal-privacy-package-passed-exact-byte-build-integration-pending")
    require("privacy", privacy, "nativeSamplesChecked", True)
    check_files("lowering", lowering_directory, lowering, LOWERING_FILES)
    check_files("privacy", privacy_directory, privacy, PRIVACY_FILES)
    checker = read(privacy_directory / "native-checker.json")
    require("claim proof", claim, "artifactSha256", lowering["artifactSha256"])
    for part, report in (("native checker", checker), ("claim proof", claim)):
        require(part, report, "nativeVersion", CURRENT.zkir)
    require("claim proof", claim, "checkerWasmSha256", checker["checkerWasmSha256"])
    check_proof(claim)
    head = {"schemaVersion": 2, **identity}
    return ({**head, **body(lowering), "nativeQualification": body(claim)},
            {**head, **body(privacy), "nativeQualification": checker,
             "typedAudit": read(privacy_directory / "audit.json")})


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--lowering", type=Path, required=True)
    parser.add_argument("--privacy", type=Path, required=True)
    parser.add_argument("--claim-proof", type=Path, required=True)
    arguments = parser.parse_args()
    identity = {"commit": REPLAY["committed_revision"]((LOWERING_RECORD, PRIVACY_RECORD)),
                "compilerDigest": COMMITTED_COMPILER(ROOT).digest,
                "target": {"profile": CURRENT.name, "sha256": digest(ROOT / CURRENT.profile_path)}}
    lowering, privacy = join(arguments.lowering, arguments.privacy, arguments.claim_proof, identity)
    WRITE(ROOT / LOWERING_RECORD, lowering)
    WRITE(ROOT / PRIVACY_RECORD, privacy)
    print(f"Wrote {LOWERING_RECORD} and {PRIVACY_RECORD}")


if __name__ == "__main__":
    try:
        main()
    except ReplayError as error:
        sys.exit(str(error))
