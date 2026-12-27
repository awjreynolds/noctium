#!/usr/bin/env python3
"""Compare fresh PrivateClaim source execution with the ZKIR 4 native state trace.

The checker and the ledger are the locked packages of scripts/zkir. Run `npm ci --ignore-scripts
--prefix scripts/zkir` first. The native tool is the one that scripts/zkir/published_tool.py gets.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import re
import runpy
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PACKAGES = ROOT / "scripts/zkir/node_modules/@midnightntwrk"
CHECKER, LEDGER = PACKAGES / "zkir-v4", PACKAGES / "ledger-v10"
CHECKER_VERSION, LEDGER_VERSION = "4.0.0-rc.2", "1.0.0-rc.2"
CHECKER_FILES = "de1fa59da94b7b095de7b2ed10d828f4efafbc55a8a84b67453ee93dd1c6a3bb"
LEDGER_FILES = "9660f7880b320b007c54d4c0aaab1b40aa5623b84c0d3bec2eb9ec15a619519b"
CHECKER_WASM = "cefd2c8505a15b39c4bc6247933c9729e81c8c4b290ea9558abac7e7c7379fb4"
published_program = runpy.run_path(str(ROOT / "scripts/zkir/published_tool.py"))["published_program"]
SOURCE_PATHS = ["examples/PrivateClaim.lean", "proofs/PrivateClaim.lean"]
APPROVED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class CheckFailure(Exception):
    def __init__(self, classification: str, boundary: str, step: int = 1, field: str = "check") -> None:
        super().__init__(f"{classification}: {boundary}: {field}")
        self.classification, self.boundary, self.step, self.field = classification, boundary, step, field


def digest(path: Path) -> str:
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def verify_native(binary: Path) -> str:
    """Return the digest of the program that Midnight published, and refuse any other file."""
    try:
        return published_program(binary)[1]["sha256"]
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        raise CheckFailure("infrastructure-failure", "native-zkir-pin") from error


def package_digest(package: Path) -> str:
    """Return one digest for the names and the contents of all files of a package."""
    files = {str(path.relative_to(package)): digest(path)
             for path in package.rglob("*") if path.is_file()}
    return hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()


def verify_package(package: Path, expected: str, boundary: str) -> None:
    """Accept only the files that the published package holds."""
    if package_digest(package) != expected:
        raise CheckFailure("infrastructure-failure", boundary)


def run(args: list[str], cwd: Path, *, timeout: int = 240, allow_failure: bool = False) -> subprocess.CompletedProcess[str]:
    try:
        result = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired, UnicodeError) as error:
        raise CheckFailure("infrastructure-failure", "command-start-or-timeout") from error
    if result.returncode < 0:
        raise CheckFailure("infrastructure-failure", "command-signal")
    if result.returncode and not allow_failure:
        raise CheckFailure("infrastructure-failure", "command-result")
    return result


def source_fixture(values: dict[str, object]) -> str:
    keys = ["secret", "campaign", "sibling0", "sibling1", "leaf", "node", "root", "nullifier", "unrelatedKey"]
    n = {key: int(values[key]) for key in keys}
    d0, d1 = int(values["direction0"]), int(values["direction1"])
    left0, right0 = ((n["sibling0"], n["leaf"]) if d0 else (n["leaf"], n["sibling0"]))
    left1, right1 = ((n["sibling1"], n["node"]) if d1 else (n["node"], n["sibling1"]))
    return f'''import proofs.PrivateClaim
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
open Noctium Noctium.PrivateClaimProofs
namespace PrivateClaimSequenceSourceCheck
def secret : Nat := {n["secret"]}
def campaign : Nat := {n["campaign"]}
def sibling0 : Nat := {n["sibling0"]}
def sibling1 : Nat := {n["sibling1"]}
def leaf : Nat := {n["leaf"]}
def node : Nat := {n["node"]}
def root : Nat := {n["root"]}
def nullifier : Nat := {n["nullifier"]}
def unrelatedKey : Nat := {n["unrelatedKey"]}
def fixtureContext : EvalContext := {{
  modulus := Field.modulus
  poseidon2 := fun domain left right =>
    if domain == 1 && left == secret && right == campaign then .ok leaf
    else if domain == 2 && left == {left0} && right == {right0} then .ok node
    else if domain == 2 && left == {left1} && right == {right1} then .ok root
    else if domain == 3 && left == secret && right == campaign then .ok nullifier
    else .error "unexpected synthetic fixture hash request"
}}
def fixtureInput : InputValues := {{
  root := root, campaign := campaign, nullifier := nullifier, secret := secret,
  sibling0 := sibling0, sibling1 := sibling1,
  direction0 := decide ({d0} = 1), direction1 := decide ({d1} = 1)
}}
def fixtureState : LedgerState := state root campaign [(unrelatedKey, Bool.true)]
def acceptedState : LedgerState := recorded root campaign nullifier [(unrelatedKey, Bool.true)]
theorem sourceEffectOrder : claimEntry.effects = [
    .readCell "acceptedRoot" "storedRoot" .native,
    .require (.eq (.ref "storedRoot" : Expr .native) (.ref "root")),
    .readCell "campaignId" "storedCampaign" .native,
    .require (.eq (.ref "storedCampaign" : Expr .native) (.ref "campaign")),
    .requireAbsent "spent" .native (.ref "nullifier"),
    .writeMap "spent" .native .bool (.ref "nullifier") (.bool Bool.true)] := by rfl
theorem sourceAccepted :
    claimEntry.run fixtureContext (inputEnvironment fixtureInput) fixtureState =
      .ok ([ ("nullifier", .native nullifier) ], acceptedState) := by with_unfolding_all rfl
theorem sourceReplayRejected :
    claimEntry.run fixtureContext (inputEnvironment fixtureInput) acceptedState =
      .error "state map key already present" := by with_unfolding_all rfl
#print axioms sourceEffectOrder
#print axioms sourceAccepted
#print axioms sourceReplayRejected
end PrivateClaimSequenceSourceCheck
'''


# Failure details are public only when the child reports a known boundary and field.
DIFFERENCES = {
    "artifact-decode": {"plan-or-call-json"},
    "impact-state-layout": {"state-length", "state-schema"},
    "native-call-decode": {"zkir-call"},
    "artifact-shape": {"operation-or-instruction-count"},
    "native-call": {"communications-commitment"},
    "impact-expression": {"unsupported-expression"},
    "impact-alignment": {"alignment"},
    "impact-plan": {"unsupported-operation", "operation-conversion"},
    "zkir-checker-control": {"wrong-expected-read"},
    "native-query": {"plan-execution", "read.length", *(f"read[{i}]" for i in range(6))},
    "native-acceptance": {"accepted-transcript"},
    "claim-result": {"outputs.nullifier", "outcome", "boundary", "field"},
    "claim-effect": {"acceptedRoot", "campaignId", "spent[nullifier]", "outcome", "boundary", "field"},
    "claim-trace": {"trace.length"},
    "replay": {"status", "ledger-rejection-reason"},
    "replay-control": {"expected-status-sensitivity"},
}
for state in ("accepted-state", "initial-state", "replay-state"):
    DIFFERENCES[state] = {"acceptedRoot", "campaignId", "consumedNullifier", "unrelatedEntry"}
FAILURES = {
    "candidate-difference": DIFFERENCES,
    "checker-rejection": {"zkir-assignment-check": {"accepted-fixture", "active-impact-groups"}},
    "infrastructure-failure": {"native-sample-input": {"artifact-or-fixture-read"},
                               "zkir-checker-load": {"official-module"}},
}


def expected_sample(plan: Path, call: Path) -> dict:
    return {
        "status": "passed", "classification": "candidate-match", "witnessValuesReported": False,
        "nativeChecker": {"packageVersion": CHECKER_VERSION, "wasmSha256": CHECKER_WASM,
                          "assignmentAccepted": True, "activeImpactGroups": 21, "wrongExpectedReadRejected": True},
        "ledger": {"packageVersion": LEDGER_VERSION, "stateQueryExecuted": True, "transcriptApplied": True},
        "artifact": {"planSha256": digest(plan), "callSha256": digest(call)},
        "sourceVsNative": {"traceSteps": 5, "tracesEqual": True, "publicOutputEqual": True,
                           "projectedStateEqual": True,
                           "nativeReturnBoundary": "supplied-nullifier echo; the native call Output vector is empty"},
        "acceptedState": {"configuredCellsPreserved": True, "nullifierInsertedTrue": True,
                          "unrelatedEntryPreserved": True, "initialStatePreserved": True},
        "replay": {"sourceExpectedRejected": True, "nativeRejected": True,
                   "acceptedStatePreservedAfterRejection": True, "changedExpectedResultDetected": True,
                   "controlDivergence": {"boundary": "replay", "step": 1, "field": "status"},
                   "rejectionKind": "expected-ledger-read-mismatch"},
    }


def check_sample(sample: subprocess.CompletedProcess[str], expected: dict) -> dict:
    def require(condition, reason):
        if not condition:
            raise CheckFailure("infrastructure-failure", "native-sample-report", field=reason)

    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), "duplicate-field")
        return obj

    try:
        report = json.loads(sample.stdout, object_pairs_hook=unique)
    except (ValueError, RecursionError):
        raise CheckFailure("infrastructure-failure", "native-sample-report", field="json") from None
    require(type(report) is dict, "report-object")
    if sample.returncode == 0:
        require(report.keys() == expected.keys(), "success-fields")
        for key, value in expected.items():
            require(json.dumps(report[key], sort_keys=True) == json.dumps(value, sort_keys=True), key)
        return expected
    require(sample.returncode == 2, "exit-code")
    require(report.get("status") == "failed", "failure-status")
    require(report.keys() == {"status", "classification", "firstDivergence"}, "failure-fields")
    kind, detail = report["classification"], report["firstDivergence"]
    require(type(kind) is str and kind in FAILURES, "classification")
    require(type(detail) is dict and detail.keys() == {"boundary", "step", "field"}, "divergence-fields")
    boundary, step, field = detail["boundary"], detail["step"], detail["field"]
    require(type(step) is int and 1 <= step <= 22, "step")
    require(type(boundary) is str and boundary in FAILURES[kind], "boundary")
    require(type(field) is str and field in FAILURES[kind][boundary], "field")
    raise CheckFailure(kind, boundary, step, field)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake-cache-root", type=Path, required=True)
    parser.add_argument("--noctium", type=Path, required=True)
    parser.add_argument("--native-zkir", type=Path, required=True)
    a = parser.parse_args()
    for name in ["lake_cache_root", "noctium", "native_zkir"]:
        setattr(a, name, getattr(a, name).resolve())
    try:
        paths = [str(path.relative_to(ROOT)) for path in (ROOT / "Noctium").rglob("*.lean")] + SOURCE_PATHS
        for source in paths:
            if (ROOT / source).read_bytes() != (a.lake_cache_root / source).read_bytes():
                raise CheckFailure("infrastructure-failure", "lean-cache-source-mismatch", field=source)

        verify_package(CHECKER, CHECKER_FILES, "official-checker-pin")
        verify_package(LEDGER, LEDGER_FILES, "ledger-package-pin")
        native_sha = verify_native(a.native_zkir)
        checker = CHECKER / "midnight_zkir_wasm_fs.js"
        ledger_module = LEDGER / "midnight_ledger_wasm_v10_fs.js"
        if not checker.is_file() or not ledger_module.is_file():
            raise CheckFailure("infrastructure-failure", "pinned-module-missing")

        experiments = ROOT / "build/experiments"
        experiments.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="private-claim-sequence-", dir=experiments) as temp:
            scratch = Path(temp)
            fixture = scratch / "fixture.json"
            prep = run(["node", str(ROOT / "tests/private-claim-sequence-checker.mjs"), "prepare",
                        str(ledger_module), str(fixture)], ROOT)
            if prep.stdout or not fixture.is_file():
                raise CheckFailure("infrastructure-failure", "fixture-preparation")
            values = json.loads(fixture.read_text())

            imports = scratch / "imports"
            (imports / "examples").mkdir(parents=True)
            (imports / "proofs").mkdir(parents=True)
            wrap = 'LEAN_PATH="$1:$LEAN_PATH"; export LEAN_PATH; shift; exec "$@"'
            for source, output in [("examples/PrivateClaim.lean", imports / "examples/PrivateClaim.olean"),
                                   ("proofs/PrivateClaim.lean", imports / "proofs/PrivateClaim.olean")]:
                run(["lake", "env", "sh", "-c", wrap, "sh", str(imports), "lean", "-D", "Elab.async=false",
                     "-o", str(output), source], a.lake_cache_root)
            source_path = scratch / "PrivateClaimSequenceSourceCheck.lean"
            source_path.write_text(source_fixture(values))
            proof = run(["lake", "env", "sh", "-c", wrap, "sh", str(imports), "lean", "-D", "Elab.async=false",
                         str(source_path)], a.lake_cache_root, allow_failure=True)
            if proof.returncode:
                combined = proof.stdout + proof.stderr
                if "unknown module" in combined or "unknown identifier" in combined:
                    raise CheckFailure("infrastructure-failure", "source-fixture-elaboration")
                raise CheckFailure("candidate-difference", "source-entrypoint", field="fixture-result")
            if "sorryAx" in proof.stdout or "sorryAx" in proof.stderr:
                raise CheckFailure("infrastructure-failure", "source-proof-axioms")
            for root in ["sourceEffectOrder", "sourceAccepted", "sourceReplayRejected"]:
                name = f"PrivateClaimSequenceSourceCheck.{root}"
                match = re.search(rf"'{re.escape(name)}' depends on axioms: \[(.*?)\]", proof.stdout, re.S)
                if not match:
                    raise CheckFailure("infrastructure-failure", "source-proof-audit", field=root)
                axioms = {item.strip() for item in match.group(1).split(",") if item.strip()}
                if not axioms.issubset(APPROVED_AXIOMS):
                    raise CheckFailure("infrastructure-failure", "source-proof-axioms", field=root)

            emitted = scratch / "emitted"
            compiled = run([str(a.noctium), "compile", "examples/PrivateClaim.lean", "--target",
                            "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json", "--output", str(emitted)],
                           a.lake_cache_root, allow_failure=True)
            if compiled.returncode:
                raise CheckFailure("candidate-difference", "noctium-emission")
            plan, call = emitted / "PrivateClaim.claim.impact.json", emitted / "PrivateClaim.claim.zkir"
            if not plan.is_file() or not call.is_file():
                raise CheckFailure("candidate-difference", "noctium-output-set")

            native = run([str(a.native_zkir), "mock-compile", str(call)], a.lake_cache_root, allow_failure=True)
            if native.returncode:
                raise CheckFailure("checker-rejection", "native-zkir-mock-compile")
            expected = expected_sample(plan, call)
            sample = run(["node", str(ROOT / "tests/private-claim-sequence-checker.mjs"), "compare",
                          str(ledger_module), str(checker), str(plan), str(call), str(fixture)],
                         ROOT, allow_failure=True)
            report = check_sample(sample, expected)

            summary = {
                "status": "passed",
                "scope": "fresh PrivateClaim source acceptance and replay vs official ZKIR 4 Impact/native state trace",
                "sourceTrace": {"effectOrderKernelChecked": True, "acceptedOutputAndSuccessorKernelChecked": True,
                                "sourceReplayRejectedKernelChecked": True},
                "comparison": report["sourceVsNative"],
                "acceptedState": report["acceptedState"],
                "replay": report["replay"],
                "nativeChecker": {**report["nativeChecker"], "nativeCliSha256": native_sha,
                                  "nativeCliMockCompileAccepted": True},
                "ledgerAdapter": {"packageVersion": LEDGER_VERSION},
                "artifacts": report["artifact"],
                "failureClassification": {"checkerRejectionControl": "wrong expected read",
                                          "candidateDifferenceControl": report["replay"]["controlDivergence"],
                                          "infrastructureFailures": "reported separately"},
                "witnessValuesReported": False,
            }
            print(json.dumps(summary, sort_keys=True))
        return 0
    except CheckFailure as error:
        print(json.dumps({"status": "failed", "classification": error.classification,
                          "firstDivergence": {"boundary": error.boundary, "step": error.step, "field": error.field},
                          "witnessValuesReported": False}, sort_keys=True))
        return 1
    except (OSError, json.JSONDecodeError):
        print(json.dumps({"status": "failed", "classification": "infrastructure-failure",
                          "firstDivergence": {"boundary": "local-inputs", "step": 1, "field": "tool-or-fixture"},
                          "witnessValuesReported": False}, sort_keys=True))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
