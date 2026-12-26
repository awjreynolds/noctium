#!/usr/bin/env python3
"""Replay the nonfunded boundaries for one clean ConfidentialToken.mint HEAD.

The command captures only checked exit codes, bounded success markers and
artifact digests. Replay stdout and temporary proof/history data stay in memory
or in an owned build/experiments directory that is removed on every exit.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from typing import Any, Callable


ROOT = Path(__file__).resolve().parents[2]
REVISION = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
OFFICIAL_K15_SRS_SHA256 = "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de"
PROOF_SRS_ENV = "NOCTIUM_MINT_PROOF_SRS"
PROOF_SRS_RELATIVE = Path(
    "build/verified-params/bls_midnight_2p15")
FUNDED_ADAPTER = "scripts/proofs/replay-confidential-token-funded-public.py"
FUNDED_MARKER = "NOCTIUM_MINT_FUNDED_PUBLIC="
compiler_digest = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["compiler_digest"]
CHAIN = runpy.run_path(str(ROOT / "scripts/development_chain.py"))
FUNDED_GENESIS = CHAIN["GENESIS"]
FUNDED_PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"
FUNDED_OPERATION_ENTRYPOINTS = ("claimMint", "registerWithKey", "mint")
FUNDED_OPERATION_K = (9, 13, 15)
# Call slot order differs from deployment order. Pin the verifier independently
# of both the fresh operation record and the installed key observation.
FUNDED_DEPLOYMENTS = (
    ("deployCaller", 0, "0d3f540f456585849c9f5869c78d9821a96444906c0b5269a05cfdc726f855cc"),
    ("deployToken", 2, "1554ffa150762a2cb616184a5f014af4cba965457776a7a1d0dc2ea834dee1a6"),
)
FUNDED_RECEIPTS = ("deployToken", "deployCaller", "registerWithKey", "claimMintAndMint")
FUNDED_EVENTS = ("Deploy", "Deploy", "Call", "Call")
FUNDED_OPERATION_FIELDS = {
    "entrypoint", "compilerDigest", "manifestSha256", "circuitSha256",
    "impactSha256", "profileSha256", "verifierSha256", "k", "srsSha256",
}
FUNDED_RECEIPT_FIELDS = {
    "event", "chain", "inclusionHash", "inclusionHeight", "finalizedHash",
    "finalizedHeight", "extrinsicBlake2b256", "extrinsicIndex", "transactionId",
    "intentId", "contractAddress", "stateSha256", "secondaryStateSha256",
    "ledgerParametersSha256",
}
FUNDED_CHAIN_FIELDS = {
    "networkId": "undeployed", "genesis": FUNDED_GENESIS,
    "profile": FUNDED_PROFILE, "specVersion": CHAIN["SPEC_VERSION"],
    "transactionVersion": 4,
}
HISTORY_ARTIFACTS = {
    "noctium.json": "noctium.json",
    "OpenZeppelinPort.ConfidentialToken.mint.impact.json":
        "OpenZeppelinPort.ConfidentialToken.mint.impact.json",
    "OpenZeppelinPort.ConfidentialToken.mint.zkir":
        "OpenZeppelinPort.ConfidentialToken.mint.zkir",
    "OpenZeppelinPort.ConfidentialToken.mint.witness.json":
        "OpenZeppelinPort.ConfidentialToken.mint.witness.json",
    "OpenZeppelinPort.ConfidentialToken.mint.witness.control.json":
        "OpenZeppelinPort.ConfidentialToken.mint.witness.control.json",
}
PROOF_MARKER = "Mint artifact checks and rejection controls passed"
HISTORY_CASE_MARKER = "Lean/Rust mint case: 317 rows, 300 fields, 75 skips"
HISTORY_ROWS = [
    {"memoPresent": False, "epochPresent": False, "activeOperations": 75,
     "publicFields": 300, "supply": "17", "verified": True},
    {"memoPresent": False, "epochPresent": True, "activeOperations": 71,
     "publicFields": 300, "supply": "17", "verified": True},
    {"memoPresent": True, "epochPresent": False, "activeOperations": 71,
     "publicFields": 300, "supply": "17", "verified": True},
    {"memoPresent": True, "epochPresent": True, "activeOperations": 67,
     "publicFields": 300, "supply": "17", "verified": True},
]
HISTORY_CASE_SUMMARY = re.compile(
    r"mint processor cases: four verified; source=([0-9a-f]{64}); "
    r"artifact=([0-9a-f]{64}); caseDigest=([0-9a-f]{64}); "
    r"public/private/active lengths=([^\r\n]+)"
)


class ReplayError(ValueError):
    """A replay failed a command, cleanliness, or output-integrity check."""

    def __init__(self, step: str, reason: str | None = None,
                 exit_code: int | None = None):
        if reason is None:
            reason = step
            step = "fundedObserver"
        super().__init__(reason)
        self.step = step
        self.reason = reason
        self.exit_code = exit_code


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_sha256(path: Path) -> str:
    hasher = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            hasher.update(chunk)
    return hasher.hexdigest()


def canonical_json(value: object) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False)


def _unique_json_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ReplayError("funded_public_duplicate_json_key")
        result[key] = value
    return result


def _public_hex(value: Any, field: str) -> str:
    if not isinstance(value, str) or SHA256.fullmatch(value) is None:
        raise ReplayError(f"funded_public_digest_malformed:{field}")
    return value


def _public_integer(value: Any, field: str) -> int:
    if not isinstance(value, int) or isinstance(value, bool) or value < 0:
        raise ReplayError(f"funded_public_integer_malformed:{field}")
    return value


def _fresh_artifact_hashes(artifacts: Path,
                           expected: dict[str, str]) -> dict[str, str]:
    if artifacts.is_symlink() or not artifacts.is_dir():
        raise ReplayError("fresh_artifact_directory_missing_or_symlinked")
    actual: dict[str, str] = {}
    for filename in HISTORY_ARTIFACTS:
        path = artifacts / filename
        if path.is_symlink() or not path.is_file():
            raise ReplayError(f"fresh_artifact_missing_or_symlinked:{filename}")
        actual[filename] = sha256(path.read_bytes())
    if actual != expected:
        raise ReplayError("fresh_artifact_bytes_changed_before_funded_check")
    return actual


def validate_funded_public(stdout: str, revision: str, compiler: str, artifacts: Path,
                           checker_pins: dict[str, str],
                           artifact_pins: dict[str, str],
                           root: Path = ROOT) -> dict[str, Any]:
    """Check the adapter's sanitized live report against fresh mint artifacts."""
    markers = [line[len(FUNDED_MARKER):] for line in stdout.splitlines()
               if line.startswith(FUNDED_MARKER)]
    if len(markers) != 1:
        raise ReplayError("funded_public_marker_missing_or_ambiguous")
    try:
        report = json.loads(markers[0], object_pairs_hook=_unique_json_object)
    except (json.JSONDecodeError, UnicodeDecodeError) as error:
        raise ReplayError("funded_public_json_invalid") from error
    if not isinstance(report, dict):
        raise ReplayError("funded_public_report_not_object")
    if markers[0] != canonical_json(report):
        raise ReplayError("funded_public_json_not_canonical")

    expected_top = {
        "schemaVersion", "compilerRevision", "genesis", "profile",
        "runtimeCodeHash", "metadataFingerprintSha256", "operations", "receipts",
        "deployments", "canonicalReportSha256",
    }
    if (set(report) != expected_top
            or not isinstance(report["schemaVersion"], int)
            or isinstance(report["schemaVersion"], bool)
            or report["schemaVersion"] != 1):
        raise ReplayError("funded_public_schema_mismatch")
    if report["compilerRevision"] != revision:
        raise ReplayError("funded_public_revision_mismatch")
    if report["genesis"] != FUNDED_GENESIS or report["profile"] != FUNDED_PROFILE:
        raise ReplayError("funded_public_chain_profile_mismatch")
    _public_hex(report["runtimeCodeHash"], "runtimeCodeHash")
    _public_hex(report["metadataFingerprintSha256"], "metadataFingerprintSha256")
    report_digest = _public_hex(report["canonicalReportSha256"],
                                "canonicalReportSha256")
    unsigned_report = {key: value for key, value in report.items()
                       if key != "canonicalReportSha256"}
    if report_digest != sha256(canonical_json(unsigned_report).encode("utf-8")):
        raise ReplayError("funded_public_canonical_digest_mismatch")

    fresh_hashes = _fresh_artifact_hashes(artifacts, artifact_pins)
    profile_sha = checker_pins["profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"]
    if not isinstance(profile_sha, str) or SHA256.fullmatch(profile_sha) is None:
        raise ReplayError("mint_profile_pin_malformed")
    profile_file = root / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
    if (profile_file.is_symlink() or not profile_file.is_file()
            or file_sha256(profile_file) != profile_sha):
        raise ReplayError("mint_profile_bytes_do_not_match_current_pin")
    operations = report["operations"]
    if not isinstance(operations, list) or len(operations) != len(FUNDED_OPERATION_ENTRYPOINTS):
        raise ReplayError("funded_public_operation_count_mismatch")
    checked_operations: list[dict[str, Any]] = []
    for index, (entrypoint, degree, operation) in enumerate(zip(
            FUNDED_OPERATION_ENTRYPOINTS, FUNDED_OPERATION_K, operations, strict=True)):
        if not isinstance(operation, dict) or set(operation) != FUNDED_OPERATION_FIELDS:
            raise ReplayError(f"funded_public_operation_schema_mismatch:{index}")
        actual_degree = _public_integer(operation["k"], f"operation[{index}].k")
        if (operation["entrypoint"] != entrypoint
                or operation["compilerDigest"] != compiler
                or actual_degree != degree
                or operation["profileSha256"] != profile_sha):
            raise ReplayError(f"funded_public_operation_identity_mismatch:{index}")
        for field in ("manifestSha256", "circuitSha256", "impactSha256",
                      "profileSha256", "verifierSha256", "srsSha256"):
            _public_hex(operation[field], f"operation[{index}].{field}")
        checked_operations.append(operation)

    mint = checked_operations[-1]
    if (mint["circuitSha256"] != fresh_hashes[
            "OpenZeppelinPort.ConfidentialToken.mint.zkir"]
            or mint["impactSha256"] != fresh_hashes[
                "OpenZeppelinPort.ConfidentialToken.mint.impact.json"]
            or mint["profileSha256"] != profile_sha
            or mint["srsSha256"] != OFFICIAL_K15_SRS_SHA256):
        raise ReplayError("funded_public_mint_does_not_match_fresh_artifacts")

    receipts = report["receipts"]
    if not isinstance(receipts, dict) or set(receipts) != set(FUNDED_RECEIPTS):
        raise ReplayError("funded_public_receipt_set_mismatch")
    checked_receipts: dict[str, dict[str, Any]] = {}
    for name, event in zip(FUNDED_RECEIPTS, FUNDED_EVENTS, strict=True):
        receipt = receipts[name]
        if not isinstance(receipt, dict) or set(receipt) != FUNDED_RECEIPT_FIELDS:
            raise ReplayError(f"funded_public_receipt_schema_mismatch:{name}")
        if receipt["event"] != event:
            raise ReplayError(f"funded_public_receipt_event_mismatch:{name}")
        chain = receipt["chain"]
        if not isinstance(chain, dict) or chain != FUNDED_CHAIN_FIELDS:
            raise ReplayError(f"funded_public_receipt_chain_mismatch:{name}")
        _public_integer(chain.get("specVersion"), f"receipt.{name}.chain.specVersion")
        _public_integer(chain.get("transactionVersion"),
                        f"receipt.{name}.chain.transactionVersion")
        for field in ("inclusionHash", "finalizedHash", "extrinsicBlake2b256",
                      "transactionId", "intentId", "contractAddress", "stateSha256",
                      "ledgerParametersSha256"):
            _public_hex(receipt[field], f"receipt.{name}.{field}")
        inclusion_height = _public_integer(receipt["inclusionHeight"],
                                           f"receipt.{name}.inclusionHeight")
        finalized_height = _public_integer(receipt["finalizedHeight"],
                                           f"receipt.{name}.finalizedHeight")
        _public_integer(receipt["extrinsicIndex"], f"receipt.{name}.extrinsicIndex")
        if finalized_height < inclusion_height:
            raise ReplayError(f"funded_public_not_finalized:{name}")
        secondary = receipt["secondaryStateSha256"]
        if not isinstance(secondary, dict):
            raise ReplayError(f"funded_public_secondary_state_malformed:{name}")
        for address, state_digest in secondary.items():
            _public_hex(address, f"receipt.{name}.secondary.address")
            _public_hex(state_digest, f"receipt.{name}.secondary.digest")
        checked_receipts[name] = receipt

    heights = [checked_receipts[name]["inclusionHeight"] for name in FUNDED_RECEIPTS]
    if heights != sorted(set(heights)):
        raise ReplayError("funded_public_receipt_heights_not_strictly_ordered")
    for field in ("transactionId", "intentId", "extrinsicBlake2b256"):
        values = [checked_receipts[name][field] for name in FUNDED_RECEIPTS]
        if len(values) != len(set(values)):
            raise ReplayError(f"funded_public_receipt_{field}_not_distinct")
    token_address = checked_receipts["deployToken"]["contractAddress"]
    caller_address = checked_receipts["deployCaller"]["contractAddress"]
    if token_address == caller_address:
        raise ReplayError("funded_public_deployments_share_address")
    if checked_receipts["registerWithKey"]["contractAddress"] != token_address:
        raise ReplayError("funded_public_registration_contract_mismatch")
    if checked_receipts["claimMintAndMint"]["contractAddress"] != caller_address:
        raise ReplayError("funded_public_mint_caller_mismatch")
    for name in FUNDED_RECEIPTS[:-1]:
        if checked_receipts[name]["secondaryStateSha256"] != {}:
            raise ReplayError(f"funded_public_unexpected_secondary_state:{name}")
    mint_secondary = checked_receipts["claimMintAndMint"]["secondaryStateSha256"]
    if len(mint_secondary) != 1 or token_address not in mint_secondary:
        raise ReplayError("funded_public_mint_state_not_linked_to_token")

    deployments = report["deployments"]
    if not isinstance(deployments, list) or len(deployments) != len(FUNDED_DEPLOYMENTS):
        raise ReplayError("funded_public_deployment_count_mismatch")
    for slot, (name, operation_index, verifier) in enumerate(FUNDED_DEPLOYMENTS):
        deployment = deployments[slot]
        receipt = checked_receipts[name]
        operation = checked_operations[operation_index]
        expected = {
            "slot": slot,
            "contractAddress": receipt["contractAddress"],
            "entrypoint": operation["entrypoint"],
            "profileSha256": operation["profileSha256"],
            "verifierSha256": verifier,
            "intentId": checked_receipts["claimMintAndMint"]["intentId"],
            "stateSha256": receipt["stateSha256"],
        }
        if (not isinstance(deployment, dict) or type(deployment.get("slot")) is not int
                or deployment != expected or operation["verifierSha256"] != verifier):
            raise ReplayError(f"funded_public_deployment_mismatch:{slot}")

    return {
        "fundedPublicReport": report,
        "summary": {
            "canonicalReportSha256": report_digest,
            "receiptCount": len(FUNDED_RECEIPTS),
            "events": list(FUNDED_EVENTS),
            "inclusionHeights": heights,
            "distinctTransactionIds": len({checked_receipts[name]["transactionId"]
                                            for name in FUNDED_RECEIPTS}),
            "distinctIntentIds": len({checked_receipts[name]["intentId"]
                                      for name in FUNDED_RECEIPTS}),
            "distinctExtrinsicHashes": len({checked_receipts[name]["extrinsicBlake2b256"]
                                            for name in FUNDED_RECEIPTS}),
            "mintOperation": {
                "circuitSha256": mint["circuitSha256"],
                "impactSha256": mint["impactSha256"],
                "profileSha256": mint["profileSha256"],
                "k": mint["k"],
                "srsSha256": mint["srsSha256"],
            },
            "mintStateLinkedToToken": True,
        },
    }


def resolve_proof_srs(root: Path, environment: dict[str, str] | None = None,
                      hash_file: Callable[[Path], str] = file_sha256) -> Path:
    """Resolve and pin the official K15 SRS before starting expensive replays."""
    environment = os.environ if environment is None else environment
    configured = environment.get(PROOF_SRS_ENV, "").strip()
    if configured:
        path = Path(configured).expanduser()
        if not path.is_absolute():
            path = root / path
    else:
        cache_root = root.parents[2] if root.parent.name == "worktrees" else root
        path = cache_root / PROOF_SRS_RELATIVE

    if path.is_symlink() or not path.is_file():
        raise ReplayError("preflight", "official_proof_srs_missing")
    try:
        actual_sha256 = hash_file(path)
    except OSError as error:
        raise ReplayError("preflight", "official_proof_srs_unreadable") from error
    if actual_sha256 != OFFICIAL_K15_SRS_SHA256:
        raise ReplayError("preflight", "official_proof_srs_sha256_mismatch")
    return path.resolve()


def _command(command_runner: Callable[..., Any], argv: list[str], root: Path,
             step: str, env: dict[str, str] | None = None) -> Any:
    try:
        return command_runner(argv, cwd=root, text=True, capture_output=True, check=False,
                              env=env)
    except OSError as error:
        raise ReplayError(step, "command_start_failed") from error


def repository_snapshot(root: Path, command_runner: Callable[..., Any] = subprocess.run
                        ) -> tuple[str, str]:
    revision_result = _command(command_runner, ["git", "rev-parse", "--verify", "HEAD"],
                                root, "repository_snapshot")
    if revision_result.returncode != 0:
        raise ReplayError("repository_snapshot", "head_lookup_failed",
                          revision_result.returncode)
    revision = revision_result.stdout.strip()
    if REVISION.fullmatch(revision) is None:
        raise ReplayError("repository_snapshot", "head_malformed")
    status_result = _command(command_runner,
                              ["git", "status", "--porcelain=v1", "--untracked-files=all"],
                              root, "repository_snapshot")
    if status_result.returncode != 0:
        raise ReplayError("repository_snapshot", "status_lookup_failed",
                          status_result.returncode)
    return revision, status_result.stdout


def _assert_snapshot(root: Path, expected_revision: str,
                     command_runner: Callable[..., Any], step: str) -> None:
    revision, status = repository_snapshot(root, command_runner)
    if revision != expected_revision:
        raise ReplayError(step, "head_changed_during_replay")
    if status:
        raise ReplayError(step, "working_tree_dirty_during_replay")


def _successful_result(command_runner: Callable[..., Any], argv: list[str], root: Path,
                       expected_revision: str, step: str,
                       evidence: dict[str, Any], env: dict[str, str] | None = None) -> Any:
    _assert_snapshot(root, expected_revision, command_runner, step)
    result = _command(command_runner, argv, root, step, env)
    evidence[step] = {"exitCode": result.returncode}
    _assert_snapshot(root, expected_revision, command_runner, step)
    if result.returncode != 0:
        raise ReplayError(step, "command_failed", result.returncode)
    return result


def _single_json_line(stdout: str, step: str) -> dict[str, Any]:
    parsed: list[dict[str, Any]] = []
    for line in stdout.splitlines():
        if not line.startswith("{"):
            continue
        try:
            value = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict):
            parsed.append(value)
    if len(parsed) != 1:
        raise ReplayError(step, "success_json_missing_or_ambiguous")
    return parsed[0]


def _history_markers(stdout: str, source_sha256: str, artifact_sha256: str,
                     step: str) -> dict[str, Any]:
    marker_lines = [line for line in stdout.splitlines()
                    if line.startswith("NOCTIUM_MINT_HISTORIES=")]
    if len(marker_lines) != 1:
        raise ReplayError(step, "history_marker_missing_or_ambiguous")
    try:
        rows = json.loads(marker_lines[0].split("=", 1)[1])
    except json.JSONDecodeError as error:
        raise ReplayError(step, "history_marker_invalid") from error
    if rows != HISTORY_ROWS:
        raise ReplayError(step, "history_marker_unexpected")

    lean_markers = stdout.splitlines().count(HISTORY_CASE_MARKER)
    if lean_markers != 4:
        raise ReplayError(step, "lean_history_markers_incomplete")

    summaries = [HISTORY_CASE_SUMMARY.fullmatch(line)
                 for line in stdout.splitlines() if line.startswith("mint processor cases:")]
    if len(summaries) != 1 or summaries[0] is None:
        raise ReplayError(step, "history_case_summary_missing_or_ambiguous")
    summary = summaries[0]
    if summary.group(1) != source_sha256 or summary.group(2) != artifact_sha256:
        raise ReplayError(step, "history_case_basis_mismatch")
    if SHA256.fullmatch(summary.group(3)) is None:
        raise ReplayError(step, "history_case_digest_malformed")
    lengths = summary.group(4).split(",")
    if len(lengths) != 4 or any(
        re.fullmatch(r"\d{1,4}/\d{1,4}/\d{1,4}", triple) is None
        for triple in lengths
    ):
        raise ReplayError(step, "history_case_lengths_malformed")
    return {
        "rustHistoryRows": 4,
        "leanRustCaseComparisons": lean_markers,
        "processorMutationControls": 8,
        "casePayloadsRetained": False,
    }


def _checked_artifact_result(stdout: str, checker_pins: dict[str, str],
                             artifact_pins: dict[str, str],
                             rejected_substitutions: list[str]) -> dict[str, Any]:
    step = "artifactChecker"
    result = _single_json_line(stdout, step)
    expected = {
        "status": "passed",
        "operation": "OpenZeppelinPort.ConfidentialToken.mint",
        "scope": "host artifact identity",
        "sha256": checker_pins,
        "rejectedSubstitutions": rejected_substitutions,
        "compilerPreservationVerified": False,
        "nativeImplementationVerified": False,
        "manifestDeployable": False,
    }
    if result != expected:
        raise ReplayError(step, "checker_result_or_rejection_controls_mismatch")
    return result


def replay(root: Path = ROOT, checker_pins: dict[str, str] | None = None,
           artifact_pins: dict[str, str] | None = None,
           rejected_substitutions: list[str] | None = None,
           command_runner: Callable[..., Any] = subprocess.run,
           environment: dict[str, str] | None = None,
           hash_file: Callable[[Path], str] = file_sha256,
           full: bool = False) -> dict[str, Any]:
    """Run proof, history and fresh artifact checks, returning redacted evidence."""
    root = root.resolve()
    if checker_pins is None or artifact_pins is None or rejected_substitutions is None:
        checker = runpy.run_path(str(root / "scripts/proofs/check-confidential-token-mint-case.py"))
        if checker_pins is None:
            checker_pins = checker["MINT_CHECKER_PINS"]
        if artifact_pins is None:
            artifact_pins = checker["ARTIFACT_SHA256"]
        if rejected_substitutions is None:
            rejected_substitutions = list(checker["ARTIFACT_EXPECTED_REJECTIONS"])
    assert checker_pins is not None and artifact_pins is not None
    assert rejected_substitutions is not None

    revision, status = repository_snapshot(root, command_runner)
    if status:
        raise ReplayError("preflight", "working_tree_dirty")
    proof_srs = resolve_proof_srs(root, environment, hash_file)
    history_environment = os.environ.copy() if environment is None else dict(environment)
    history_environment[PROOF_SRS_ENV] = str(proof_srs)
    evidence: dict[str, Any] = {
        "schemaVersion": 1,
        "status": "pending_funded_observer",
        "revision": revision,
        "runs": {},
        "fundedObserver": {"status": "pending", "sameHeadResultSupplied": False},
    }

    try:
        proof = _successful_result(
            command_runner,
            ["bash", "scripts/proofs/replay-confidential-token-mint.sh"],
            root, revision, "processorProof", evidence["runs"],
        )
        if proof.stdout.splitlines().count(PROOF_MARKER) != 1:
            raise ReplayError("processorProof", "proof_success_marker_missing_or_ambiguous", 0)
        evidence["runs"]["processorProof"]["stdoutMarkers"] = {
            "mintArtifactChecksAndRejectionControls": "passed",
        }

        history = _successful_result(
            command_runner,
            ["bash", "scripts/proofs/replay-mint-processor-histories.sh"],
            root, revision, "processorHistory", evidence["runs"], history_environment,
        )
        source_sha = checker_pins["examples/openzeppelin/ConfidentialToken.lean"]
        artifact_sha = artifact_pins[
            "OpenZeppelinPort.ConfidentialToken.mint.zkir"]
        evidence["runs"]["processorHistory"]["stdoutMarkers"] = _history_markers(
            history.stdout, source_sha, artifact_sha, "processorHistory")

        scratch_parent = root / "build/experiments"
        if scratch_parent.is_symlink() or not scratch_parent.resolve().is_relative_to(root):
            raise ReplayError("freshArtifacts", "scratch_root_unsafe")
        scratch_parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="mint-case.", dir=scratch_parent) as scratch_name:
            scratch = Path(scratch_name)
            artifacts = scratch / "artifacts"
            artifacts.mkdir()
            compile_result = _successful_result(
                command_runner,
                ["lake", "env", "lean", "--run", "NoctiumMain.lean", "compile",
                 "examples/openzeppelin/ConfidentialToken.lean", "--target",
                 "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json", "--emit", "ledger",
                 "--emit", "witness", "--output", str(artifacts)],
                root, revision, "freshArtifacts", evidence["runs"],
            )
            del compile_result

            check_result = _successful_result(
                command_runner,
                [sys.executable, "-B", "scripts/proofs/check-confidential-token-mint.py",
                 "--artifacts", str(artifacts)],
                root, revision, "artifactChecker", evidence["runs"],
            )
            checked = _checked_artifact_result(
                check_result.stdout, checker_pins, artifact_pins, rejected_substitutions)
            evidence["runs"]["artifactChecker"]["stdoutMarkers"] = {
                "checkerStatus": checked["status"],
                "rejectedSubstitutions": checked["rejectedSubstitutions"],
            }

            artifact_names = {
                "noctium.json": "noctium.json",
                "OpenZeppelinPort.ConfidentialToken.mint.impact.json":
                    "OpenZeppelinPort.ConfidentialToken.mint.impact.json",
                "OpenZeppelinPort.ConfidentialToken.mint.zkir":
                    "OpenZeppelinPort.ConfidentialToken.mint.zkir",
                "OpenZeppelinPort.ConfidentialToken.mint.witness.json":
                    "OpenZeppelinPort.ConfidentialToken.mint.witness.json",
                "OpenZeppelinPort.ConfidentialToken.mint.witness.control.json":
                    "OpenZeppelinPort.ConfidentialToken.mint.witness.control.json",
            }
            actual_hashes: dict[str, str] = {}
            for filename in artifact_names.values():
                path = artifacts / filename
                if path.is_symlink() or not path.is_file():
                    raise ReplayError("freshArtifacts", "emitted_artifact_missing_or_symlinked")
                actual_hashes[filename] = sha256(path.read_bytes())
            if actual_hashes != artifact_pins:
                raise ReplayError("freshArtifacts", "fresh_artifact_bytes_mismatch")
            evidence["freshArtifactSha256"] = actual_hashes

            if full:
                funded = _successful_result(
                    command_runner,
                    [sys.executable, "-B", FUNDED_ADAPTER],
                    root, revision, "fundedObserver", evidence["runs"],
                )
                funded_result = validate_funded_public(
                    funded.stdout, revision, compiler_digest(root, revision), artifacts,
                    checker_pins, artifact_pins, root)
                if _fresh_artifact_hashes(artifacts, artifact_pins) != actual_hashes:
                    raise ReplayError("fresh_artifact_bytes_changed_during_funded_replay")
                evidence["fundedPublicReport"] = funded_result["fundedPublicReport"]
                evidence["runs"]["fundedObserver"]["stdoutMarkers"] = funded_result["summary"]
                evidence["status"] = "passed"
                evidence["fundedObserver"] = {
                    "status": "passed", "sameHeadResultSupplied": True,
                }

        _assert_snapshot(root, revision, command_runner, "finalSnapshot")
        evidence["worktreeCleanAtEnd"] = True
    except ReplayError:
        # TemporaryDirectory removes any emitted artifacts and its private
        # intermediates during exception unwinding.
        raise
    return evidence


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="also run and validate the funded public observer")
    args = parser.parse_args(argv)
    try:
        checker = runpy.run_path(str(ROOT / "scripts/proofs/check-confidential-token-mint-case.py"))
        if args.full:
            adapter_path = ROOT / FUNDED_ADAPTER
            adapter_pin = checker["CURRENT_FILE_SHA256"][FUNDED_ADAPTER]
            if (adapter_path.is_symlink() or not adapter_path.is_file()
                    or file_sha256(adapter_path) != adapter_pin):
                raise ReplayError("preflight", "funded_adapter_script_pin_mismatch")
        evidence = replay(
            ROOT,
            checker["MINT_CHECKER_PINS"],
            checker["ARTIFACT_SHA256"],
            checker["ARTIFACT_EXPECTED_REJECTIONS"],
            full=args.full,
        )
    except ReplayError as error:
        print(canonical_json({"status": "rejected", "step": error.step,
                              "reason": error.reason, "exitCode": error.exit_code}))
        return 1
    print(canonical_json(evidence))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
