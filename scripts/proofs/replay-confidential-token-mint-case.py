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
    "build/verified-params/ledger-9-zkir-321/bls_midnight_2p15")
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

    def __init__(self, step: str, reason: str, exit_code: int | None = None):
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
           hash_file: Callable[[Path], str] = file_sha256) -> dict[str, Any]:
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
                 "profiles/midnight-ledger-9-zkir-3.2.1-target.json", "--emit", "ledger",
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

        _assert_snapshot(root, revision, command_runner, "finalSnapshot")
        evidence["worktreeCleanAtEnd"] = True
    except ReplayError:
        # TemporaryDirectory removes any emitted artifacts and its private
        # intermediates during exception unwinding.
        raise
    return evidence


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args(argv)
    try:
        checker = runpy.run_path(str(ROOT / "scripts/proofs/check-confidential-token-mint-case.py"))
        evidence = replay(
            ROOT,
            checker["MINT_CHECKER_PINS"],
            checker["ARTIFACT_SHA256"],
            checker["ARTIFACT_EXPECTED_REJECTIONS"],
        )
    except ReplayError as error:
        print(json.dumps({"status": "rejected", "step": error.step,
                          "reason": error.reason, "exitCode": error.exit_code}, sort_keys=True))
        return 1
    print(json.dumps(evidence, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
