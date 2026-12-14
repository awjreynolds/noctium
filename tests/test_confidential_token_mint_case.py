"""Lightweight integrity controls for the redacted mint conformance record."""
from __future__ import annotations

from copy import deepcopy
from contextlib import redirect_stdout
import hashlib
from io import StringIO
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/check-confidential-token-mint-case.py"
REPORT = ROOT / "docs/development/confidential-token-mint-case.json"
CHECKER = runpy.run_path(str(SCRIPT))
RUNNER_SCRIPT = ROOT / "scripts/proofs/replay-confidential-token-mint-case.py"
RUNNER = runpy.run_path(str(RUNNER_SCRIPT))


class FakeReplayCommands:
    def __init__(self, root: Path, mode: str = "success") -> None:
        self.root = root
        self.mode = mode
        self.revision = "a" * 40
        self.dirty = False
        self.calls: list[list[str]] = []
        self.srs_path = root / "official-k15.srs"
        self.srs_path.write_bytes(b"test placeholder, hash is injected")
        self.environment = {RUNNER["PROOF_SRS_ENV"]: str(self.srs_path)}
        self.history_environment: dict[str, str] | None = None
        self.checker_pins = {
            "examples/openzeppelin/ConfidentialToken.lean": "1" * 64,
            "profiles/midnight-ledger-9-zkir-3.2.1-target.json": "2" * 64,
        }
        self.artifact_bytes = {
            "noctium.json": b"fresh manifest",
            "OpenZeppelinPort.ConfidentialToken.mint.impact.json": b"fresh impact",
            "OpenZeppelinPort.ConfidentialToken.mint.zkir": b"fresh zkir",
            "OpenZeppelinPort.ConfidentialToken.mint.witness.json": b"fresh witness",
            "OpenZeppelinPort.ConfidentialToken.mint.witness.control.json": b"fresh control",
        }
        self.artifact_pins = {name: hashlib.sha256(data).hexdigest()
                              for name, data in self.artifact_bytes.items()}
        self.checker_pins.update(self.artifact_pins)
        self.rejections = list(CHECKER["ARTIFACT_EXPECTED_REJECTIONS"])

    @staticmethod
    def result(argv: list[str], stdout: str = "", code: int = 0) -> subprocess.CompletedProcess:
        return subprocess.CompletedProcess(argv, code, stdout, "")

    def __call__(self, argv: list[str], **kwargs) -> subprocess.CompletedProcess:
        self.calls.append(argv)
        if argv[:3] == ["git", "rev-parse", "--verify"]:
            return self.result(argv, self.revision + "\n")
        if argv[:2] == ["git", "status"]:
            return self.result(argv, " M injected-file\n" if self.dirty else "")
        if argv[:2] == ["bash", "scripts/proofs/replay-confidential-token-mint.sh"]:
            if self.mode == "dirty_after_proof":
                self.dirty = True
            if self.mode == "head_after_proof":
                self.revision = "b" * 40
            return self.result(argv, "proof output\n" + RUNNER["PROOF_MARKER"] + "\n")
        if argv[:2] == ["bash", "scripts/proofs/replay-mint-processor-histories.sh"]:
            self.history_environment = kwargs.get("env")
            source = self.checker_pins["examples/openzeppelin/ConfidentialToken.lean"]
            artifact = self.artifact_pins[
                "OpenZeppelinPort.ConfidentialToken.mint.zkir"]
            rows = deepcopy(RUNNER["HISTORY_ROWS"])
            if self.mode == "fake_history_marker":
                rows[0]["activeOperations"] = 1
                return self.result(argv, "NOCTIUM_MINT_HISTORIES=" +
                                   json.dumps(rows, separators=(",", ":")) + "\n")
            lines = ["NOCTIUM_MINT_HISTORIES=" +
                     json.dumps(rows, separators=(",", ":"))]
            lines.extend([RUNNER["HISTORY_CASE_MARKER"]] * 4)
            lines.append(
                "mint processor cases: four verified; source=" + source +
                "; artifact=" + artifact + "; caseDigest=" + "d" * 64 +
                "; public/private/active lengths=1/2/3,1/2/3,1/2/3,1/2/3")
            return self.result(argv, "\n".join(lines) + "\n")
        if argv[0] == "lake":
            artifacts = Path(argv[argv.index("--output") + 1])
            for filename, data in self.artifact_bytes.items():
                (artifacts / filename).write_bytes(
                    b"stale artifact" if self.mode == "stale_artifact" else data)
            return self.result(argv)
        if any(item.endswith("check-confidential-token-mint.py") for item in argv):
            rejections = list(self.rejections)
            if self.mode == "missing_rejection_controls":
                rejections.pop()
            result = {
                "status": "passed",
                "operation": "OpenZeppelinPort.ConfidentialToken.mint",
                "scope": "host artifact identity",
                "sha256": self.checker_pins,
                "rejectedSubstitutions": rejections,
                "compilerPreservationVerified": False,
                "nativeImplementationVerified": False,
                "manifestDeployable": False,
            }
            return self.result(argv, json.dumps(result, sort_keys=True) + "\n")
        raise AssertionError(f"unexpected command: {argv}")


def run_fake_replay(root: Path, fake: FakeReplayCommands,
                    environment: dict[str, str] | None = None,
                    hash_file=None) -> dict:
    return RUNNER["replay"](
        root,
        fake.checker_pins,
        fake.artifact_pins,
        fake.rejections,
        command_runner=fake,
        environment=fake.environment if environment is None else environment,
        hash_file=hash_file or (lambda _path: RUNNER["OFFICIAL_K15_SRS_SHA256"]),
    )


def assert_scratch_empty(test: unittest.TestCase, root: Path) -> None:
    scratch = root / "build/experiments"
    if scratch.exists():
        test.assertEqual(list(scratch.iterdir()), [])


class ConfidentialTokenMintCaseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.baseline = json.loads(REPORT.read_text(encoding="utf-8"))

    def validate(self, case: dict) -> dict:
        return CHECKER["validate_case"](case, ROOT)

    def rejected(self, case: dict, reason: str) -> None:
        with self.assertRaisesRegex(CHECKER["CaseError"], reason):
            self.validate(case)

    def test_historical_case_is_valid_but_not_claimed_same_head(self) -> None:
        result = self.validate(deepcopy(self.baseline))
        self.assertEqual(result["status"], "pending_exact_head_replay")
        self.assertFalse(result["sameHeadConformance"])
        self.assertFalse(result["rawReceiptsRetained"])

    def test_rejects_stale_processor_theorem_file_hash(self) -> None:
        case = deepcopy(self.baseline)
        case["files"]["proofs/ConfidentialTokenMintProcessorOperation.lean"] = "0" * 64
        self.rejected(case, "file_digest_map_mismatch")

    def test_rejects_stale_source_hash(self) -> None:
        case = deepcopy(self.baseline)
        case["operation"]["sourcePolicy"]["sourceSha256"] = "0" * 64
        self.rejected(case, "source_policy_or_write_mismatch")

    def test_rejects_stale_emitted_artifact_hash(self) -> None:
        case = deepcopy(self.baseline)
        case["artifacts"]["zkirSha256"] = "0" * 64
        self.rejected(case, "artifact_or_profile_digest_mismatch")

    def test_rejects_stale_target_profile_hash(self) -> None:
        case = deepcopy(self.baseline)
        case["artifacts"]["targetProfileSha256"] = "0" * 64
        self.rejected(case, "artifact_or_profile_digest_mismatch")

    def test_rejects_dropped_recipient_write(self) -> None:
        case = deepcopy(self.baseline)
        case["operation"]["sourcePolicy"]["effects"].pop()
        self.rejected(case, "source_policy_or_write_mismatch")

    def test_rejects_altered_funded_receipt_digest(self) -> None:
        case = deepcopy(self.baseline)
        case["fundedObserverReplay"]["receiptSha256"] = "0" * 64
        self.rejected(case, "funded_receipt_or_state_mismatch")

    def test_rejects_altered_state_digest(self) -> None:
        case = deepcopy(self.baseline)
        case["fundedObserverReplay"]["tokenStateSha256"] = "0" * 64
        self.rejected(case, "funded_receipt_or_state_mismatch")

    def test_rejects_altered_receipt_inclusion_height(self) -> None:
        case = deepcopy(self.baseline)
        case["fundedObserverReplay"]["finalizedInclusionHeights"][0] = 7
        self.rejected(case, "funded_receipt_or_state_mismatch")

    def test_rejects_fabricated_same_head_revision_and_output_hashes(self) -> None:
        case = deepcopy(self.baseline)
        case["status"] = "passed"
        case["sameHeadReplay"].update({
            "status": "passed",
            "revision": case["basisRevision"],
            "processorOutputSha256": "1" * 64,
            "historyOutputSha256": "2" * 64,
            "fundedOutputSha256": "3" * 64,
        })
        self.rejected(case,
                      "same_head_claim_requires_retained_replay_outputs_and_current_artifact_bytes")

    def test_nonfunded_runner_checks_all_boundaries_and_stays_pending(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            fake = FakeReplayCommands(root)
            evidence = run_fake_replay(root, fake)
            self.assertEqual(evidence["status"], "pending_funded_observer")
            self.assertEqual(evidence["fundedObserver"], {
                "status": "pending", "sameHeadResultSupplied": False,
            })
            self.assertEqual(evidence["runs"]["processorHistory"]["stdoutMarkers"][
                "leanRustCaseComparisons"], 4)
            self.assertEqual(evidence["freshArtifactSha256"], fake.artifact_pins)
            self.assertEqual(fake.history_environment[RUNNER["PROOF_SRS_ENV"]],
                             str(fake.srs_path.resolve()))
            assert_scratch_empty(self, root)

    def test_resolves_default_verified_k15_cache(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            checkout = Path(directory) / "checkout"
            root = checkout / "build/worktrees/roadmap-batch"
            root.mkdir(parents=True)
            cache = checkout / RUNNER["PROOF_SRS_RELATIVE"]
            cache.parent.mkdir(parents=True)
            cache.write_bytes(b"test placeholder")
            resolved = RUNNER["resolve_proof_srs"](
                root, {}, lambda _path: RUNNER["OFFICIAL_K15_SRS_SHA256"])
            self.assertEqual(resolved, cache.resolve())

    def test_missing_or_mismatched_k15_srs_fails_before_replays(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            fake = FakeReplayCommands(root)
            with self.assertRaisesRegex(RUNNER["ReplayError"],
                                        "official_proof_srs_missing"):
                run_fake_replay(root, fake, environment={})
            self.assertFalse(any(argv[0] == "bash" for argv in fake.calls))

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            fake = FakeReplayCommands(root)
            wrong = root / "wrong.srs"
            wrong.write_bytes(b"wrong SRS")
            with self.assertRaisesRegex(RUNNER["ReplayError"],
                                        "official_proof_srs_sha256_mismatch"):
                run_fake_replay(
                    root, fake, {RUNNER["PROOF_SRS_ENV"]: str(wrong)},
                    hash_file=RUNNER["file_sha256"])
            self.assertFalse(any(argv[0] == "bash" for argv in fake.calls))

    def test_rejects_fake_history_marker(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with self.assertRaisesRegex(RUNNER["ReplayError"], "history_marker_unexpected"):
                run_fake_replay(root, FakeReplayCommands(root, "fake_history_marker"))
            assert_scratch_empty(self, root)

    def test_rejects_stale_artifact_bytes(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with self.assertRaisesRegex(RUNNER["ReplayError"], "fresh_artifact_bytes_mismatch"):
                run_fake_replay(root, FakeReplayCommands(root, "stale_artifact"))
            assert_scratch_empty(self, root)

    def test_rejects_changed_head_and_dirty_tree_during_replay(self) -> None:
        for mode, reason in (("head_after_proof", "head_changed_during_replay"),
                             ("dirty_after_proof", "working_tree_dirty_during_replay")):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                with self.assertRaisesRegex(RUNNER["ReplayError"], reason):
                    run_fake_replay(root, FakeReplayCommands(root, mode))
                assert_scratch_empty(self, root)

    def test_rejects_missing_artifact_rejection_controls(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with self.assertRaisesRegex(
                    RUNNER["ReplayError"], "checker_result_or_rejection_controls_mismatch"):
                run_fake_replay(root, FakeReplayCommands(root, "missing_rejection_controls"))
            assert_scratch_empty(self, root)

    def test_checker_rejects_fabricated_history_success_marker(self) -> None:
        evidence = {
            "schemaVersion": 1,
            "status": "pending_funded_observer",
            "revision": "a" * 40,
            "runs": {
                "processorProof": {
                    "exitCode": 0,
                    "stdoutMarkers": {"mintArtifactChecksAndRejectionControls": "passed"},
                },
                "processorHistory": {
                    "exitCode": 0,
                    "stdoutMarkers": {
                        "rustHistoryRows": 4,
                        "leanRustCaseComparisons": 3,
                        "processorMutationControls": 8,
                        "casePayloadsRetained": False,
                    },
                },
                "freshArtifacts": {"exitCode": 0},
                "artifactChecker": {
                    "exitCode": 0,
                    "stdoutMarkers": {
                        "checkerStatus": "passed",
                        "rejectedSubstitutions": CHECKER["ARTIFACT_EXPECTED_REJECTIONS"],
                    },
                },
            },
            "fundedObserver": {"status": "pending", "sameHeadResultSupplied": False},
            "freshArtifactSha256": CHECKER["ARTIFACT_SHA256"],
            "worktreeCleanAtEnd": True,
        }
        with self.assertRaisesRegex(CHECKER["CaseError"], "same_head_history_marker_mismatch"):
            CHECKER["validate_replay_evidence"](evidence, ROOT)

    def test_runner_help_exits_before_loading_or_running_replays(self) -> None:
        runpy_module = RUNNER["runpy"]
        original_run_path = runpy_module.run_path

        def unexpected_runner_load(*args, **kwargs):
            self.fail("--help loaded replay code")

        try:
            runpy_module.run_path = unexpected_runner_load
            with redirect_stdout(StringIO()):
                with self.assertRaises(SystemExit) as result:
                    RUNNER["main"](["--help"])
            self.assertEqual(result.exception.code, 0)
        finally:
            runpy_module.run_path = original_run_path


if __name__ == "__main__":
    unittest.main()
