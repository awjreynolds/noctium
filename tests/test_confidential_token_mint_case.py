"""Lightweight integrity controls for the redacted mint conformance record."""
from __future__ import annotations

from copy import deepcopy
from contextlib import redirect_stdout
import hashlib
from io import StringIO
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/check-confidential-token-mint-case.py"
REPORT = ROOT / "docs/development/confidential-token-mint-case.json"
CHECKER = runpy.run_path(str(SCRIPT))
RUNNER_SCRIPT = ROOT / "scripts/proofs/replay-confidential-token-mint-case.py"
RUNNER = runpy.run_path(str(RUNNER_SCRIPT))
VERIFIERS = {"registerWithKey": "c" * 64} | {
    RUNNER["FUNDED_OPERATION_ENTRYPOINTS"][index]: verifier
    for _, index, verifier in RUNNER["FUNDED_DEPLOYMENTS"]}
IDENTITY = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))
SOURCE_FILES = {("Noctium/Test.lean" if path == "Noctium" else path): "e" * 40 for path in IDENTITY["SOURCES"]}
SOURCE_LISTING = b"".join(f"100644 blob {blob}\t{path}\0".encode() for path, blob in sorted(SOURCE_FILES.items()))
COMPILER = IDENTITY["identity"](SOURCE_FILES, SOURCE_FILES, "proof")


def copied_root(root: Path) -> Path:
    """Copy each file that the checker reads from disk."""
    for relative in (*CHECKER["CURRENT_FILE_SHA256"],
                     "scripts/proofs/check-source-operation-artifacts.py"):
        (root / relative).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / relative, root / relative)
    return root


def make_deployments(operations: list[dict], receipts: dict) -> list[dict]:
    return [{
        "slot": slot,
        "contractAddress": receipts[name]["contractAddress"],
        "entrypoint": operation["entrypoint"],
        "profileSha256": operation["profileSha256"],
        "verifierSha256": operation["verifierSha256"],
        "intentId": receipts["claimMintAndMint"]["intentId"],
        "stateSha256": receipts[name]["stateSha256"],
    } for slot, (name, operation) in enumerate((
        ("deployCaller", operations[0]), ("deployToken", operations[2])))]


def altered_deployments(report: dict):
    """Rehash each mutation to exercise the links beyond the digest check."""
    def updated(*, omit_deployments=False, **fields):
        changed = dict(report, **fields)
        if omit_deployments:
            del changed["deployments"]
        del changed["canonicalReportSha256"]
        changed["canonicalReportSha256"] = hashlib.sha256(json.dumps(
            changed, sort_keys=True, separators=(",", ":"), ensure_ascii=False
        ).encode("utf-8")).hexdigest()
        return changed

    yield "missing deployments", updated(omit_deployments=True)
    caller, mint = report["deployments"]
    for label, deployments in (
        ("object", {}), ("short", [caller]), ("long", [caller, mint, mint]),
        ("order", [mint, caller]), ("entry type", [None, mint]),
        ("extra key", [dict(caller, unapproved="field"), mint]),
        ("missing key", [caller, {k: v for k, v in mint.items() if k != "intentId"}]),
        ("boolean caller", [dict(caller, slot=False), mint]),
        ("boolean mint", [caller, dict(mint, slot=True)]),
        ("float slot", [caller, dict(mint, slot=1.0)]),
        ("duplicate slot", [caller, dict(mint, slot=0)]),
        ("address", [dict(caller, contractAddress=mint["contractAddress"]), mint]),
        ("state", [caller, dict(mint, stateSha256=caller["stateSha256"])]),
        ("profile", [dict(caller, profileSha256="d" * 64), mint]),
        ("intent", [caller, dict(mint, intentId=report["receipts"]["deployToken"]["intentId"])]),
        ("entrypoint", [caller, dict(mint, entrypoint="registerWithKey")]),
    ):
        yield label, updated(deployments=deployments)
    swapped = [dict(caller, verifierSha256=mint["verifierSha256"]),
               dict(mint, verifierSha256=caller["verifierSha256"])]
    yield "swapped installed keys", updated(deployments=swapped)
    operations = deepcopy(report["operations"])
    operations[0]["verifierSha256"] = swapped[0]["verifierSha256"]
    operations[2]["verifierSha256"] = swapped[1]["verifierSha256"]
    yield "swapped installed and operation keys", updated(deployments=swapped, operations=operations)


class FakeReplayCommands:
    def __init__(self, root: Path, mode: str = "success",
                 funded_mode: str = "success") -> None:
        self.root = root
        self.mode = mode
        self.funded_mode = funded_mode
        self.revision = "a" * 40
        self.dirty = False
        self.calls: list[list[str]] = []
        self.srs_path = root / "official-k15.srs"
        self.srs_path.write_bytes(b"test placeholder, hash is injected")
        self.environment = {RUNNER["PROOF_SRS_ENV"]: str(self.srs_path)}
        self.history_environment: dict[str, str] | None = None
        self.artifacts_path: Path | None = None
        self.ledger_parameter_hashes: list[str] = []
        profile = root / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
        profile.parent.mkdir(parents=True)
        profile.write_bytes(b"fresh target profile")
        self.checker_pins = {
            "examples/openzeppelin/ConfidentialToken.lean": "1" * 64,
            "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json":
                hashlib.sha256(profile.read_bytes()).hexdigest(),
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

    def funded_marker(self) -> str:
        if self.artifacts_path is None:
            raise AssertionError("funded adapter ran before fresh artifact emission")
        token, caller = "a" * 64, "b" * 64
        operations = []
        for index, (entrypoint, degree) in enumerate(zip(
                RUNNER["FUNDED_OPERATION_ENTRYPOINTS"],
                RUNNER["FUNDED_OPERATION_K"], strict=True), 1):
            operations.append({
                "entrypoint": entrypoint,
                "compilerDigest": COMPILER,
                "manifestSha256": f"{index:064x}",
                "circuitSha256": (self.artifact_pins[
                    "OpenZeppelinPort.ConfidentialToken.mint.zkir"]
                    if entrypoint == "mint" else f"{index + 10:064x}"),
                "impactSha256": (self.artifact_pins[
                    "OpenZeppelinPort.ConfidentialToken.mint.impact.json"]
                    if entrypoint == "mint" else f"{index + 20:064x}"),
                "profileSha256": self.checker_pins[
                    "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"],
                "verifierSha256": VERIFIERS[entrypoint],
                "k": degree,
                "srsSha256": (RUNNER["OFFICIAL_K15_SRS_SHA256"] if degree == 15
                              else f"{index + 40:064x}"),
            })
        chain = dict(RUNNER["FUNDED_CHAIN_FIELDS"])
        receipts = {}
        self.ledger_parameter_hashes = []
        for index, (name, event) in enumerate(zip(
                RUNNER["FUNDED_RECEIPTS"], RUNNER["FUNDED_EVENTS"], strict=True), 1):
            address = token if name in ("deployToken", "registerWithKey") else caller
            ledger_parameters = f"{index + 700:064x}"
            self.ledger_parameter_hashes.append(ledger_parameters)
            receipts[name] = {
                "event": event,
                "chain": chain,
                "inclusionHash": f"{index + 100:064x}",
                "inclusionHeight": 10 + index * 3,
                "finalizedHash": f"{index + 200:064x}",
                "finalizedHeight": 11 + index * 3,
                "extrinsicBlake2b256": f"{index + 300:064x}",
                "extrinsicIndex": 0,
                "transactionId": f"{index + 400:064x}",
                "intentId": f"{index + 500:064x}",
                "contractAddress": address,
                "stateSha256": f"{index + 600:064x}",
                "secondaryStateSha256": ({token: f"{index + 700:064x}"}
                                          if name == "claimMintAndMint" else {}),
                "ledgerParametersSha256": ledger_parameters,
            }
        report = {
            "schemaVersion": 1,
            "compilerRevision": self.revision,
            "genesis": RUNNER["FUNDED_GENESIS"],
            "profile": RUNNER["FUNDED_PROFILE"],
            "runtimeCodeHash": "8" * 64,
            "metadataFingerprintSha256": "9" * 64,
            "operations": operations,
            "deployments": make_deployments(operations, receipts),
            "receipts": receipts,
        }
        if self.funded_mode == "schema_bool":
            report["schemaVersion"] = True
        elif self.funded_mode == "schema_float":
            report["schemaVersion"] = 1.0
        elif self.funded_mode == "wrong_revision":
            report["compilerRevision"] = "c" * 40
        elif self.funded_mode == "wrong_compiler":
            report["operations"][0]["compilerDigest"] = "c" * 64
        elif self.funded_mode == "k_float":
            report["operations"][-1]["k"] = 15.0
        elif self.funded_mode == "spec_version_float":
            chain["specVersion"] = 3_000_000.0
        elif self.funded_mode == "transaction_version_float":
            chain["transactionVersion"] = 4.0
        elif self.funded_mode == "stale_circuit":
            report["operations"][-1]["circuitSha256"] = "d" * 64
        elif self.funded_mode == "stale_impact":
            report["operations"][-1]["impactSha256"] = "d" * 64
        elif self.funded_mode == "stale_profile":
            report["operations"][-1]["profileSha256"] = "d" * 64
        elif self.funded_mode == "duplicate_transaction":
            report["receipts"]["claimMintAndMint"]["transactionId"] = \
                report["receipts"]["deployToken"]["transactionId"]
        elif self.funded_mode == "broken_mint_state":
            report["receipts"]["claimMintAndMint"]["secondaryStateSha256"] = {
                caller: "a" * 64}
        elif self.funded_mode == "malformed_ledger_parameter":
            report["receipts"]["deployToken"]["ledgerParametersSha256"] = "bad-digest"
        unsigned = dict(report)
        report["canonicalReportSha256"] = RUNNER["sha256"](
            RUNNER["canonical_json"](unsigned).encode("utf-8"))
        if self.funded_mode == "wrong_digest":
            report["canonicalReportSha256"] = "0" * 64
        encoded = RUNNER["canonical_json"](report)
        if self.funded_mode == "duplicate_marker":
            return RUNNER["FUNDED_MARKER"] + encoded + "\n" + RUNNER["FUNDED_MARKER"] + encoded
        if self.funded_mode == "missing_marker":
            return "no funded output\n"
        return RUNNER["FUNDED_MARKER"] + encoded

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
            self.artifacts_path = artifacts
            for filename, data in self.artifact_bytes.items():
                (artifacts / filename).write_bytes(
                    b"stale artifact" if self.mode == "stale_artifact" else data)
            return self.result(argv)
        if any(item.endswith(RUNNER["FUNDED_ADAPTER"]) for item in argv):
            if self.funded_mode == "command_failure":
                return self.result(argv, "", 7)
            return self.result(argv, self.funded_marker())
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
                    hash_file=None, full: bool = False) -> dict:
    replay = RUNNER["replay"]
    with mock.patch.dict(replay.__globals__, compiler_digest=lambda _root, _revision: COMPILER):
        return replay(
            root,
            fake.checker_pins,
            fake.artifact_pins,
            fake.rejections,
            command_runner=fake,
            environment=fake.environment if environment is None else environment,
            hash_file=hash_file or (lambda _path: RUNNER["OFFICIAL_K15_SRS_SHA256"]),
            full=full,
        )


def assert_scratch_empty(test: unittest.TestCase, root: Path) -> None:
    scratch = root / "build/experiments"
    if scratch.exists():
        test.assertEqual(list(scratch.iterdir()), [])


def make_checker_full_evidence(revision: str = "a" * 40) -> dict:
    mint = {
        "circuitSha256": CHECKER["ARTIFACT_SHA256"][
            "OpenZeppelinPort.ConfidentialToken.mint.zkir"],
        "impactSha256": CHECKER["ARTIFACT_SHA256"][
            "OpenZeppelinPort.ConfidentialToken.mint.impact.json"],
        "profileSha256": CHECKER["LEDGER_10_PROFILE_SHA256"],
        "k": 15,
        "srsSha256": RUNNER["OFFICIAL_K15_SRS_SHA256"],
    }
    operations = []
    for index, (entrypoint, degree) in enumerate(zip(
            RUNNER["FUNDED_OPERATION_ENTRYPOINTS"],
            RUNNER["FUNDED_OPERATION_K"], strict=True), 1):
        operations.append({
            "entrypoint": entrypoint,
            "compilerDigest": COMPILER,
            "manifestSha256": f"{index:064x}",
            "circuitSha256": (mint["circuitSha256"] if degree == 15
                              else f"{index + 10:064x}"),
            "impactSha256": (mint["impactSha256"] if degree == 15
                             else f"{index + 20:064x}"),
            "profileSha256": mint["profileSha256"],
            "verifierSha256": VERIFIERS[entrypoint],
            "k": degree,
            "srsSha256": (mint["srsSha256"] if degree == 15
                          else f"{index + 40:064x}"),
        })

    token, caller = "a" * 64, "b" * 64
    receipts = {}
    heights = []
    for index, (name, event) in enumerate(zip(
            RUNNER["FUNDED_RECEIPTS"], RUNNER["FUNDED_EVENTS"], strict=True), 1):
        address = token if name in ("deployToken", "registerWithKey") else caller
        inclusion_height = 7 + (index - 1) * 4
        heights.append(inclusion_height)
        receipts[name] = {
            "event": event,
            "chain": dict(RUNNER["FUNDED_CHAIN_FIELDS"]),
            "inclusionHash": f"{index + 100:064x}",
            "inclusionHeight": inclusion_height,
            "finalizedHash": f"{index + 200:064x}",
            "finalizedHeight": inclusion_height + 1,
            "extrinsicBlake2b256": f"{index + 300:064x}",
            "extrinsicIndex": 0,
            "transactionId": f"{index + 400:064x}",
            "intentId": f"{index + 500:064x}",
            "contractAddress": address,
            "stateSha256": f"{index + 600:064x}",
            "secondaryStateSha256": ({token: f"{index + 700:064x}"}
                                      if name == "claimMintAndMint" else {}),
            "ledgerParametersSha256": f"{index + 800:064x}",
        }

    report = {
        "schemaVersion": 1,
        "compilerRevision": revision,
        "genesis": RUNNER["FUNDED_GENESIS"],
        "profile": RUNNER["FUNDED_PROFILE"],
        "runtimeCodeHash": "8" * 64,
        "metadataFingerprintSha256": "9" * 64,
        "operations": operations,
        "deployments": make_deployments(operations, receipts),
        "receipts": receipts,
    }
    report["canonicalReportSha256"] = hashlib.sha256(json.dumps(
        report, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode("utf-8")).hexdigest()
    funded_markers = {
        "canonicalReportSha256": report["canonicalReportSha256"],
        "receiptCount": 4,
        "events": list(RUNNER["FUNDED_EVENTS"]),
        "inclusionHeights": heights,
        "distinctTransactionIds": 4,
        "distinctIntentIds": 4,
        "distinctExtrinsicHashes": 4,
        "mintOperation": mint,
        "mintStateLinkedToToken": True,
    }
    return {
        "schemaVersion": 1,
        "status": "passed",
        "revision": revision,
        "runs": {
            "processorProof": {"exitCode": 0, "stdoutMarkers": {
                "mintArtifactChecksAndRejectionControls": "passed"}},
            "processorHistory": {"exitCode": 0, "stdoutMarkers": {
                "rustHistoryRows": 4, "leanRustCaseComparisons": 4,
                "processorMutationControls": 8, "casePayloadsRetained": False}},
            "freshArtifacts": {"exitCode": 0},
            "artifactChecker": {"exitCode": 0, "stdoutMarkers": {
                "checkerStatus": "passed",
                "rejectedSubstitutions": CHECKER["ARTIFACT_EXPECTED_REJECTIONS"]}},
            "fundedObserver": {"exitCode": 0, "stdoutMarkers": funded_markers},
        },
        "fundedObserver": {"status": "passed", "sameHeadResultSupplied": True},
        "freshArtifactSha256": CHECKER["ARTIFACT_SHA256"],
        "fundedPublicReport": report,
        "worktreeCleanAtEnd": True,
    }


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

    def test_rejects_ledger_10_in_the_ledger_9_basis(self) -> None:
        case = deepcopy(self.baseline)
        del case["files"][CHECKER["BASIS_PROFILE"]]
        case["files"][CHECKER["LEDGER_10_PROFILE"]] = CHECKER["LEDGER_10_PROFILE_SHA256"]
        self.rejected(case, "file_digest_map_mismatch")
        case = deepcopy(self.baseline)
        case["artifacts"]["targetProfileSha256"] = CHECKER["LEDGER_10_PROFILE_SHA256"]
        self.rejected(case, "artifact_or_profile_digest_mismatch")
        case = deepcopy(self.baseline)
        case["artifacts"]["impactSha256"] = CHECKER["ARTIFACT_SHA256"][
            "OpenZeppelinPort.ConfidentialToken.mint.impact.json"]
        self.rejected(case, "artifact_or_profile_digest_mismatch")

    def test_rejects_ledger_9_in_live_reports(self) -> None:
        for field, reason in (
            ("profile", "funded_public_report_chain_profile_mismatch"),
            ("profileSha256", "funded_public_report_operation_identity_mismatch:2"),
        ):
            with self.subTest(field=field):
                evidence = make_checker_full_evidence()
                report = evidence["fundedPublicReport"]
                markers = evidence["runs"]["fundedObserver"]["stdoutMarkers"]
                if field == "profile":
                    report[field] = "midnight-ledger-9-zkir-3.2.1"
                else:
                    report["operations"][2][field] = CHECKER["BASIS_FILE_SHA256"][
                        CHECKER["BASIS_PROFILE"]]
                del report["canonicalReportSha256"]
                digest = hashlib.sha256(RUNNER["canonical_json"](report).encode()).hexdigest()
                report["canonicalReportSha256"] = digest
                markers["canonicalReportSha256"] = digest
                with self.assertRaisesRegex(CHECKER["CaseError"], reason):
                    CHECKER["validate_funded_public_report"](
                        report, evidence["revision"], COMPILER,
                        evidence["freshArtifactSha256"], markers)

    def test_static_case_schema_rejects_float_and_boolean_versions(self) -> None:
        for version in (True, 1.0):
            with self.subTest(version=version):
                case = deepcopy(self.baseline)
                case["schemaVersion"] = version
                self.rejected(case, "case_identity_mismatch")

    def test_current_native_runner_pin_is_separate_from_historical_basis(self) -> None:
        case = deepcopy(self.baseline)
        self.assertEqual(case["files"]["scripts/proofs/run-native-assurance.py"],
                         CHECKER["BASIS_FILE_SHA256"][
                             "scripts/proofs/run-native-assurance.py"])
        self.assertNotEqual(CHECKER["BASIS_FILE_SHA256"][
            "scripts/proofs/run-native-assurance.py"], CHECKER["CURRENT_FILE_SHA256"][
                "scripts/proofs/run-native-assurance.py"])

    def test_current_live_driver_has_a_separate_pin(self) -> None:
        self.assertNotEqual(CHECKER["BASIS_FILE_SHA256"][
            "runtime/tests/confidential_token.rs"], CHECKER["CURRENT_FILE_SHA256"][
                "runtime/tests/confidential_token.rs"])

    def test_rejects_a_changed_driver_on_disk(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = copied_root(Path(directory).resolve())
            git_directory = subprocess.run(
                ["git", "rev-parse", "--absolute-git-dir"], cwd=ROOT, check=True,
                capture_output=True, text=True).stdout.strip()
            with mock.patch.dict(os.environ, {"GIT_DIR": git_directory}):
                CHECKER["validate_case"](deepcopy(self.baseline), root)
                for relative in ("scripts/proofs/run-native-assurance.py",
                                 "runtime/tests/confidential_token.rs",
                                 "scripts/proofs/replay-confidential-token-funded-public.py"):
                    with self.subTest(path=relative):
                        original = (root / relative).read_bytes()
                        (root / relative).write_bytes(original + b"\n")
                        with self.assertRaisesRegex(
                                CHECKER["CaseError"], f"^stale_file:{re.escape(relative)}$"):
                            CHECKER["validate_case"](deepcopy(self.baseline), root)
                        (root / relative).write_bytes(original)

    def test_rejects_a_current_pin_in_the_record(self) -> None:
        self.validate(deepcopy(self.baseline))
        for field in ("currentNativeAssuranceRunnerSha256", "currentNativeTestDriverSha256",
                      "currentFundedObserverAdapterSha256"):
            with self.subTest(field=field):
                case = deepcopy(self.baseline)
                case["sameHeadReplay"][field] = "0" * 64
                self.rejected(case, "^same_head_replay_shape_mismatch$")

    def test_historical_guard_repair_and_live_source_have_separate_pins(self) -> None:
        relative = "proofs/ConfidentialTokenMintGuardCompleteness.lean"
        proof = self.baseline["processorProofReplay"]
        historical = CHECKER["git_blob_sha"](
            str(ROOT), proof["executionCommit"], relative)
        current = hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()
        self.assertEqual(historical, CHECKER["HISTORICAL_GUARD_REPAIR_SHA256"])
        self.assertEqual(current, CHECKER["CURRENT_FILE_SHA256"][relative])
        self.assertNotEqual(historical, current)

    def test_rejects_changed_live_guard_repair_source(self) -> None:
        relative = "proofs/ConfidentialTokenMintGuardCompleteness.lean"
        with mock.patch.dict(CHECKER["CURRENT_FILE_SHA256"], {relative: "0" * 64}):
            self.rejected(deepcopy(self.baseline), f"stale_file:{relative}")

    def test_live_processor_replay_is_pinned_separately_from_basis(self) -> None:
        relative = "scripts/proofs/replay-confidential-token-mint.sh"
        current = hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()
        self.assertEqual(current, CHECKER["CURRENT_FILE_SHA256"][relative])
        self.assertNotEqual(current, self.baseline["files"][relative])
        with mock.patch.dict(CHECKER["CURRENT_FILE_SHA256"], {relative: "0" * 64}):
            self.rejected(deepcopy(self.baseline), f"stale_file:{relative}")

    def test_rejects_changed_comparison_and_processor_inputs(self) -> None:
        for relative in ("scripts/proofs/mint-source-closure.sh",
                         "scripts/proofs/ConfidentialTokenRewriteChecks.lean",
                         "proofs/ConfidentialTokenMintProcessorComparison.lean",
                         "proofs/ConfidentialTokenMintProcessorReuse.lean",
                         "proofs/ConfidentialTokenMintProcessorChecks.lean",
                         "proofs/BoundedScalarsProcessorReuse.lean",
                         "examples/BoundedScalars.lean",
                         "Noctium/Backend/RangeDedup.lean",
                         "Noctium/Verification/RangeDedup.lean",
                         "Noctium/Verification/BoundedScalarsRelation.lean",
                         "scripts/proofs/ConfidentialTokenMintProcessorAgreement.lean",
                         "proofs/ConfidentialTokenMintProcessorCases.lean",
                         "proofs/ConfidentialTokenClaimProcessor.lean",
                         "scripts/proofs/ConfidentialTokenMintLinkedAgreement.lean",
                         "proofs/ConfidentialTokenMintNativeObservers.lean",
                         "scripts/proofs/ConfidentialTokenMintLinkedObservers.lean",
                         "scripts/proofs/ConfidentialTokenMintLinkedSuccessor.lean",
                         "proofs/ConfidentialTokenMintSuccessor.lean",
                         "scripts/proofs/ConfidentialTokenMintSuccessor.lean",
                         "scripts/proofs/check-owner-mint-fields.py",
                         "runtime/src/assembly.rs",
                         "runtime/src/assembly/mint_parent_replay.rs",
                         "runtime/src/composition_wire.rs",
                         "proofs/ConfidentialTokenMintComposition.lean",
                         "scripts/proofs/MintParentReplay.lean",
                         "scripts/proofs/test-mint-parent-replay.py",
                         "scripts/proofs/replay-mint-caller-native.sh",
                         "proofs/ConfidentialTokenMintFreshSupply.lean",
                         "proofs/ConfidentialTokenMintFailureFrame.lean",
                         "scripts/proofs/ConfidentialTokenMintFreshSupply.lean",
                         "scripts/proofs/native/harness.patch",
                         "scripts/proofs/native/linked.rs",
                         "scripts/proofs/native/funded_fields.rs",
                         "proofs/ConfidentialTokenClaimBinding.lean",
                         "proofs/ConfidentialTokenClaimObservation.lean",
                         "proofs/ConfidentialTokenReviewedSettlement.lean",
                         "scripts/proofs/native/receipts.rs",
                         "scripts/proofs/native/settled_release.rs",
                         "scripts/proofs/native/dust_projection.rs",
                         "scripts/proofs/replay-confidential-token-mint-case.py",
                         "runtime/examples/mint_processor_oracle.rs",
                         "scripts/proofs/ConfidentialTokenMintReplay.lean",
                         "proofs/ConfidentialTokenMintComparison.lean",
                         "proofs/ConfidentialTokenMintRustImpactCompleteness.lean",
                         "proofs/ConfidentialTokenMintProcessorReplay.lean",
                         "proofs/ConfidentialTokenMintByteBits.lean",
                         "proofs/ConfidentialTokenMintRustBits.lean",
                         "proofs/ConfidentialTokenMintOracleStep.lean",
                         "proofs/ConfidentialTokenMintJubjubConversion.lean",
                         "proofs/ConfidentialTokenMintRustScalar.lean",
                         "proofs/ConfidentialTokenMintVMValues.lean",
                         "proofs/ConfidentialTokenMintVMReverse.lean",
                         "proofs/ConfidentialTokenMintProcessorStatement.lean",
                         "proofs/ConfidentialTokenMintRustPoint.lean",
                         "proofs/ConfidentialTokenMintRustWrites.lean",
                         "proofs/ConfidentialTokenMintTaggedMemory.lean",
                         "proofs/ConfidentialTokenMintRelation.lean",
                         "proofs/ConfidentialTokenMintWireStep.lean",
                         "proofs/ConfidentialTokenMintDecoderSSA.lean",
                         "proofs/ConfidentialTokenMintDecoderWidths.lean",
                         "proofs/ConfidentialTokenMintRustDigest.lean",
                         "proofs/ConfidentialTokenMintBitProcessor.lean",
                         "proofs/ConfidentialTokenMintInputCursors.lean",
                         "proofs/ConfidentialTokenMintPartialImpact.lean",
                         "proofs/ConfidentialTokenMintCompilerImpact.lean",
                         "scripts/proofs/native/history.rs",
                         "scripts/proofs/replay-mint-processor-histories.sh",
                         "scripts/proofs/replay-confidential-token-funded-public.py"):
            with self.subTest(path=relative), mock.patch.dict(
                    CHECKER["CURRENT_FILE_SHA256"], {relative: "0" * 64}):
                self.rejected(deepcopy(self.baseline), f"stale_file:{relative}")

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

    def test_full_runner_checks_live_public_result_with_distinct_ledger_pins(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            fake = FakeReplayCommands(root)
            evidence = run_fake_replay(root, fake, full=True)
            self.assertEqual(evidence["status"], "passed")
            self.assertEqual(evidence["fundedObserver"], {
                "status": "passed", "sameHeadResultSupplied": True,
            })
            funded = evidence["runs"]["fundedObserver"]
            self.assertEqual(funded["exitCode"], 0)
            self.assertEqual(funded["stdoutMarkers"]["receiptCount"], 4)
            self.assertTrue(funded["stdoutMarkers"]["mintStateLinkedToToken"])
            self.assertNotIn("receipts", funded["stdoutMarkers"])
            report = evidence["fundedPublicReport"]
            self.assertEqual(set(report), {
                "schemaVersion", "compilerRevision", "genesis", "profile",
                "runtimeCodeHash", "metadataFingerprintSha256", "operations",
                "deployments", "receipts", "canonicalReportSha256",
            })
            unsigned_report = {key: value for key, value in report.items()
                               if key != "canonicalReportSha256"}
            digest = hashlib.sha256(json.dumps(
                unsigned_report, sort_keys=True, separators=(",", ":"),
                ensure_ascii=False).encode("utf-8")).hexdigest()
            self.assertEqual(report["canonicalReportSha256"], digest)
            self.assertEqual(report["canonicalReportSha256"],
                             funded["stdoutMarkers"]["canonicalReportSha256"])
            self.assertEqual(len(report["receipts"]), 4)
            self.assertTrue(all("private" not in key.lower()
                                for receipt in report["receipts"].values()
                                for key in receipt))
            self.assertEqual(len(set(fake.ledger_parameter_hashes)), 4)
            assert_scratch_empty(self, root)

    def test_full_runner_rejects_fabricated_or_unlinked_funded_markers(self) -> None:
        failures = {
            "schema_bool": "funded_public_schema_mismatch",
            "schema_float": "funded_public_schema_mismatch",
            "wrong_digest": "funded_public_canonical_digest_mismatch",
            "wrong_revision": "funded_public_revision_mismatch",
            "wrong_compiler": "funded_public_operation_identity_mismatch:0",
            "k_float": r"operation\[2\].k",
            "spec_version_float": "receipt.deployToken.chain.specVersion",
            "transaction_version_float": "receipt.deployToken.chain.transactionVersion",
            "stale_circuit": "funded_public_mint_does_not_match_fresh_artifacts",
            "stale_impact": "funded_public_mint_does_not_match_fresh_artifacts",
            "stale_profile": "funded_public_operation_identity_mismatch",
            "duplicate_transaction": "funded_public_receipt_transactionId_not_distinct",
            "broken_mint_state": "funded_public_mint_state_not_linked_to_token",
            "malformed_ledger_parameter": "funded_public_digest_malformed:receipt.deployToken.ledgerParametersSha256",
            "missing_marker": "funded_public_marker_missing_or_ambiguous",
            "duplicate_marker": "funded_public_marker_missing_or_ambiguous",
        }
        for mode, reason in failures.items():
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                with self.assertRaisesRegex(RUNNER["ReplayError"], reason):
                    run_fake_replay(root, FakeReplayCommands(root, funded_mode=mode), full=True)
                assert_scratch_empty(self, root)

    def test_full_runner_rejects_rehashed_deployment_substitutions(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            fake = FakeReplayCommands(root)
            artifacts = root / "artifacts"
            artifacts.mkdir()
            for name, data in fake.artifact_bytes.items():
                (artifacts / name).write_bytes(data)
            fake.artifacts_path = artifacts
            marker = RUNNER["FUNDED_MARKER"]
            report = json.loads(fake.funded_marker().removeprefix(marker))
            validate = RUNNER["validate_funded_public"]
            for label, changed in altered_deployments(report):
                reason = ("funded_public_deployment_" if "deployments" in changed
                          else "funded_public_schema_mismatch")
                with self.subTest(label=label), self.assertRaisesRegex(RUNNER["ReplayError"], reason):
                    validate(marker + RUNNER["canonical_json"](changed), fake.revision,
                             COMPILER, artifacts, fake.checker_pins, fake.artifact_pins, root)

    def test_full_checker_rejects_rehashed_deployment_substitutions(self) -> None:
        evidence = make_checker_full_evidence()
        markers = evidence["runs"]["fundedObserver"]["stdoutMarkers"]
        for label, changed in altered_deployments(evidence["fundedPublicReport"]):
            reason = ("funded_public_report_deployment_" if "deployments" in changed
                      else "funded_public_report_fields_mismatch")
            with self.subTest(label=label), self.assertRaisesRegex(CHECKER["CaseError"], reason):
                CHECKER["validate_funded_public_report"](
                    changed, evidence["revision"], COMPILER, evidence["freshArtifactSha256"],
                    dict(markers, canonicalReportSha256=changed["canonicalReportSha256"]))

    def test_full_runner_requires_funded_child_exit_zero(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with self.assertRaisesRegex(RUNNER["ReplayError"], "command_failed") as caught:
                run_fake_replay(root, FakeReplayCommands(root, funded_mode="command_failure"),
                                full=True)
            self.assertEqual(caught.exception.exit_code, 7)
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

    def test_full_checker_requires_live_receipt_and_mint_link_summary(self) -> None:
        evidence = make_checker_full_evidence()
        revision = evidence["revision"]
        report = evidence["fundedPublicReport"]
        mint = evidence["runs"]["fundedObserver"]["stdoutMarkers"]["mintOperation"]

        def clean_snapshot(command, **kwargs):
            if command[:3] == ["git", "rev-parse", "--verify"]:
                return subprocess.CompletedProcess(command, 0, revision + "\n", "")
            if command[:2] == ["git", "status"]:
                return subprocess.CompletedProcess(command, 0, "", "")
            if command[:2] == ["git", "ls-tree"]:
                return subprocess.CompletedProcess(command, 0, SOURCE_LISTING, b"")
            raise AssertionError(command)

        with mock.patch.object(CHECKER["subprocess"], "run", side_effect=clean_snapshot):
            result = CHECKER["validate_full_replay_evidence"](evidence, ROOT)
        self.assertEqual(result["status"], "passed")
        self.assertEqual(result["receiptCount"], 4)
        self.assertEqual(result["mintOperation"], mint)
        self.assertEqual(result["fundedPublicReport"], report)
        report_without_digest = {key: value for key, value in report.items()
                                 if key != "canonicalReportSha256"}
        recomputed = hashlib.sha256(json.dumps(
            report_without_digest, sort_keys=True, separators=(",", ":"),
            ensure_ascii=False).encode("utf-8")).hexdigest()
        self.assertEqual(result["fundedPublicReport"]["canonicalReportSha256"],
                         recomputed)

        altered = deepcopy(evidence)
        altered["fundedPublicReport"]["runtimeCodeHash"] = "f" * 64
        with mock.patch.object(CHECKER["subprocess"], "run", side_effect=clean_snapshot):
            with self.assertRaisesRegex(
                    CHECKER["CaseError"],
                    "funded_public_report_canonical_digest_mismatch"):
                CHECKER["validate_full_replay_evidence"](altered, ROOT)

        evidence["runs"]["fundedObserver"]["stdoutMarkers"]["mintOperation"][
            "circuitSha256"] = "c" * 64
        with mock.patch.object(CHECKER["subprocess"], "run", side_effect=clean_snapshot):
            with self.assertRaisesRegex(CHECKER["CaseError"],
                                        "funded_public_report_summary_mismatch"):
                CHECKER["validate_full_replay_evidence"](evidence, ROOT)

    def test_full_checker_requires_exact_integer_chain_versions(self) -> None:
        evidence = make_checker_full_evidence()
        revision = evidence["revision"]
        report = evidence["fundedPublicReport"]
        report["receipts"]["deployToken"]["chain"]["specVersion"] = 3_000_000.0
        unsigned = {key: value for key, value in report.items()
                    if key != "canonicalReportSha256"}
        report["canonicalReportSha256"] = hashlib.sha256(json.dumps(
            unsigned, sort_keys=True, separators=(",", ":"),
            ensure_ascii=False).encode("utf-8")).hexdigest()
        evidence["runs"]["fundedObserver"]["stdoutMarkers"][
            "canonicalReportSha256"] = report["canonicalReportSha256"]

        def clean_snapshot(command, **kwargs):
            if command[:3] == ["git", "rev-parse", "--verify"]:
                return subprocess.CompletedProcess(command, 0, revision + "\n", "")
            if command[:2] == ["git", "status"]:
                return subprocess.CompletedProcess(command, 0, "", "")
            if command[:2] == ["git", "ls-tree"]:
                return subprocess.CompletedProcess(command, 0, SOURCE_LISTING, b"")
            raise AssertionError(command)

        with mock.patch.object(CHECKER["subprocess"], "run", side_effect=clean_snapshot):
            with self.assertRaisesRegex(
                    CHECKER["CaseError"],
                    "funded_public_report_integer_malformed:receipt.deployToken.chain.specVersion"):
                CHECKER["validate_full_replay_evidence"](evidence, ROOT)

    def test_full_checker_rejects_float_or_boolean_status_numbers(self) -> None:
        # Reuse the complete passing fixture from the companion test.
        evidence = make_checker_full_evidence()
        revision = evidence["revision"]

        def clean_snapshot(command, **kwargs):
            if command[:3] == ["git", "rev-parse", "--verify"]:
                return subprocess.CompletedProcess(command, 0, revision + "\n", "")
            if command[:2] == ["git", "status"]:
                return subprocess.CompletedProcess(command, 0, "", "")
            if command[:2] == ["git", "ls-tree"]:
                return subprocess.CompletedProcess(command, 0, SOURCE_LISTING, b"")
            raise AssertionError(command)

        injections = [
            (lambda item: item.__setitem__("schemaVersion", True),
             "same_head_nonfunded_evidence_incomplete"),
            (lambda item: item.__setitem__("schemaVersion", 1.0),
             "same_head_nonfunded_evidence_incomplete"),
            (lambda item: item["runs"]["processorProof"].__setitem__("exitCode", False),
             "same_head_run_failed:processorProof"),
            (lambda item: item["runs"]["processorProof"].__setitem__("exitCode", 0.0),
             "same_head_run_failed:processorProof"),
            (lambda item: item["runs"]["fundedObserver"].__setitem__("exitCode", 0.0),
             "funded_observer_command_failed"),
            (lambda item: item["runs"]["fundedObserver"]["stdoutMarkers"].__setitem__(
                "receiptCount", 4.0), "funded_observer_receipt_summary_mismatch"),
            (lambda item: item["runs"]["fundedObserver"]["stdoutMarkers"].__setitem__(
                "distinctTransactionIds", 4.0),
             "funded_observer_receipt_identity_not_distinct"),
            (lambda item: item["runs"]["fundedObserver"]["stdoutMarkers"][
                "mintOperation"].__setitem__("k", 15.0),
             "funded_observer_mint_artifact_link_mismatch"),
        ]
        for mutate, reason in injections:
            candidate = deepcopy(evidence)
            mutate(candidate)
            with self.subTest(reason=reason), mock.patch.object(
                    CHECKER["subprocess"], "run", side_effect=clean_snapshot):
                with self.assertRaisesRegex(CHECKER["CaseError"], reason):
                    CHECKER["validate_full_replay_evidence"](candidate, ROOT)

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

    def test_runner_serializes_canonical_child_evidence(self) -> None:
        namespace = RUNNER["main"].__globals__
        evidence = make_checker_full_evidence()
        checker = {
            "MINT_CHECKER_PINS": CHECKER["MINT_CHECKER_PINS"],
            "ARTIFACT_SHA256": CHECKER["ARTIFACT_SHA256"],
            "ARTIFACT_EXPECTED_REJECTIONS": CHECKER["ARTIFACT_EXPECTED_REJECTIONS"],
        }
        fake_runpy = type("FakeRunpy", (), {
            "run_path": staticmethod(lambda _path: checker),
        })
        with mock.patch.dict(namespace, {
            "runpy": fake_runpy,
            "replay": lambda *_args, **_kwargs: evidence,
        }):
            with redirect_stdout(StringIO()) as output:
                self.assertEqual(RUNNER["main"]([]), 0)
        emitted = CHECKER["child_runner_evidence"](output.getvalue())
        self.assertEqual(emitted, evidence)
        self.assertEqual(emitted["fundedPublicReport"], evidence["fundedPublicReport"])

    def test_checker_full_mode_launches_child_and_requires_zero_exit(self) -> None:
        namespace = CHECKER["main"].__globals__
        full_calls = []
        valid_evidence = make_checker_full_evidence()
        public_result = {
            "status": "passed",
            "revision": valid_evidence["revision"],
            "fundedPublicReport": valid_evidence["fundedPublicReport"],
        }

        def fake_validate_full(evidence, root):
            self.assertEqual(evidence["status"], "passed")
            return public_result

        class ChildProcess:
            def __init__(self, returncode, stdout):
                self.returncode = returncode
                self.stdout = stdout

        def successful_child(command, **kwargs):
            full_calls.append(command)
            return ChildProcess(0, json.dumps({"status": "passed", "revision": "a" * 40},
                                              sort_keys=True, separators=(",", ":")))

        fake_process_module = type("FakeSubprocess", (), {"run": staticmethod(successful_child)})
        with mock.patch.dict(namespace, {
            "load_report": lambda _path: {},
            "validate_case": lambda *_args: {"status": "pending_exact_head_replay"},
            "validate_full_replay_evidence": fake_validate_full,
            "subprocess": fake_process_module,
            "ROOT": Path("/tmp/fake-root"),
        }):
            with redirect_stdout(StringIO()) as output:
                self.assertEqual(CHECKER["main"](["--full"]), 0)
            emitted = json.loads(output.getvalue())
            self.assertEqual(emitted["status"], "passed")
            self.assertEqual(emitted["fundedPublicReport"],
                             valid_evidence["fundedPublicReport"])
        self.assertEqual(full_calls[0][-1], "--full")

        def failed_child(command, **kwargs):
            full_calls.append(command)
            rejection = {
                "status": "rejected", "step": "fundedObserver",
                "reason": "funded_public_ledger_parameters_mismatch", "exitCode": None,
            }
            return ChildProcess(17, RUNNER["canonical_json"](rejection))

        fake_process_module = type("FakeSubprocess", (), {"run": staticmethod(failed_child)})
        with mock.patch.dict(namespace, {
            "load_report": lambda _path: {},
            "validate_case": lambda *_args: {"status": "pending_exact_head_replay"},
            "validate_full_replay_evidence": lambda *_args: self.fail(
                "failed child output was validated"),
            "subprocess": fake_process_module,
            "ROOT": Path("/tmp/fake-root"),
        }):
            with redirect_stdout(StringIO()) as output:
                self.assertEqual(CHECKER["main"](["--full"]), 1)
            result = json.loads(output.getvalue())
            self.assertEqual(result["exitCode"], 17)
            self.assertEqual(result["status"], "rejected")
            self.assertEqual(result["childStep"], "fundedObserver")
            self.assertEqual(result["childReason"], "funded_public_ledger_parameters_mismatch")
            self.assertNotIn("receipts", result)

    def test_child_failure_propagation_rejects_unbounded_details(self) -> None:
        error = {
            "status": "rejected", "step": "fundedObserver",
            "reason": "funded_public_ledger_parameters_mismatch", "exitCode": None,
        }
        safe = RUNNER["canonical_json"](error)
        self.assertEqual(CHECKER["child_runner_failure"](safe), {
            "step": "fundedObserver",
            "reason": "funded_public_ledger_parameters_mismatch",
            "exitCode": None,
        })

        with_public_payload = dict(error, receipts={"privateOwnerFrame": "hidden"})
        self.assertIsNone(CHECKER["child_runner_failure"](
            RUNNER["canonical_json"](with_public_payload)))
        with_path = dict(error, reason="could_not_read_/Users/private/srs")
        self.assertIsNone(CHECKER["child_runner_failure"](
            RUNNER["canonical_json"](with_path)))


class MintAssuranceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reporter = runpy.run_path(str(ROOT / "scripts/proofs/report-confidential-token-mint.py"))

    def setUp(self):
        self.revision = "a" * 40
        self.evidence = make_checker_full_evidence(self.revision)
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name) / "report"

        def clean(command, **_kwargs):
            if command[:2] == ["git", "rev-parse"]:
                return subprocess.CompletedProcess(command, 0, self.revision + "\n", "")
            if command[:2] == ["git", "status"]:
                return subprocess.CompletedProcess(command, 0, "", "")
            if command[:2] == ["git", "ls-tree"]:
                return subprocess.CompletedProcess(command, 0, SOURCE_LISTING, b"")
            raise AssertionError(command)

        patch = mock.patch.object(subprocess, "run", side_effect=clean)
        patch.start()
        self.addCleanup(patch.stop)

    def publish(self):
        report = self.reporter["build"](self.evidence)
        pin = self.reporter["publish"](self.directory, report)
        return report, pin

    def test_pinned_public_report_round_trip(self):
        report, pin = self.publish()
        self.assertEqual(self.reporter["review"](self.directory, pin), report)
        self.assertEqual(report["revision"], self.revision)
        self.assertEqual(report["operation"], CHECKER["OPERATION"])
        self.assertEqual(report["source"]["sha256"],
                         CHECKER["CURRENT_FILE_SHA256"][CHECKER["SOURCE_POLICY"]["sourceFile"]])
        self.assertFalse(report["releaseApproved"])
        self.assertEqual(len(report["openGates"]), 5)
        with self.assertRaisesRegex(ValueError, "already exists"):
            self.reporter["publish"](self.directory, report)
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            self.reporter["review"](self.directory, "0" * 64)
        md = self.directory / self.reporter["MD_FILE"]
        self.assertIn(self.evidence["fundedPublicReport"]["canonicalReportSha256"], md.read_text())
        md.write_text("Release approved")
        with self.assertRaisesRegex(ValueError, "differs"):
            self.reporter["review"](self.directory, pin)

    def test_rehashed_claims_and_removed_gaps_rejected(self):
        report, _ = self.publish()
        for key, value in (("releaseApproved", True), ("openGates", {}),
                           ("revision", "b" * 40), ("operation", "Other.mint"),
                           ("claims", {"compiler": "unconditional"})):
            with self.subTest(key=key):
                data = self.reporter["encode"]({**report, key: value})
                (self.directory / self.reporter["JSON_FILE"]).write_bytes(data)
                with self.assertRaisesRegex(ValueError, "differs"):
                    self.reporter["review"](self.directory, hashlib.sha256(data).hexdigest())

    def test_incomplete_or_crossed_replay_rejected(self):
        self.reporter["build"](self.evidence)
        for field, reason in (
            ("revision", "same_head_revision_changed_after_replay"),
            ("fundedObserver", "full_replay_funded_observer_not_passed"),
            ("freshArtifactSha256", "same_head_fresh_artifact_bytes_mismatch"),
            ("fundedPublicReport", "funded_public_report_fields_mismatch"),
        ):
            changed = deepcopy(self.evidence)
            changed[field] = "b" * 40 if field == "revision" else {}
            with self.subTest(field=field), self.assertRaisesRegex(
                    self.reporter["CHECK"]["CaseError"], f"^{reason}$"):
                self.reporter["build"](changed)

    def test_cli_reviews_without_launching_a_second_replay(self):
        replay = mock.Mock(return_value=self.evidence)
        def invoke(*options):
            output = StringIO()
            with mock.patch("sys.argv", ["report", *options, str(self.directory)]), redirect_stdout(output):
                status = self.reporter["main"]()
            return status, json.loads(output.getvalue())

        with mock.patch.dict(self.reporter["CHECK"], {"validate_case": lambda *_: None}), \
             mock.patch.object(runpy, "run_path", return_value={"replay": replay}) as launch:
            status, generated = invoke("--full")
            self.assertEqual(status, 0, generated)
            self.assertEqual(generated["status"], "generated")
            status, reviewed = invoke("--verify-sha256", generated["sha256"])
            self.assertEqual(status, 0, reviewed)
            self.assertEqual(reviewed, {**generated, "status": "reviewed"})
            self.assertEqual(invoke("--full")[0], 1)
            launch.assert_called_once()
            replay.assert_called_once_with(full=True)


if __name__ == "__main__":
    unittest.main()
