#!/usr/bin/env python3
"""Validate retained native workload counts and pinned fixtures.

The checker compares recorded workloads with the circuits and receipts in this checkout.
"""
from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import re
import runpy
import sys
from typing import Any

FOUNDATION = runpy.run_path(str(Path(__file__).resolve().with_name("check-foundation-opcode-matrix.py")))
ROOT = FOUNDATION["ROOT"]
PINS = runpy.run_path(str(ROOT / "scripts/record_pins.py"))
MATRIX_PATH = FOUNDATION["MATRIX_PATH"]
PROFILE_PATH = FOUNDATION["PROFILE_PATH"]
PROFILE_SHA256 = FOUNDATION["PROFILE_SHA256"]
require = FOUNDATION["require"]
digest = FOUNDATION["digest"]
CURRENT = FOUNDATION["CURRENT"]
strict_json = FOUNDATION["strict_json"]
strict_object = FOUNDATION["strict_json_object"]
pinned_json = FOUNDATION["load_pinned"]
target_identity = FOUNDATION["target_identity"]
matrix_target = FOUNDATION["validate_matrix_target"]
instruction_rows = FOUNDATION["matrix_opcode_rows"]
INSTRUCTION_COUNT = 51
VALUE_TYPE_COUNT = 16
ENTITY_COUNT = INSTRUCTION_COUNT + VALUE_TYPE_COUNT
STAGES = ("keygen", "checker", "proof", "ledger")


def compatibility_reference(path: Path) -> str:
    return (Path("..") / ".." / path.relative_to(ROOT)).as_posix()


CLAIM_PATH = "../../tests/private-claim-current.json"
WORKLOAD = FOUNDATION["WORKLOAD"]
CLAIM_HOSTS = WORKLOAD["CURRENT"]
CLAIM_CIRCUIT = "../../runtime/tests/fixtures/issue65/PrivateClaim.claim.zkir"
RAW_BOOL = "../../tests/zkir321/boolean-deserialization-contract.zkir"
RAW_CASES = "../../tests/zkir321/boolean-cases.json"
RAW_JUBJUB = "../../tests/zkir321/jubjub-intermediate.zkir"
PROFILES = "../../runtime/tests/profiles.rs"
SMOKE = "../../runtime/tests/native_proof_smoke.rs"
COPY_FIXTURE_DIR = compatibility_reference(ROOT / "runtime/tests/fixtures/native-copy/321") + "/"
COPY_TEST = compatibility_reference(ROOT / "runtime/tests/native_copy.rs")
COPY_CARGO_TOML = compatibility_reference(ROOT / "runtime/Cargo.toml")
COPY_CARGO_LOCK = compatibility_reference(ROOT / "runtime/Cargo.lock")
HELPER_EVENT_ID = "E-NATIVE321-HELPER-EVENTS"
HELPER_EVENT_OBLIGATION = "ZKIR-LEDGER-EVENTS"
HELPER_EVENT_RECEIPT = compatibility_reference(ROOT / "tests/standard-helper-event-localnet-evidence.json")
HELPER_EVENT_RECEIPT_SHA256 = PINS["pins_of"]("live-receipts")["standard-helper-event-localnet-evidence"]
EVIDENCE_STAGES = {
    HELPER_EVENT_ID: {"keygen": True, "checker": True, "proof": True, "ledger": True},
    "E-NOCTIUM321-COPY": {"keygen": False, "checker": True, "proof": False, "ledger": False},
    "E-NATIVE4-CLAIM": {"keygen": True, "checker": True, "proof": True, "ledger": True},
    "E-RAW4-BOOL": {"keygen": False, "checker": True, "proof": False, "ledger": False},
    "E-RAW4-JUBJUB": {"keygen": True, "checker": True, "proof": True, "ledger": False},
    "E-LOCAL-SOURCE": {"keygen": False, "checker": False, "proof": False, "ledger": False},
    "E-UPSTREAM-TEST-DEFINITIONS": {"keygen": False, "checker": False, "proof": False, "ledger": False},
}


def evidence_file(root: Path, relative: str, expected_sha: str, subject: str) -> bytes:
    contents = compatibility_file_path(root, relative, subject).read_bytes()
    require(digest(contents) == expected_sha, f"{subject}_digest_mismatch")
    return contents


def compatibility_file_path(root: Path, relative: str, subject: str,
                            citation: bool = False) -> Path:
    unresolved = root / "docs/compatibility" / relative
    prefix = "evidence_citation" if citation else "evidence_file"
    require(not unresolved.is_symlink(), f"{prefix}_symlink: {subject}")
    path = unresolved.resolve()
    try:
        path.relative_to(root.resolve())
    except ValueError as error:
        raise ValueError(f"evidence_path_escapes_repository: {subject}") from error
    missing_code = "evidence_citation_unresolved" if citation else "evidence_file_missing"
    require(path.is_file() and not path.is_symlink(), f"{missing_code}: {subject}")
    return path


def fixture_opcode_counts(zkir: dict[str, Any], subject: str) -> Counter[str]:
    instructions = zkir.get("instructions")
    require(isinstance(instructions, list), f"{subject}_fixture_instructions_missing")
    result: Counter[str] = Counter()
    for instruction in instructions:
        require(isinstance(instruction, dict) and isinstance(instruction.get("op"), str),
                f"{subject}_fixture_instruction_malformed")
        result[instruction["op"]] += 1
    return result


def validate_profile(profile: dict[str, Any], matrix: dict[str, Any]) -> dict[str, Any]:
    identity = target_identity(profile)
    matrix_target(matrix)
    return {**identity, "zkirRevision": CURRENT.zkir_commit, "profileSha256": identity["sha256"]}


def validate_citations(matrix: dict[str, Any], root: Path) -> dict[str, list[str]]:
    instruction_rows(matrix)
    registry = matrix.get("evidenceRegister")
    require(isinstance(registry, dict), "evidence_registry_missing")
    require(registry.keys() == EVIDENCE_STAGES.keys(), "evidence_registry_id_set_mismatch")
    source_ids = matrix.get("sources")
    require(isinstance(source_ids, dict), "matrix_sources_missing")
    uses: dict[str, list[str]] = {evidence_id: [] for evidence_id in registry}

    for evidence_id, record in registry.items():
        require(isinstance(record, dict), f"evidence_record_malformed: {evidence_id}")
        refs = record.get("refs", [])
        sources = record.get("sources", [])
        require(isinstance(refs, list) and all(isinstance(ref, str) and ref for ref in refs),
                f"evidence_refs_malformed: {evidence_id}")
        require(isinstance(sources, list) and all(isinstance(source, str) for source in sources),
                f"evidence_sources_malformed: {evidence_id}")
        require(refs or sources, f"evidence_citations_missing: {evidence_id}")
        require(len(set(refs)) == len(refs), f"duplicate_evidence_citation: {evidence_id}")
        require(all(source in source_ids for source in sources),
                f"unresolved_evidence_source: {evidence_id}")
        for ref in refs:
            compatibility_file_path(root, ref, f"{evidence_id}:{ref}", citation=True)
        flags = EVIDENCE_STAGES[evidence_id]
        if evidence_id in ("E-LOCAL-SOURCE", "E-UPSTREAM-TEST-DEFINITIONS"):
            require(record.get("kind") in ("source-and-test-definition-inspection-only", "source-inspection-only"),
                    f"source_evidence_promoted: {evidence_id}")
            require(not any(stage in record for stage in STAGES),
                    f"source_evidence_has_workload_stage: {evidence_id}")
        else:
            require(record.get("kind") in (
                "executed-workload", "executed-raw-fixture", "executed-native-checker-test"),
                f"execution_evidence_kind_invalid: {evidence_id}")
            require(record.get("zkirPin") == CURRENT.zkir_commit,
                    f"execution_evidence_revision_invalid: {evidence_id}")
            for stage in STAGES:
                require(type(record.get(stage)) is bool and record[stage] == flags[stage],
                        f"evidence_stage_mismatch: {evidence_id}.{stage}")

    entries = matrix.get("entries")
    require(isinstance(entries, list), "matrix_entries_missing")
    seen_rows: set[str] = set()
    for entry in entries:
        require(isinstance(entry, dict), "matrix_entry_malformed")
        row_id = entry.get("id")
        require(isinstance(row_id, str) and row_id not in seen_rows,
                f"duplicate_or_invalid_matrix_row_id: {row_id}")
        seen_rows.add(row_id)
        kind = entry.get("kind")
        require(kind in ("instruction", "value-type"), f"matrix_entry_kind_invalid: {row_id}")
        safe_support = entry.get("safeLeanSourceSupport")
        require(isinstance(safe_support, dict) and safe_support.get("fullyVerified") is False,
                f"unsupported_source_qualification: {row_id}")

        evidence = entry.get("evidence")
        require(isinstance(evidence, dict), f"matrix_row_evidence_missing: {row_id}")
        evidence_ids = evidence.get("ids")
        if kind == "value-type":
            require(isinstance(evidence_ids, list)
                    and all(isinstance(evidence_id, str) for evidence_id in evidence_ids),
                    f"matrix_row_evidence_ids_malformed: {row_id}")
            require(len(set(evidence_ids)) == len(evidence_ids),
                    f"duplicate_matrix_evidence_link: {row_id}")
        expected_flags = {stage: False for stage in STAGES}
        for evidence_id in evidence_ids:
            require(evidence_id in registry, f"orphan_matrix_evidence_link: {row_id}:{evidence_id}")
            require(evidence_id != HELPER_EVENT_ID, f"helper_event_source_entity_link: {row_id}")
            uses[evidence_id].append(row_id)
            if registry[evidence_id].get("zkirPin") == CURRENT.zkir_commit:
                for stage in STAGES:
                    expected_flags[stage] |= EVIDENCE_STAGES[evidence_id][stage]
        for stage in STAGES:
            key = stage + "WorkloadObserved"
            if kind == "value-type":
                require(type(evidence.get(key)) is bool,
                        f"matrix_row_stage_malformed: {row_id}.{stage}")
            require(evidence[key] == expected_flags[stage], f"matrix_row_stage_mismatch: {row_id}.{stage}")
        complete_key = "completeOverloadQualification" if kind == "instruction" else "completeTypeQualification"
        require(evidence.get(complete_key) is False,
                f"unsupported_complete_qualification: {row_id}")

    validate_helper_event_evidence(matrix, root)
    uses[HELPER_EVENT_ID].append(HELPER_EVENT_OBLIGATION)
    for evidence_id, rows in uses.items():
        if not rows:
            require(evidence_id == "E-UPSTREAM-TEST-DEFINITIONS",
                    f"orphan_evidence_record: {evidence_id}")
    return uses


def validate_helper_event_evidence(matrix: dict[str, Any], root: Path) -> None:
    record = matrix["evidenceRegister"][HELPER_EVENT_ID]
    require(record.get("kind") == "executed-workload"
            and record.get("scope") == (
                "The accepted active and inactive calls to a single checked ShieldedSpend helper "
                "on the pinned local development ledger.")
            and record.get("negativeEvidence") == "The native checker rejects a substituted public event tape.",
            "helper_event_scope_mismatch")
    require(set(record.get("refs", [])) == {"../development/standard-events.md", HELPER_EVENT_RECEIPT},
            "helper_event_citation_mismatch")
    contents = evidence_file(root, HELPER_EVENT_RECEIPT, HELPER_EVENT_RECEIPT_SHA256, "helper_event_receipt")
    receipt = strict_object(contents, "helper_event_receipt")
    heights = record.get("ledgerHeights")
    require(record.get("zkirPin") == receipt["artifacts"]["logHelperSpend"]["nativeZkirRevision"]
            and isinstance(heights, list) and all(type(height) is int for height in heights)
            and heights == [receipt["receipts"][name]["height"] for name in ("deployment", "active", "inactive")],
            "helper_event_receipt_scope_mismatch")

    obligations = matrix.get("nativeLedgerObligations")
    require(isinstance(obligations, list), "matrix_ledger_obligations_missing")
    event_obligations = []
    for obligation in obligations:
        require(isinstance(obligation, dict), "matrix_ledger_obligation_malformed")
        obligation_id = obligation.get("id")
        evidence_ids = obligation.get("evidenceIds")
        require(isinstance(evidence_ids, list), f"matrix_ledger_evidence_ids_malformed: {obligation_id}")
        if obligation_id == HELPER_EVENT_OBLIGATION:
            event_obligations.append(obligation)
        else:
            require(HELPER_EVENT_ID not in evidence_ids, f"helper_event_unexpected_ledger_link: {obligation_id}")
    require(len(event_obligations) == 1 and event_obligations[0]["evidenceIds"] == [HELPER_EVENT_ID],
            "helper_event_ledger_link_mismatch")
    require(event_obligations[0].get("status") == "unverified", "helper_event_ledger_qualification_promoted")


def validate_copy_evidence(matrix: dict[str, Any], root: Path, profile: dict[str, Any]) -> dict[str, Any]:
    registry = matrix["evidenceRegister"]
    record = registry["E-NOCTIUM321-COPY"]
    require(record.get("zkirPin") == CURRENT.zkir_commit
            and record.get("keygen") is False and record.get("checker") is True
            and record.get("proof") is False and record.get("ledger") is False,
            "copy_checker_scope_mismatch")
    require(isinstance(record.get("scope"), str)
            and "Checker-only" in record["scope"]
            and "does not establish key generation, proof, ledger execution" in record["scope"],
            "copy_checker_scope_overstated")
    artifacts = record.get("artifacts")
    require(isinstance(artifacts, dict) and set(artifacts) == {"zkir", "impact"},
            "copy_artifact_record_missing")
    expected_names = {"zkir": "NativeCopy.store.zkir", "impact": "NativeCopy.store.impact.json"}
    contents: dict[str, bytes] = {}
    for role, filename in expected_names.items():
        item = artifacts[role]
        expected_path = COPY_FIXTURE_DIR + filename
        require(isinstance(item, dict) and item.get("path") == expected_path
                and isinstance(item.get("sha256"), str) and len(item["sha256"]) == 64
                and all(char in "0123456789abcdef" for char in item["sha256"]),
                f"copy_artifact_pin_mismatch: {role}")
        contents[role] = evidence_file(root, expected_path, item["sha256"], f"copy_{role}")
        require(type(item.get("bytes")) is int and len(contents[role]) == item["bytes"],
                f"copy_artifact_length_mismatch: {role}")
    require(set(record.get("refs", [])) >= {
        *(COPY_FIXTURE_DIR + filename for filename in expected_names.values()),
        COPY_TEST, COPY_CARGO_TOML, COPY_CARGO_LOCK,
    }, "copy_checker_citation_mismatch")

    zkir = strict_object(contents["zkir"], "copy_zkir")
    require(zkir.get("version") == CURRENT.ir_version,
            "copy_zkir_version_mismatch")
    copy_opcode_counts = fixture_opcode_counts(zkir, "copy")
    instructions = zkir["instructions"]
    copy_count = copy_opcode_counts["copy"]
    impact = strict_object(contents["impact"], "copy_impact")
    require(impact.get("contractName") == "NativeCopy"
            and impact.get("entrypoint") == "store"
            and impact.get("nativeCircuitFile") == "NativeCopy.store.zkir",
            "copy_impact_operation_mismatch")
    require(impact.get("target") == profile.get("name")
            and impact.get("targetProfile") == profile,
            "copy_impact_profile_mismatch")
    cargo_toml = (root / "docs/compatibility" / COPY_CARGO_TOML).read_text()
    cargo_lock = (root / "docs/compatibility" / COPY_CARGO_LOCK).read_text()
    zkir_dependency = next((line for line in cargo_toml.splitlines()
                            if line.startswith("zkir = { package = \"midnight-zkir\"")), "")
    tag = f"zkir-{CURRENT.zkir}"
    locked = f"git+https://github.com/midnightntwrk/midnight-zkir?tag={tag}#{CURRENT.zkir_commit}"
    require(f'tag = "{tag}"' in zkir_dependency and f'"{locked}"' in cargo_lock,
            "copy_runtime_profile_mismatch")
    copy_test_path = root / "docs/compatibility" / COPY_TEST
    copy_test = copy_test_path.read_text()
    rejection = re.compile(r'refused\(\s*execute\(true, "8"\)\.preimage\.check\(ir\.as_ir\(\)\),'
                           r'\s*"Failed direct assertion",\s*\);')
    require("NativeCopy.store.impact.json" in copy_test
            and "NativeCopy.store.zkir" in copy_test
            and copy_test.count("for enabled in [true, false] {") == 1
            and copy_test.count("check(&result, &ir).unwrap();") == 1
            and len(rejection.findall(copy_test)) == 1,
            "copy_checker_test_scope_mismatch")
    accepted_loop = copy_test.split("for enabled in [", 1)[1].split("]", 1)[0].split(",")
    observation = {
        "fixtureInstructionCount": len(instructions),
        "copyOpcodeCount": copy_count,
        "acceptedChecks": len(accepted_loop),
        "rejectedChecks": len(rejection.findall(copy_test)),
    }
    require(record.get("checkerObservation") == observation,
            "copy_checker_observation_count_mismatch")
    copy_row = next((row for row in matrix["entries"] if row.get("id") == "ZKIR-OP-COPY"), None)
    require(isinstance(copy_row, dict)
            and copy_row.get("evidence", {}).get("ids") == ["E-NOCTIUM321-COPY"]
            and copy_row["evidence"].get("checkerWorkloadObserved") is True,
            "copy_matrix_checker_link_mismatch")
    return {
        "fixtureSha256": artifacts["zkir"]["sha256"],
        "fixtureInstructionCount": len(instructions),
        "copyOpcodeCount": copy_count,
        "acceptedChecks": observation["acceptedChecks"],
        "rejectedChecks": observation["rejectedChecks"],
        "stages": {stage: record[stage] for stage in STAGES},
    }


def validate_fixtures(matrix: dict[str, Any], root: Path = ROOT) -> dict[str, Any]:
    registry = matrix["evidenceRegister"]
    bool_record = registry["E-RAW4-BOOL"]
    jubjub_record = registry["E-RAW4-JUBJUB"]
    require(set(bool_record["refs"]) == {RAW_BOOL, RAW_CASES, PROFILES}
            and set(jubjub_record["refs"]) == {RAW_JUBJUB, PROFILES, SMOKE}, "fixture_citation_mismatch")
    boolean_bytes = evidence_file(root, RAW_BOOL,
        "2ba6b7019d33f01e6c11d0324b02f1a7323933877e4819ec24786636117b5b56", "boolean_zkir")
    jubjub_bytes = evidence_file(root, RAW_JUBJUB,
        "9e50f74f17453a6b897f39ca0ddb5b335fc87e9edb737cce28ba22bc3b154b11", "jubjub_zkir")
    case_bytes = evidence_file(root, RAW_CASES,
        "570cf6414fffa3605a74274927f5763825f1d79452ddf763e04eadd4e679bbed", "boolean_cases")
    bool_zkir = strict_object(boolean_bytes, "boolean_zkir")
    jubjub_zkir = strict_object(jubjub_bytes, "jubjub_zkir")
    for name, zkir in (("boolean", bool_zkir), ("jubjub", jubjub_zkir)):
        require(zkir.get("version") == CURRENT.ir_version,
                f"{name}_fixture_version_mismatch")

    bool_opcodes = set(fixture_opcode_counts(bool_zkir, "boolean"))
    jubjub_opcodes = set(fixture_opcode_counts(jubjub_zkir, "jubjub"))
    for name, record, opcodes in (("boolean", bool_record, bool_opcodes), ("jubjub", jubjub_record, jubjub_opcodes)):
        listed = record.get("opcodes")
        require(isinstance(listed, list) and all(isinstance(op, str) for op in listed)
                and len(set(listed)) == len(listed) and set(listed) == opcodes,
                f"{name}_fixture_opcode_coverage_mismatch")
        require(record.get("kind") == "executed-raw-fixture",
                f"{name}_fixture_evidence_kind_mismatch")
        require(record.get("zkirPin") == CURRENT.zkir_commit,
                f"{name}_fixture_evidence_revision_mismatch")
        require(record.get("keygen") is (name == "jubjub") and record.get("checker") is True,
                f"{name}_fixture_execution_evidence_missing")

    bool_cases = strict_json(case_bytes, "boolean_cases")
    require(isinstance(bool_cases, list), "boolean_cases_not_array")
    case_names: set[str] = set()
    accepted = 0
    rejected = 0
    for case in bool_cases:
        require(isinstance(case, dict) and isinstance(case.get("name"), str)
                and case.get("name") not in case_names and type(case.get("accepted")) is bool,
                "boolean_case_malformed_or_duplicate")
        case_names.add(case["name"])
        for field in ("byte", "flag"):
            value = case.get(field)
            require(isinstance(value, str) and value.isdecimal(),
                    f"boolean_case_{field}_invalid: {case['name']}")
        if case["accepted"]:
            require(isinstance(case.get("result"), str) and case["result"].isdecimal(),
                    f"boolean_case_result_missing: {case['name']}")
            accepted += 1
        else:
            rejected += 1
    require(accepted == 4 and rejected == 6, "boolean_case_count_mismatch")
    require(bool_record["proof"] is False and jubjub_record["proof"] is True
            and bool_record["ledger"] is False and jubjub_record["ledger"] is False, "fixture_scope_mismatch")
    return {"boolean": {"positiveCases": accepted, "negativeCases": rejected, "proof": False},
            "jubjub": {"proof": True, "ledger": False}}


def validate_claim(matrix: dict[str, Any], root: Path = ROOT) -> None:
    claim = matrix["evidenceRegister"]["E-NATIVE4-CLAIM"]
    require(set(claim["refs"]) == {CLAIM_PATH, CLAIM_CIRCUIT, CLAIM_HOSTS, "../development/private-claim-deployment-audit.md"},
            "claim_citation_mismatch")
    record = strict_object(evidence_file(root, CLAIM_PATH,
        PINS["claim_pins"](root)["private-claim-current"], "claim_record"), "claim_record")
    hosts = strict_object(evidence_file(root, CLAIM_HOSTS,
        WORKLOAD["pins"](root)["report"], "claim_hosts"), "claim_hosts")
    WORKLOAD["validate"](hosts, record, PINS["claim_pins"](root)["private-claim-current"])
    state = hosts["stateReplay"]
    require(hosts["deploymentSha256"] == record["deploymentSha256"]
            and state["negativeControls"] == 5 and state["replayRejected"] is True
            and state["nodeInvoked"] is False and state["stateUnchangedOnRejection"] is True
            and claim["negativeEvidence"] == (
                "Offline Rust replay rejected five changed inputs and a repeated claim against the retained "
                "spent state. No replay transaction was submitted."), "claim_rejection_mismatch")
    material = record["material"]
    circuit = strict_object(evidence_file(root, CLAIM_CIRCUIT, material["callCircuitSha256"], "claim_circuit"),
                            "claim_circuit")
    observations = record["audit"]["observations"]
    require(record["releaseApproved"] is False and record["compiledContractVerified"] is False
            and record["audit"]["sourceAndKeyDeploymentJoinChecked"] is True
            and record["audit"]["currentOperationRevisionMatched"] is True
            and claim["zkirPin"] == material["nativeSourceRevision"] == CURRENT.zkir_commit
            and circuit["version"] == CURRENT.ir_version
            and [row["event"] for row in observations] == ["Deploy", "Call"]
            and claim["ledgerHeights"] == [row["height"] for row in observations]
            and all(type(h) is int for h in claim["ledgerHeights"]), "claim_deployment_mismatch")
    counts = fixture_opcode_counts(circuit, "claim")
    require(claim["opcodeCounts"] == dict(counts) and all(type(n) is int for n in claim["opcodeCounts"].values()),
            "claim_opcode_mismatch")
    linked = {row["jsonOpcode"] for row in matrix["entries"]
              if row["kind"] == "instruction" and "E-NATIVE4-CLAIM" in row["evidence"]["ids"]}
    require(linked == set(counts), "claim_opcode_link_mismatch")
    obligations = [row for row in matrix["nativeLedgerObligations"] if "E-NATIVE4-CLAIM" in row["evidenceIds"]]
    require(len(obligations) == 3 and {row["id"] for row in obligations} ==
            {"ZKIR-LEDGER-CALLIDENTITY", "ZKIR-LEDGER-STATE", "ZKIR-LEDGER-NETWORK"}
            and all(row["status"] == "workload-observed" for row in obligations), "claim_obligation_mismatch")


def workload_counts(entries: list[dict[str, Any]]) -> dict[str, dict[str, int]]:
    result = {stage: {"instructionVariants": 0, "valueTypeVariants": 0} for stage in STAGES}
    for entry in entries:
        category = "instructionVariants" if entry["kind"] == "instruction" else "valueTypeVariants"
        for stage in STAGES:
            if entry["evidence"][stage + "WorkloadObserved"]:
                result[stage][category] += 1
    return result


def validate_matrix(matrix: dict[str, Any], root: Path = ROOT,
                    profile: dict[str, Any] | None = None) -> dict[str, Any]:
    if profile is None:
        _, profile = pinned_json(root / PROFILE_PATH.relative_to(ROOT), PROFILE_SHA256, "target_profile")
    entries = matrix.get("entries")
    require(isinstance(entries, list) and len(entries) == ENTITY_COUNT, "matrix_source_entity_row_count_mismatch")
    kinds = Counter(entry.get("kind") for entry in entries if isinstance(entry, dict))
    require(kinds == Counter({"instruction": INSTRUCTION_COUNT, "value-type": VALUE_TYPE_COUNT}),
            "matrix_instruction_or_type_count_mismatch")
    counts = matrix.get("counts")
    require(isinstance(counts, dict)
            and counts.get("sourceEntityRows") == ENTITY_COUNT
            and counts.get("instructionVariants") == INSTRUCTION_COUNT
            and counts.get("valueTypeVariants") == VALUE_TYPE_COUNT,
            "matrix_inventory_count_mismatch")
    require(counts.get("fullyQualifiedSourceEntities") == 0,
            "matrix_source_qualification_promoted")
    evidence_uses = validate_citations(matrix, root)
    computed_workloads = workload_counts(entries)
    require(counts.get("workloadEvidence") == computed_workloads,
            "matrix_workload_counts_stale")
    copy_observation = validate_copy_evidence(matrix, root, profile)
    return {
        "sourceEntityRows": len(entries),
        "instructionVariants": INSTRUCTION_COUNT,
        "valueTypeVariants": VALUE_TYPE_COUNT,
        "globalSourceOnlyNotes": [evidence_id for evidence_id, rows in evidence_uses.items() if not rows],
        "workloadEvidence": computed_workloads,
        "copyObservation": copy_observation,
    }


def build_report(root: Path = ROOT) -> dict[str, Any]:
    _, profile = pinned_json(root / PROFILE_PATH.relative_to(ROOT), PROFILE_SHA256, "target_profile")
    matrix_bytes = (root / MATRIX_PATH.relative_to(ROOT)).read_bytes()
    matrix = strict_object(matrix_bytes, "native_feature_matrix")
    require(digest(matrix_bytes) == WORKLOAD["pins"](root)["matrix"]
            and WORKLOAD["matrix_bytes"](matrix_bytes, matrix["evidenceRegister"]["E-NATIVE4-CLAIM"]["ledgerHeights"], root)
            == matrix_bytes, "claim_matrix_mismatch")
    profile_summary = validate_profile(profile, matrix)
    validate_claim(matrix, root)
    fixture_summary = validate_fixtures(matrix, root)
    matrix_summary = validate_matrix(matrix, root, profile)
    return {
        "schemaVersion": 1,
        "kind": "retained-native-workload-evidence-check",
        "status": "passed",
        "targetProfile": profile_summary,
        "matrixSha256": digest(matrix_bytes),
        "inventory": matrix_summary,
        "fixtures": fixture_summary,
        "scope": (
            "Retained native inventory and current fixture validation only. This check does not rerun "
            "keygen, checker, proof, or ledger, and does not qualify current source or full overloads."
        ),
    }


def main() -> int:
    try:
        report = build_report()
    except (OSError, ValueError) as error:
        print(f"native workload evidence: {error}", file=sys.stderr)
        return 1
    print(json.dumps(report, ensure_ascii=True, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
