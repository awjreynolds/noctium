#!/usr/bin/env python3
"""Validate the offline Compact capability register."""
from __future__ import annotations

import argparse
from collections import Counter
import functools
import hashlib
import json
from pathlib import Path, PurePosixPath, PureWindowsPath
import re
import runpy
import sys
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
blank_literals = runpy.run_path(str(ROOT / "scripts/rust_test_inventory.py"))["blank_literals"]
applied_labels = runpy.run_path(str(ROOT / "scripts/live_operations.py"))["applied_labels"]
DEFAULT_MATRIX = ROOT / "docs/compatibility/compact-feature-matrix.json"
TARGETS = runpy.run_path(str(ROOT / "scripts/midnight_targets.py"))
TARGET = TARGETS["CURRENT"]
TARGET_PROFILE = ROOT / TARGET.profile_path
RELEASES = {release["name"]: release
            for release in json.loads(TARGETS["RELEASES_PATH"].read_bytes())["releases"]}
COMPACT = RELEASES["compactc"]

CASE_ID = re.compile(r"C-[A-Z0-9]+(?:-[A-Z0-9]+)*\Z")
CONFORMANCE_CASE_ID = re.compile(r"[A-Z0-9]+(?:-[A-Z0-9]+)*\Z")
COMPACT_BASELINE = {
    "featureToolchain": COMPACT["version"],
    "language": "0.30.0",
    "compactRuntimeReferenceOnly": "0.23.0",
    "compilerFlag": "--feature-ledger-10",
    "sourceRepository": COMPACT["repository"].removeprefix("https://github.com/"),
    "sourceCommit": COMPACT["commit"],
    "sourceTag": COMPACT["tag"],
    "ledger": TARGET.ledger,
    "ledgerCommit": RELEASES["ledger"]["commit"],
    "bundledZkir": TARGET.zkir,
    "bundledZkirCommit": TARGET.zkir_commit,
}
LEGACY_CONFORMANCE_FEATURES = {"C-LANG-UINT"}
COMPACT_LEVELS = ("none", "compiler", "generated-javascript")
NOCTIUM_LEVELS = ("none", "source", "checker", "proof", "ledger")
COMPACT_RUNS = ("same", "partly", "changed", "removed", "not-run", "none")
RUNS_WITH_NOTE = {"partly", "changed", "removed", "not-run"}
OPEN_STATUSES = {"missing", "later", "not-offered"}
TARGET_IN_RECORD = re.compile(r"midnight-ledger-[0-9.]+-zkir-[0-9.]+(?:-rc\.[0-9]+)?")
BLOCK_HASHES = ("blockHash", "finalizedHash")
BLOCK_HEIGHTS = ("height", "blockHeight", "finalizedHeight")
WITHDRAWN = "needs evidence"
COMPACT_PROGRAM = {".mjs", ".py", ".sh"}
NOT_PASSED = re.compile(r"Not passed: (.+?)\.(?= |$)")
PROOF_CALL = re.compile(r"\.(?:prove|prove_locally|prove_call)(?:::<[^>]*>)?\(")
RUST_CALL = re.compile(r"\b(\w+)(?:::<[^>]*>)?\(")
RUST_FUNCTION = re.compile(
    r"((?:^[ \t]*#\[[^\n]*\]\n)*)^[ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?fn\s+(\w+)",
    re.MULTILINE)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def read_json_object(path: Path, subject: str) -> dict[str, Any]:
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ValueError(f"unable to read {subject}: {path}") from error
    require(isinstance(value, dict), f"invalid {subject}: expected a JSON object")
    return value


def validate_baseline(matrix: dict[str, Any]) -> None:
    baseline = matrix.get("baseline")
    require(isinstance(baseline, dict), "baseline missing or invalid")
    for key, expected in COMPACT_BASELINE.items():
        require(baseline.get(key) == expected, f"baseline pin mismatch: {key}")

    profile = read_json_object(TARGET_PROFILE, "target profile")
    require(type(profile.get("schemaVersion")) is int and profile["schemaVersion"] == 1,
            "target profile schema mismatch")
    require(TARGET.names_profile(profile), "target profile identity mismatch")


def evidence_file_path(reference: str, case_id: str) -> Path:
    raw_path, marker, fragment = reference.partition("#")
    require(bool(raw_path), f"invalid evidence file for {case_id}: {reference}")
    if marker:
        require(bool(fragment) and Path(raw_path).suffix.lower() in {".md", ".mdx"},
                f"invalid evidence fragment for {case_id}: {reference}")

    windows_path = PureWindowsPath(raw_path)
    posix_path = PurePosixPath(raw_path)
    require(not Path(raw_path).is_absolute()
            and not windows_path.is_absolute()
            and not windows_path.drive
            and not raw_path.startswith("/")
            and "\\" not in raw_path,
            f"invalid evidence file for {case_id}: {reference}")
    require(".." not in posix_path.parts,
            f"invalid evidence file for {case_id}: {reference}")

    path = ROOT / Path(*posix_path.parts)
    resolved = path.resolve()
    require(resolved.is_relative_to(ROOT),
            f"invalid evidence file for {case_id}: {reference}")
    if not resolved.is_file():
        raise ValueError(f"missing evidence file for {case_id}: {reference}")
    return resolved


def nonempty_string(value: Any) -> bool:
    return isinstance(value, str) and bool(value.strip())


def shows_block(value: Any) -> bool:
    """Say whether a value gives the hash and the height of a finalized block."""
    if not isinstance(value, dict):
        return False
    return (bool(re.fullmatch(r"(?:0x)?[0-9a-f]{64}", str(value.get("transactionId"))))
            and any(re.fullmatch(r"(?:0x)?[0-9a-f]{64}", str(value.get(key))) for key in BLOCK_HASHES)
            and any(re.fullmatch(r"[1-9][0-9]*", str(value.get(key))) for key in BLOCK_HEIGHTS))


def is_withdrawn(value: Any) -> bool:
    """Say whether a record, or anything in it, waits for a new run."""
    if isinstance(value, dict):
        return (value.get("status") in (WITHDRAWN, "failed")
                or value.get("exactPredictedStateAccepted", True) is not True
                or value.get("state") == "mismatch" or any(map(is_withdrawn, value.values())))
    return isinstance(value, list) and any(map(is_withdrawn, value))


def shows_feature(record: dict[str, Any], case_id: str, files: set[Path]) -> bool:
    """Say whether each operation that a record names for the row has an applied call."""
    if (record.get("target") != TARGET.name or is_withdrawn(record)
            or not isinstance(record.get("rows"), dict)):
        return False
    named = record["rows"].get(case_id, [])
    operations = {named} if isinstance(named, str) else set(named)
    if isinstance(record.get("source"), dict) and record.get("source", {}).get("path") == "tests/CoinClaims.lean":
        sys.path.insert(0, str(ROOT / "scripts"))
        from localnet10.coin_readiness import COIN_ROWS, SOURCE, validate_coverage, verify_seal
        if record.get("schemaVersion") == 2:
            validate_coverage(record)
            verify_seal(record)
            applied = {call["operation"] for call in record["calls"] if call["result"] == "applied"}
            return case_id in COIN_ROWS and ROOT / SOURCE in files and bool(operations) and operations <= applied
    if record.get("transactions") or "artifacts" in record:
        source = record.get("source")
        programs = {ROOT / name for name in source} if isinstance(source, list) else set()
        if not programs or not programs <= files:
            return False
        entries = {label: artifact["entrypoint"] for label, artifact in record.get("artifacts", {}).items()}
        applied = applied_labels(entries, filter(shows_block, record.get("transactions", [])))
        return bool(operations) and operations <= applied
    applied = {step.get("operation") for call in record.get("calls", [])
               if call.get("result") == "applied" and call.get("state") == "as expected"
               and shows_block(call.get("finality"))
               and call["finality"].get("outcome", "TxApplied") == "TxApplied"
               for step in (call, *call.get("claims", []))
               if step.get("result", "applied") == "applied"}
    return bool(operations) and operations <= applied


def current_ledger_call(files: set[Path], case_id: str) -> bool:
    """Require finalized operations for the named feature on the current target alone."""
    for path in files:
        if path.suffix == ".json":
            text = path.read_text(encoding="utf-8")
            record = json.loads(text)
            if isinstance(record, dict) and set(TARGET_IN_RECORD.findall(text)) == {TARGET.name}:
                if shows_feature(record, case_id, files):
                    return True
    return False


def current_cited_program_call(files: set[Path]) -> bool:
    for path in files:
        if path.suffix != ".json":
            continue
        record = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(record, dict):
            continue
        source = record.get("source")
        if (record.get("target") != TARGET.name or is_withdrawn(record)
                or not isinstance(source, list) or not source
                or not all(isinstance(item, str) for item in source)):
            continue
        sources = {ROOT / item for item in source}
        if not sources <= files:
            continue
        if any(transaction.get("event") == "ContractCall"
               and transaction.get("outcome") == "TxApplied"
               and shows_block(transaction)
               for transaction in record.get("transactions", [])
               if isinstance(transaction, dict)):
            return True
    return False


@functools.cache
def proof_tests(path: Path) -> frozenset[str]:
    """Return the tests of a Rust file that call a prover, directly or through its functions."""
    text = path.read_text(encoding="utf-8")
    tests = ROOT / "runtime/src/localnet/tests.rs"
    if path.is_relative_to(tests.parent):
        index = tests.read_text(encoding="utf-8")
        code = blank_literals(index)
        includes = {match[1] for match in re.finditer(r'\binclude!\("([^"]+)"\);', index)
                    if code.startswith("include!", match.start())}
        included = str(path.relative_to(tests.parent))
        harness = "tests/funded_ledger.rs"
        if included != harness and included in includes and harness in includes:
            source = (tests.parent / harness).read_text(encoding="utf-8")
            start = source.index("impl FundedLedgerTest {")
            text += "\n" + source[start:source.index("\n}", start)]
    text = blank_literals(text)
    found = list(RUST_FUNCTION.finditer(text))
    if not found:
        return frozenset()
    ends = [item.start() for item in found[1:]] + [len(text)]
    bodies: dict[str, str] = {}
    for item, end in zip(found, ends, strict=True):
        bodies[item[2]] = bodies.get(item[2], "") + text[item.end():end]
    proving = {name for name, body in bodies.items() if PROOF_CALL.search(body)}
    calls = {name: set(RUST_CALL.findall(body)) for name, body in bodies.items()}
    while grown := {name for name in bodies if name not in proving and calls[name] & proving}:
        proving |= grown
    return frozenset(item[2] for item in found if "test]" in item[1] and item[2] in proving)


def evidence_files(feature: dict[str, Any], evidence_tokens: set[str]) -> set[Path]:
    case_id = feature["id"]
    references = [item for item in feature["observedEvidence"] if item not in evidence_tokens]
    for case in feature.get("conformanceCases", []):
        references.extend(case.get("evidence", []))
        for listed in case.get("evidenceByKind", {}).values():
            references.extend(listed)
    return {evidence_file_path(reference, case_id) for reference in references}


def digest(path: Path) -> str | None:
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


@functools.cache
def recorded_runs() -> dict[str, Any]:
    """Return the runs that scripts/run-compact-comparisons.py --record wrote."""
    record = ROOT / "docs/compatibility/compact-runs.json"
    require(record.is_file(), f"missing {record.relative_to(ROOT)}, so no Compact program counts "
            "as passed. Write it with scripts/run-compact-comparisons.py --record")
    return read_json_object(record, "record of Compact runs")["programs"]


def run_problem(program: Path) -> str | None:
    """Say why the recorded run of a Compact program does not count, or return None."""
    folder = ROOT / "tests/compact"
    run = recorded_runs().get(str(program.relative_to(folder)))
    if run is None:
        return "no recorded run"
    if not run["compactc"].startswith(f"{COMPACT['version']} ({COMPACT['commit'][:9]} "):
        return f"ran with {run['compactc']}"
    files = {program: run["sha256"]} | {ROOT / name: sha for name, sha in run["inputs"].items()}
    if changed := sorted(path.name for path, sha in files.items() if digest(path) != sha):
        return f"{', '.join(changed)} changed after the run"
    return None if run["result"] == "passed" else run["result"]


def unpassed(files: set[Path]) -> dict[str, str]:
    """Return the Compact programs without a recorded pass, with the reason."""
    programs = sorted(path for path in files if path.is_relative_to(ROOT / "tests/compact")
                      and path.suffix in COMPACT_PROGRAM)
    return {path.name: problem for path in programs if (problem := run_problem(path))}


def listed(problems: dict[str, str]) -> str:
    text = ", ".join(f"{name} ({problem})" for name, problem in problems.items())
    return f": {text}" if text else ""


def strongest_compact_level(files: set[Path]) -> str:
    programs = {path for path in files if path.is_relative_to(ROOT / "tests/compact")}
    if any(path.suffix == ".mjs" and run_problem(path) is None for path in programs):
        return "generated-javascript"
    return "compiler" if programs else "none"


def strongest_noctium_level(files: set[Path], call: bool, proof_test: bool) -> str:
    if call:
        return "ledger"
    if proof_test:
        return "proof"
    if any(path.suffix == ".rs" for path in files):
        return "checker"
    noctium = any(not path.is_relative_to(ROOT / "tests/compact") for path in files)
    return "source" if noctium else "none"


def names_proof_test(compared: dict[str, Any], files: set[Path], case_id: str) -> bool:
    """Say whether the row names a test that makes proofs. Refuse a name that does not hold."""
    if "proofTest" not in compared:
        return False
    named = compared["proofTest"]
    tests = named if isinstance(named, list) else [named]
    require(bool(tests) and all(isinstance(test, str) and test.count("::") == 1 for test in tests)
            and len(set(tests)) == len(tests), f"proof test invalid for {case_id}: {named}")
    for test in tests:
        reference, name = test.split("::")
        path = evidence_file_path(reference, case_id)
        require(path in files, f"proof test outside the evidence of {case_id}: {reference}")
        require(path.suffix == ".rs" and name in proof_tests(path),
                f"proof test of {case_id} is missing or makes no proof: {test}")
    return True


def needs_ledger_evidence(feature: dict[str, Any]) -> bool:
    """Say whether a row that Noctium supports still lacks its call on the current target."""
    return ("LEDGER" in feature["requiredEvidence"] and not feature["compared"]["ledgerTargets"]
            and feature["noctiumStatus"] not in OPEN_STATUSES)


def validate_comparison(feature: dict[str, Any], evidence_tokens: set[str]) -> None:
    """Refuse a level or a word that says more than the evidence of the row."""
    case_id = feature["id"]
    compared = feature.get("compared")
    require(isinstance(compared, dict)
            and set(compared) - {"proofTest", "ledgerCall"}
            == {"compact", "noctium", "ledgerTargets"},
            f"comparison missing or invalid for {case_id}")
    compact, noctium = compared["compact"], compared["noctium"]
    require(compact in COMPACT_LEVELS, f"invalid Compact level for {case_id}: {compact}")
    require(noctium in NOCTIUM_LEVELS, f"invalid Noctium level for {case_id}: {noctium}")

    files = evidence_files(feature, evidence_tokens)
    call = current_ledger_call(files, case_id)
    program_call = current_cited_program_call(files)
    recorded = {TARGET.name} if call else set()
    allowed = strongest_compact_level(files)
    require(COMPACT_LEVELS.index(compact) <= COMPACT_LEVELS.index(allowed),
            f"Compact level stronger than the evidence for {case_id}: "
            f"{compact}, evidence shows {allowed}{listed(unpassed(files))}")
    proof_test = names_proof_test(compared, files, case_id)
    allowed = strongest_noctium_level(files, call, proof_test)
    require(NOCTIUM_LEVELS.index(noctium) <= NOCTIUM_LEVELS.index(allowed),
            f"Noctium level stronger than the evidence for {case_id}: "
            f"{noctium}, evidence shows {allowed}")

    targets = compared["ledgerTargets"]
    require(isinstance(targets, list) and all(isinstance(item, str) for item in targets)
            and len(set(targets)) == len(targets) and bool(targets) == (noctium == "ledger"),
            f"ledger targets invalid for {case_id}")
    require(set(targets) <= recorded,
            f"ledger target without a finalized record for {case_id}: "
            f"{', '.join(sorted(set(targets) - recorded))}")
    written = compared.get("ledgerCall")
    shown = ("feature" if noctium == "ledger" and call
             else "cited-program" if noctium != "ledger" and program_call else None)
    require(written == shown, f"ledger call of {case_id} is {written} and must be {shown}")
    require("LEDGER" not in feature["observedEvidence"] or bool(recorded),
            f"LEDGER evidence without a finalized record on {TARGET.name} for {case_id}")
    if feature["noctiumStatus"] == "equivalent" or feature["equivalence"] == "verified":
        require(compact != "none" and TARGET.name in targets
                and proof_test,
                f"word stronger than the evidence for {case_id}: equivalent and verified need "
                f"a proof test and a finalized record on {TARGET.name}")


def validate_compact_run(feature: dict[str, Any], evidence_tokens: set[str]) -> None:
    """Refuse a row that does not say how its Compact side stands with the pinned compiler."""
    case_id = feature["id"]
    run = feature.get("compactRun")
    require(isinstance(run, dict) and set(run) <= {"result", "note"}
            and run.get("result") in COMPACT_RUNS,
            f"Compact run missing or invalid for {case_id}")
    result = run["result"]
    require(nonempty_string(run["note"]) if "note" in run else result not in RUNS_WITH_NOTE,
            f"Compact run without a note for {case_id}: {result}")
    files = evidence_files(feature, evidence_tokens)
    has_program = strongest_compact_level(files) != "none"
    require(has_program == (result != "none"),
            f"Compact run contradicts the evidence for {case_id}: {result}")
    cited = {path for path in files
             if path.is_relative_to(ROOT / "tests/compact") and path.suffix in COMPACT_PROGRAM}
    idle = unpassed(files)
    require(result != "same" or not idle,
            f"Compact run of {case_id} says same, but these did not pass{listed(idle)}")
    require(result not in {"same", "partly", "changed", "removed"} or len(cited) > len(idle),
            f"no Compact program of {case_id} passed: {result}")
    require(result != "not-run" or len(cited) == len(idle),
            f"Compact run of {case_id} says not-run, but a program passed")
    require(result != "partly" or bool(idle),
            f"Compact run of {case_id} says partly, but every cited program passed")
    lists = NOT_PASSED.findall(run.get("note", ""))
    named = {name for text in lists for name in text.split(", ")}
    unnamed = [name for name in idle if name not in named]
    require(not unnamed, f"Compact program of {case_id} did not pass and the note does not name "
            f"it: {', '.join(unnamed)}")
    outdated = sorted(named - set(idle))
    require(not outdated, f"outdated note of {case_id}: it lists programs as not passed that the "
            f"record does not show as failed: {', '.join(outdated)}")
    noctium_side = [item for item in feature["observedEvidence"]
                    if not item.startswith("tests/compact/")]
    require(feature["noctiumStatus"] not in OPEN_STATUSES or not noctium_side,
            f"open row with evidence for {case_id}: {feature['noctiumStatus']}")


def validate_conformance_cases(feature: dict[str, Any], feature_id: str,
                               evidence_tokens: set[str], seen_ids: set[str],
                               equivalence: str) -> None:
    if "conformanceContexts" in feature:
        contexts = feature["conformanceContexts"]
        require(isinstance(contexts, list)
                and all(nonempty_string(context) for context in contexts),
                f"conformance contexts invalid for {feature_id}")
        require(len(set(contexts)) == len(contexts),
                f"duplicate conformance context for {feature_id}")
        context_set = set(contexts)
    else:
        context_set = set()

    if "conformanceCases" not in feature:
        return
    cases = feature["conformanceCases"]
    require(isinstance(cases, list),
            f"conformance cases invalid for {feature_id}")

    for case in cases:
        require(isinstance(case, dict),
                f"invalid conformance case for {feature_id}")
        case_id = case.get("id")
        require(isinstance(case_id, str)
                and CONFORMANCE_CASE_ID.fullmatch(case_id) is not None,
                f"invalid conformance case ID: {case_id}")
        if case_id in seen_ids:
            raise ValueError(f"duplicate case ID: {case_id}")
        seen_ids.add(case_id)

        for field in ("input", "expected", "result", "status"):
            require(nonempty_string(case.get(field)),
                    f"{field} missing or invalid for conformance case {case_id}")

        oracle = case.get("oracle")
        structured = any(
            key in case for key in (
                "oracle", "context", "scope", "requiredEvidence", "evidenceByKind"
            )
        )
        if structured:
            require(isinstance(oracle, dict),
                    f"oracle missing or invalid for {case_id}")
            outcome = oracle.get("outcome")
            require(isinstance(outcome, str)
                    and outcome in {"executed", "compiler-assertion"},
                    f"invalid oracle outcome for {case_id}: {outcome}")
            require(oracle.get("compiler") == COMPACT_BASELINE["featureToolchain"],
                    f"oracle compiler pin mismatch for {case_id}")
            if outcome == "executed" or "runtime" in oracle:
                require(oracle.get("runtime") == COMPACT_BASELINE["compactRuntimeReferenceOnly"],
                        f"oracle runtime pin mismatch for {case_id}")

            context = case.get("context")
            require(nonempty_string(context) and context in context_set,
                    f"unknown conformance context for {case_id}: {context}")
            require(nonempty_string(case.get("scope")),
                    f"scope missing or invalid for {case_id}")

            required = case.get("requiredEvidence")
            require(isinstance(required, list) and bool(required)
                    and all(isinstance(kind, str) and kind in evidence_tokens
                            for kind in required),
                    f"required evidence invalid for conformance case {case_id}")
            require(len(set(required)) == len(required),
                    f"duplicate required evidence for {case_id}")

            evidence_by_kind = case.get("evidenceByKind")
            require(isinstance(evidence_by_kind, dict),
                    f"evidence by kind missing or invalid for {case_id}")
            for kind, references in evidence_by_kind.items():
                require(isinstance(kind, str) and kind in evidence_tokens,
                        f"unknown case evidence kind for {case_id}: {kind}")
                require(isinstance(references, list) and bool(references)
                        and all(nonempty_string(reference) for reference in references),
                        f"case evidence invalid for {case_id}: {kind}")
                for reference in references:
                    evidence_file_path(reference, case_id)

            for kind in required:
                if kind not in evidence_by_kind:
                    raise ValueError(f"missing case evidence for {case_id}: {kind}")
            expected_status = (
                "open-upstream-compiler-assertion"
                if outcome == "compiler-assertion"
                else "executed-pinned-compact-and-noctium"
            )
            require(case["status"] == expected_status,
                    f"case status contradicts oracle outcome for {case_id}")
            if outcome == "compiler-assertion":
                require(equivalence != "verified",
                        f"upstream-open case under verified row: {case_id}")

        legacy_evidence = case.get("evidence")
        if not structured:
            require(feature_id in LEGACY_CONFORMANCE_FEATURES,
                    f"unstructured conformance case unsupported for {feature_id}: {case_id}")
            require(isinstance(legacy_evidence, list),
                    f"case evidence invalid for {case_id}")
            require(bool(legacy_evidence),
                    f"case evidence missing for {case_id}")
            for reference in legacy_evidence:
                require(nonempty_string(reference),
                        f"case evidence invalid for {case_id}")
                evidence_file_path(reference, case_id)
        elif legacy_evidence is not None:
            raise ValueError(f"legacy case evidence unsupported for structured case {case_id}")


def validate_features(matrix: dict[str, Any]) -> list[dict[str, Any]]:
    sources = matrix.get("sources")
    require(isinstance(sources, dict) and bool(sources), "sources missing or invalid")
    source_keys = set(sources)

    evidence_kinds = matrix.get("evidenceKinds")
    require(isinstance(evidence_kinds, dict) and bool(evidence_kinds),
            "evidenceKinds missing or invalid")
    evidence_tokens = set(evidence_kinds)

    status_meaning = matrix.get("statusMeaning")
    require(isinstance(status_meaning, dict), "statusMeaning missing or invalid")
    valid_statuses = set(status_meaning)

    features = matrix.get("features")
    require(isinstance(features, list) and bool(features), "features missing or empty")
    seen_ids: set[str] = set()
    for feature in features:
        require(isinstance(feature, dict), "invalid feature entry")
        case_id = feature.get("id")
        require(isinstance(case_id, str) and CASE_ID.fullmatch(case_id) is not None,
                f"invalid case ID: {case_id}")
        if case_id in seen_ids:
            raise ValueError(f"duplicate case ID: {case_id}")
        seen_ids.add(case_id)

        feature_sources = feature.get("source")
        require(isinstance(feature_sources, list) and bool(feature_sources)
                and all(isinstance(item, str) and item for item in feature_sources),
                f"source keys missing or invalid for {case_id}")
        require(len(set(feature_sources)) == len(feature_sources),
                f"duplicate source key for {case_id}")
        for source in feature_sources:
            require(source in source_keys, f"undefined source for {case_id}: {source}")

        required = feature.get("requiredEvidence")
        require(isinstance(required, list) and bool(required)
                and all(isinstance(item, str) and item in evidence_tokens for item in required),
                f"required evidence invalid for {case_id}")

        observed = feature.get("observedEvidence")
        require(isinstance(observed, list),
                f"observed evidence missing or invalid for {case_id}")
        for item in observed:
            require(isinstance(item, str) and bool(item),
                    f"observed evidence invalid for {case_id}")
            if item not in evidence_tokens:
                evidence_file_path(item, case_id)

        status = feature.get("noctiumStatus")
        require(isinstance(status, str) and status in valid_statuses,
                f"invalid status for {case_id}: {status}")
        equivalence = feature.get("equivalence")
        require(isinstance(equivalence, str)
                and equivalence in {"verified", "unverified"},
                f"invalid equivalence for {case_id}: {equivalence}")
        require(isinstance(feature.get("layer"), str) and bool(feature["layer"]),
                f"layer missing or invalid for {case_id}")
        validate_conformance_cases(feature, case_id, evidence_tokens, seen_ids,
                                   feature["equivalence"])
        if case_id in {"C-STDLIB-SERIALIZE", "C-STDLIB-DESERIALIZE"}:
            difference = "Noctium refuses a frame with nonzero padding. Compact accepts it."
            require(equivalence == "unverified" and difference in feature["notes"],
                    f"nonzero padding differs for {case_id}")
            for case in feature["conformanceCases"]:
                if "MAYBE-UINT8-PADDED" in case["id"] or case["id"] == "SERIALIZE-ZERO-ONLY-UINT-WIDTH":
                    require(difference in case["result"], f"nonzero padding differs for {case['id']}")
        validate_comparison(feature, evidence_tokens)
        validate_compact_run(feature, evidence_tokens)
    return features


def summarize(features: list[dict[str, Any]]) -> None:
    extensions = [feature for feature in features
                  if feature["layer"] == "noctium-extension"]
    compact_cases = [feature for feature in features
                     if feature["layer"] != "noctium-extension"]
    joint = Counter((feature["noctiumStatus"], feature["equivalence"])
                    for feature in features)
    verification = Counter(feature["equivalence"] for feature in features)
    compact_verification = Counter(feature["equivalence"] for feature in compact_cases)

    print(f"Validated Compact capability register: {len(features)} cases")
    print(f"Verification: {verification['verified']} verified, "
          f"{verification['unverified']} unverified")
    for status, equivalence in sorted(joint):
        print(f"{status} + {equivalence}: {joint[(status, equivalence)]}")
    print(f"Compact cases: {len(compact_cases)} "
          f"({compact_verification['verified']} verified, "
          f"{compact_verification['unverified']} unverified)")
    levels = Counter((feature["compared"]["compact"], feature["compared"]["noctium"])
                     for feature in features)
    for compact, noctium in sorted(levels):
        print(f"compared, Compact {compact}, Noctium {noctium}: {levels[(compact, noctium)]}")
    calls = sum(feature["compared"]["noctium"] == "ledger" for feature in features)
    print(f"Rows with a finalized call for the feature on {TARGET.name}: {calls}")
    program_calls = sum(feature["compared"].get("ledgerCall") == "cited-program"
                        for feature in features)
    print(f"Rows with a finalized call of a cited program on {TARGET.name}: {program_calls}")
    print("A proof row names a test that makes proofs. It does not say that the test passed on "
          f"{TARGET.name}.")
    waiting = sum(needs_ledger_evidence(feature) for feature in features)
    print(f"Needs evidence of a finalized call on {TARGET.name}: {waiting}")
    runs = Counter(feature["compactRun"]["result"] for feature in features)
    for result in COMPACT_RUNS:
        print(f"Compact {COMPACT['version']} run, {result}: {runs[result]}")
    if extensions:
        extension_summary = ", ".join(
            f"{feature['id']} ({feature['noctiumStatus']}, {feature['equivalence']})"
            for feature in extensions
        )
        print(f"Noctium extensions: {extension_summary}")
    else:
        print("Noctium extensions: 0")


COMPARED_LINE = re.compile(r'"compared": \{.*\}')


def write_ledger_calls(path: Path) -> None:
    """Write into each ledger row what its records show, and change nothing else."""
    matrix = read_json_object(path, "Compact capability register")
    for feature in matrix["features"]:
        compared = feature["compared"]
        compared.pop("ledgerCall", None)
        files = evidence_files(feature, set(matrix["evidenceKinds"]))
        if compared["noctium"] == "ledger" and current_ledger_call(files, feature["id"]):
            compared["ledgerCall"] = "feature"
        elif compared["noctium"] != "ledger" and current_cited_program_call(files):
            compared["ledgerCall"] = "cited-program"
    parts = COMPARED_LINE.split(path.read_text(encoding="utf-8"))
    require(len(parts) == len(matrix["features"]) + 1,
            f"each row of {path} needs its comparison on a line of its own")
    text = parts[0]
    for feature, part in zip(matrix["features"], parts[1:], strict=True):
        text += f'"compared": {json.dumps(feature["compared"])}{part}'
    require(json.loads(text) == matrix, f"unexpected form of {path}")
    path.write_text(text, encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--matrix", type=Path, default=DEFAULT_MATRIX,
                        help="register JSON path (default: repository Compact register)")
    parser.add_argument("--update", action="store_true",
                        help="write what the records show into the ledger rows, then check")
    args = parser.parse_args()
    matrix_path = args.matrix if args.matrix.is_absolute() else Path.cwd() / args.matrix
    try:
        if args.update:
            write_ledger_calls(matrix_path)
        matrix = read_json_object(matrix_path, "Compact capability register")
        require(type(matrix.get("schemaVersion")) is int
                and matrix["schemaVersion"] == 1,
                "unsupported Compact capability register schema")
        validate_baseline(matrix)
        features = validate_features(matrix)
        summarize(features)
    except (OSError, ValueError) as error:
        print(f"Compact capability register check failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
