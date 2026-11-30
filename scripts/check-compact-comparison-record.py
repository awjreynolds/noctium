#!/usr/bin/env python3
"""Verify retained Compact comparison records offline."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, NamedTuple


ROOT = Path(__file__).resolve().parents[1]
COMMON_INPUTS = (
    "docs/compatibility/compact-feature-matrix.json",
    "profiles/foundation-source-v1.json",
    "profiles/midnight-ledger-9-zkir-3.2.1-target.json",
    "lean-toolchain",
)


class Comparison(NamedTuple):
    label: str
    directory: str
    cases: tuple[str, ...]
    scope: str
    inputs: tuple[str, ...]
    outputs: tuple[str, ...]


LIST_FEATURE = "C-ADT-LIST-HEAD"
MAP_FEATURE = "C-ADT-MAP-ISEMPTY"
MAP_FIXTURES = (
    "docs/development/native-client-abi.md",
    "runtime/tests/collection_reads.rs",
    "tests/compact/MapIsEmptyParity.compact",
    "tests/compact/map-is-empty-parity.mjs",
)
COMPARISONS = {
    LIST_FEATURE: Comparison(
        "List.head",
        "tests/compact/list-head-comparison-v1",
        ("LIST-HEAD-UINT8-EMPTY", "LIST-HEAD-UINT8-POPULATED"),
        "root-uint8-list-head-source-compact-runtime-and-native-relation-emission",
        COMMON_INPUTS + (
            "tests/NativeScalarListMaybe.lean",
            "tests/compact/ListHeadMaybe.compact",
            "tests/compact/list-head-maybe.mjs",
        ),
        ("compact.json", "NativeScalarListMaybe.head.zkir"),
    ),
    MAP_FEATURE: Comparison(
        "Map.isEmpty",
        "tests/compact/map-is-empty-comparison-v1",
        ("MAP-ISEMPTY-EMPTY", "MAP-ISEMPTY-INSERT", "MAP-ISEMPTY-OVERWRITE", "MAP-ISEMPTY-REMOVE"),
        "root-field-bool-map-emptiness-compact-runtime-and-native-host-replay",
        COMMON_INPUTS + MAP_FIXTURES + ("runtime/rust-toolchain.toml", "runtime/Cargo.toml", "runtime/Cargo.lock"),
        ("compact.json", "native.json"),
    ),
}
EXPECTED_COMPACT = {
    "compiler": "0.36.1",
    "sourceCommit": "7fa3a117c5e7efe9d2c51da04263e5f0b3509144",
    "runtime": "0.21.0",
    "compilerArchiveSha256": "96ee68a59d9e8b093f05c97479a4cf08c79760015dcc26ecc797ec0160ca27f9",
    "compilerSha256": "15646793d3ff7f36cd81aa63419163e29d9893538bb4a6911a21012e8735b537",
}
MAP_TEST = "host_map_is_empty_matches_compact_after_updates"
MAP_OBSERVATIONS = [
    {"stage": "empty", "size": "0", "isEmpty": True},
    {"stage": "insert", "size": "1", "isEmpty": False},
    {"stage": "overwrite", "size": "1", "isEmpty": False},
    {"stage": "remove", "size": "0", "isEmpty": True},
]
SHA1 = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")


class VerificationError(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def json_object(data: bytes, label: str) -> dict[str, Any]:
    try:
        value = json.loads(data.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise VerificationError(f"invalid JSON: {label}") from error
    require(isinstance(value, dict), f"invalid JSON object: {label}")
    return value


def read_json_file(path: Path, label: str) -> dict[str, Any]:
    try:
        data = path.read_bytes()
    except OSError as error:
        raise VerificationError(f"unable to read {label}: {path}") from error
    return json_object(data, label)


def historical_bytes(commit: str, path: str) -> bytes:
    result = subprocess.run(
        ["git", "--no-replace-objects", "show", f"{commit}:{path}"],
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if result.returncode != 0:
        raise VerificationError(f"historical input missing or unavailable: {path}")
    return result.stdout


def validate_commit(commit: Any) -> str:
    require(isinstance(commit, str) and SHA1.fullmatch(commit) is not None,
            "noctiumCommit must be a full lowercase SHA1")
    result = subprocess.run(
        ["git", "rev-parse", "--verify", f"{commit}^{{commit}}"],
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
    )
    resolved = result.stdout.strip()
    require(result.returncode == 0 and resolved == commit,
            "noctiumCommit is not an available full commit")
    return commit


def verify_record_shape(record: dict[str, Any]) -> tuple[str, str]:
    expected_keys = {
        "schemaVersion", "noctiumCommit", "feature", "cases", "scope",
        "compact", "inputs", "outputs",
    }
    require(set(record) == expected_keys, "record fields mismatch")
    require(type(record.get("schemaVersion")) is int and record["schemaVersion"] == 1,
            "schemaVersion mismatch")
    commit = validate_commit(record.get("noctiumCommit"))
    feature = record.get("feature")
    require(isinstance(feature, str) and feature in COMPARISONS, "feature mismatch")
    comparison = COMPARISONS[feature]
    require(record.get("cases") == list(comparison.cases), "case IDs mismatch")
    require(record.get("scope") == comparison.scope, "scope mismatch")
    require(record.get("compact") == EXPECTED_COMPACT, "Compact release pin mismatch")

    output_paths = tuple(f"{comparison.directory}/{name}" for name in comparison.outputs)
    for label, expected_paths in (("inputs", comparison.inputs), ("outputs", output_paths)):
        values = record.get(label)
        require(isinstance(values, dict), f"{label} must be an object")
        require(set(values) == set(expected_paths), f"{label} paths mismatch")
        for path in expected_paths:
            digest = values[path]
            require(isinstance(digest, str) and SHA256.fullmatch(digest) is not None,
                    f"invalid {label} digest: {path}")
    return commit, feature


def verify_historical_inputs(record: dict[str, Any], commit: str,
                             comparison: Comparison) -> dict[str, bytes]:
    historical: dict[str, bytes] = {}
    for path in comparison.inputs:
        data = historical_bytes(commit, path)
        historical[path] = data
        actual = hashlib.sha256(data).hexdigest()
        if record["inputs"][path] != actual:
            raise VerificationError(f"input digest mismatch: {path}")
    return historical


def verify_pinned_sources(historical: dict[str, bytes], feature_id: str,
                          comparison: Comparison) -> None:
    matrix = json_object(
        historical["docs/compatibility/compact-feature-matrix.json"],
        "historical Compact feature matrix",
    )
    baseline = matrix.get("baseline")
    require(isinstance(baseline, dict), "historical Compact release baseline missing")
    for key, expected in (
        ("featureToolchain", EXPECTED_COMPACT["compiler"]),
        ("compactRuntimeReferenceOnly", EXPECTED_COMPACT["runtime"]),
        ("sourceCommit", EXPECTED_COMPACT["sourceCommit"]),
        ("bundledZkir", "3.2.1"),
    ):
        require(baseline.get(key) == expected, f"historical Compact release pin mismatch: {key}")

    features = matrix.get("features")
    require(isinstance(features, list), "historical Compact feature list missing")
    feature = next((item for item in features
                    if isinstance(item, dict) and item.get("id") == feature_id), None)
    require(isinstance(feature, dict), f"historical {comparison.label} feature missing")
    if feature_id == LIST_FEATURE:
        cases = feature.get("conformanceCases")
        require(isinstance(cases, list), "historical List.head cases missing")
        for case_id in comparison.cases:
            case = next((item for item in cases
                         if isinstance(item, dict) and item.get("id") == case_id), None)
            require(isinstance(case, dict), f"historical conformance case missing: {case_id}")
            oracle = case.get("oracle")
            require(isinstance(oracle, dict)
                    and oracle.get("outcome") == "executed"
                    and oracle.get("compiler") == EXPECTED_COMPACT["compiler"]
                    and oracle.get("runtime") == EXPECTED_COMPACT["runtime"],
                    f"historical conformance pin mismatch: {case_id}")
    else:
        evidence = feature.get("observedEvidence")
        require(isinstance(evidence, list) and all(path in evidence for path in MAP_FIXTURES),
                "historical Map.isEmpty evidence mismatch")
        rust_toolchain = historical["runtime/rust-toolchain.toml"].splitlines()
        require(b'channel = "1.100.0"' in rust_toolchain, "historical Rust pin mismatch")

    foundation = json_object(
        historical["profiles/foundation-source-v1.json"],
        "historical foundation profile",
    )
    target_bytes = historical["profiles/midnight-ledger-9-zkir-3.2.1-target.json"]
    target = json_object(target_bytes, "historical target profile")
    target_pin = foundation.get("targetProfile")
    require(type(foundation.get("schemaVersion")) is int
            and foundation.get("schemaVersion") == 1
            and foundation.get("name") == "foundation-source-v1"
            and isinstance(target_pin, dict),
            "historical foundation target pin missing")
    target_digest = hashlib.sha256(target_bytes).hexdigest()
    require(target_pin.get("path") == "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
            and target_pin.get("sha256") == target_digest
            and target_pin.get("name") == "midnight-ledger-9-zkir-3.2.1"
            and target_pin.get("ledger") == "9.1.0.1"
            and target_pin.get("zkir") == "3.2.1",
            "historical foundation target digest mismatch")
    native_source = target.get("nativeSource")
    require(type(target.get("schemaVersion")) is int
            and target.get("schemaVersion") == 1
            and target.get("name") == "midnight-ledger-9-zkir-3.2.1"
            and target.get("ledger") == "9.1.0.1"
            and target.get("zkir") == "3.2.1"
            and isinstance(native_source, dict)
            and native_source.get("revision") == "7a51b3385bbf4bce3604df87a7c70867c9ab43c0",
            "historical native target profile mismatch")


def verify_retained_outputs(record: dict[str, Any], feature_id: str,
                            comparison: Comparison) -> None:
    output_data: dict[str, bytes] = {}
    for name in comparison.outputs:
        path = f"{comparison.directory}/{name}"
        artifact = ROOT / path
        require(artifact.resolve().is_relative_to(ROOT) and artifact.is_file(),
                f"missing retained output: {path}")
        data = artifact.read_bytes()
        output_data[name] = data
        actual = hashlib.sha256(data).hexdigest()
        require(record["outputs"][path] == actual, f"output digest mismatch: {path}")

    compact_result = json_object(output_data["compact.json"], f"{comparison.label} Compact output")
    if feature_id == MAP_FEATURE:
        compact_path = f"{comparison.directory}/compact.json"
        verify_map_outputs(compact_result, output_data["native.json"], record["outputs"][compact_path])
    else:
        verify_list_output(compact_result)


def verify_list_output(compact_result: dict[str, Any]) -> None:
    empty = compact_result.get("empty")
    populated = compact_result.get("oneElement")
    require(isinstance(empty, dict)
            and type(empty.get("is_some")) is bool
            and empty.get("is_some") is False
            and empty.get("value") == "0"
            and empty.get("encoding") == [[], []],
            "Compact empty List.head result mismatch")
    require(isinstance(populated, dict)
            and type(populated.get("is_some")) is bool
            and populated.get("is_some") is True
            and populated.get("value") == "37"
            and populated.get("encoding") == [[1], [37]],
            "Compact populated List.head result mismatch")


def verify_map_outputs(compact: dict[str, Any], native_bytes: bytes, compact_digest: str) -> None:
    require(compact == {
        "compact": "0.36.1 (7fa3a117c 2026-11-11)",
        "runtime": EXPECTED_COMPACT["runtime"],
        "observations": MAP_OBSERVATIONS,
    } and all(type(row["isEmpty"]) is bool for row in compact["observations"]),
        "Compact Map.isEmpty observations mismatch")
    native = json_object(native_bytes, "Map.isEmpty native replay")
    require(native == {
        "rust": "1.100.0",
        "rustcCommit": "0ef1bc386059596dada8fb65b50425aab2ea637a",
        "host": "aarch64-apple-darwin",
        "ledger": "9.1.0.1",
        "zkir": "3.2.1",
        "test": MAP_TEST,
        "harnessResult": f"test {MAP_TEST} ... ok",
        "compactOutputSha256": compact_digest,
    }, "native Map.isEmpty replay mismatch")


def verify_record(path: Path) -> str:
    record = read_json_file(path, "comparison record")
    commit, feature = verify_record_shape(record)
    comparison = COMPARISONS[feature]
    historical = verify_historical_inputs(record, commit, comparison)
    verify_pinned_sources(historical, feature, comparison)
    verify_retained_outputs(record, feature, comparison)
    return comparison.label


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path,
                        help="verify one record JSON path (default: verify both checked-in records)")
    args = parser.parse_args()

    try:
        paths = [args.record] if args.record else [
            ROOT / comparison.directory / "record.json" for comparison in COMPARISONS.values()
        ]
        verified = [verify_record(path) for path in paths]
    except (OSError, VerificationError) as error:
        print(str(error), file=sys.stderr)
        return 1

    for label in verified:
        print(f"Compact {label} comparison record verified")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
