#!/usr/bin/env python3
"""Write the plans and tagged states that the runtime snapshot tests read.

  source scripts/noctium-dev-env.sh
  python3 -B scripts/regenerate-snapshot-fixtures.py

The current compiler writes the plans. The Rust tests that own the fixtures build the states with
the pinned Ledger crates, and compare them with the recorded Compact output before they write.
Last, the digests of the changed files are replaced in the tests and recipes that pin them.
Recorded Compact output and receipts stay as they are. A second run must report no change.
"""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
replay = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))
FIXTURES = ROOT / "runtime/tests/fixtures/snapshots"
PAGES = ROOT / "tests/fixtures/native-collection-pages"
NESTED_RECORD_MAP_INPUTS = ROOT / "runtime/tests/fixtures/nested-fixed-byte-record-map/321"
COUNTER_INPUTS = ROOT / "runtime/tests/fixtures/native-counter/321"
COMPILED = {FIXTURES, NESTED_RECORD_MAP_INPUTS, COUNTER_INPUTS}
PINNED = [replay["RECIPES"]]
CARGO = ["cargo", "+1.100.0", "test", "--locked", "--manifest-path", "runtime/Cargo.toml"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fixture_files():
    found = [*FIXTURES.rglob("*.json"), *FIXTURES.rglob("*.state"), *PAGES.iterdir(),
             *NESTED_RECORD_MAP_INPUTS.iterdir(),
             *COUNTER_INPUTS.iterdir()]
    return {path: digest(path) for path in found}


def compiler_origins():
    recipes = json.loads(replay["RECIPES"].read_text())["committed"]
    return {path: origin for path, origin in replay["committed_origins"](recipes).items()
            if "reason" not in origin and COMPILED & {*path.parents}}


def exporters(emitted):
    return [
        ("collection_reads", "state_only_swift_fixtures_match_their_declared_contents",
         {"NOCTIUM_SWIFT_STATE_ONLY_FIXTURES": "1"}),
        ("collection_reads", "swift_nested_field_bool_map_fixture_matches_compact_and_native_abi",
         {"NOCTIUM_SWIFT_NESTED_FIELD_BOOL_FIXTURE_DIR": "1"}),
        ("collection_reads", "source_emitted_fixed_byte_record_set_pages_match_compact",
         {"NOCTIUM_FIXED_BYTE_RECORD_SET_PAGE_DIR": emitted("FixedByteRecordSet", True),
          "NOCTIUM_SWIFT_FIXED_BYTE_RECORD_SET_FIXTURE": "1"}),
        ("collection_reads", "record_key_map_pages_with_fixed_bytes_match_compact",
         {"NOCTIUM_FIXED_RECORD_MAP_PAGE_DIR": emitted("FixedRecordMap"),
          "NOCTIUM_FIXED_RECORD_MAP_PAGE_COMPACT": emitted("FixedRecordMap", True) / "compact.json",
          "NOCTIUM_SWIFT_FIXED_RECORD_MAP_FIXTURE": "1"}),
        ("collection_reads", "retained_collection_snapshot_pages_match_c_abi",
         {"NOCTIUM_COLLECTION_FIXTURE_EXPORT": PAGES}),
        ("swift_bytes33_map_fixture",
         "runtime_bytes33_map_fixture_matches_compact_and_rejects_bad_digest",
         {"NOCTIUM_FIXED_BYTE_KEYS_DIR": emitted("Bytes33Map"),
          "NOCTIUM_SWIFT_BYTES33_MAP_FIXTURE_DIR": "1"}),
        ("swift_generic_record_map_fixture",
         "runtime_generic_record_map_fixture_matches_compact_and_rejects_bad_pages",
         {"NOCTIUM_GENERIC_RECORD_MAP_DIR": emitted("GenericRecordMap"),
          "NOCTIUM_SWIFT_GENERIC_RECORD_MAP_FIXTURE_DIR": "1"}),
        ("swift_nested_fixed_byte_record_map_fixture",
         "runtime_nested_fixed_byte_record_map_matches_compact_and_rejects_bad_pages",
         {"NOCTIUM_SWIFT_NESTED_RECORD_FIXTURE_DIR": "1"}),
        ("counter_snapshot_ffi", "source_emitted_counter_snapshots_match_compact_getters",
         {"NOCTIUM_COUNTER_SNAPSHOT_SOURCE_DIR": emitted("CounterSnapshot"),
          "NOCTIUM_SWIFT_COUNTER_SNAPSHOT_FIXTURE": "1"}),
        ("deep_opaque_bytes_list",
         "deep_opaque_bytes_list_matches_compact_and_preserves_the_sibling_group",
         {"NOCTIUM_DEEP_OPAQUE_BYTES_LIST_DIR": emitted("DeepOpaqueBytesList"),
          "NOCTIUM_DEEP_OPAQUE_BYTES_LIST_COMPACT": FIXTURES / "DeepOpaqueBytesList/compact.json",
          "NOCTIUM_SWIFT_DEEP_OPAQUE_BYTES_LIST_FIXTURE": "1"}),
        ("foreign_merkle_leaves",
         "foreign_curve_merkle_appends_match_compact_nonzero_leaf_vectors",
         {"NOCTIUM_FOREIGN_MERKLE_DIR": emitted("ForeignPointMerklePath"),
          "NOCTIUM_SWIFT_FOREIGN_MERKLE_FIXTURE": "1"}),
        ("guarded_nested_history", "guarded_nested_history_clear_and_read_match_compact",
         {"NOCTIUM_GUARDED_NESTED_HISTORY_DIR": emitted("GuardedNestedHistory"),
          "NOCTIUM_SWIFT_GUARDED_HISTORY_FIXTURE": "1"}),
        ("record_merkle_leaves",
         "nested_record_merkle_leaves_match_compact_on_ordinary_and_historic_trees",
         {"NOCTIUM_NESTED_RECORD_MERKLE_DIR": emitted("NestedRecordMerklePath"),
          "NOCTIUM_SWIFT_NESTED_MERKLE_FIXTURE": "1"}),
    ]


def run_exporter(program, test, environment):
    command = [*CARGO, "--test", program, test, "--", "--exact", "--include-ignored"]
    settings = os.environ | {name: str(value) for name, value in environment.items()}
    result = subprocess.run(command, cwd=ROOT, env=settings, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or "test result: ok. 1 passed; 0 failed" not in result.stdout:
        sys.exit(f"{program} {test} failed:\n{result.stdout[-4000:]}")
    print(f"exported by {program} {test}", flush=True)


def update_pins(before, after, pins=PINNED):
    changed = {before[path]: after[path] for path in before if after[path] != before[path]}
    for file in pins:
        old = text = file.read_text()
        for digest_before, digest_after in changed.items():
            text = text.replace(digest_before, digest_after)
        if text != old:
            file.write_text(text)
            print(f"updated: {file.relative_to(ROOT)}")


def export(scratch):
    origins = compiler_origins()
    plans = {path.parent.name: origin["source"] for path, origin in origins.items()
             if path.name == "plan.impact.json"}
    replay["build_compiler"](replay["origin_sources"](origins))
    for path, fresh in replay["compare_artifacts"](origins)[1].items():
        shutil.copyfile(fresh, path)

    def output(source):
        return replay["origin_output"]({"source": source, "roles": ["ledger"]})[1]

    def emitted(name, compact=False):
        if not compact:
            return output(plans[name])
        directory = scratch / name
        shutil.copytree(output(plans[name]), directory, dirs_exist_ok=True)
        shutil.copyfile(FIXTURES / name / "compact.json", directory / "compact.json")
        return directory

    for program, test, environment in exporters(emitted):
        run_exporter(program, test, environment)


def main():
    replay["STATE"].mkdir(parents=True, exist_ok=True)
    before = fixture_files()
    try:
        with tempfile.TemporaryDirectory(dir=replay["STATE"], prefix="fixtures-") as scratch:
            export(Path(scratch))
    finally:
        after = fixture_files()
        update_pins(before, after)
    changed = sorted(path for path in after if after[path] != before.get(path))
    for path in changed:
        print(f"written: {path.relative_to(ROOT)}")
    print(f"{len(changed)} of {len(after)} fixture files changed")


if __name__ == "__main__":
    main()
