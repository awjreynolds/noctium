"""Keep paused clients out of everyday validation and refresh."""
import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import paused_hosts as policy
from code_rules.paused_workflow_gaps import differences, load as load_paused_gaps

RUNNER = runpy.run_path(str(ROOT / "scripts/run-native-checks.py"))
SUITES = runpy.run_path(str(ROOT / "scripts/check-runtime-suites.py"))
REPLAY = RUNNER["replay"]
REGISTRY = json.loads(policy.REGISTRY.read_bytes())
COMPAT = ROOT / "docs/compatibility"


class PausedHosts(unittest.TestCase):
    def test_exact_paused_workflow_gap_list_rejects_extra_and_covered_names(self):
        manifest = load_paused_gaps(ROOT)
        files = set(manifest["files"])
        rust_tests = {
            f"{row['path']}::{row['suite']}::{row['name']}" for row in manifest["rustTests"]
        }
        self.assertEqual(len(files), 44)
        self.assertEqual(len(rust_tests), 6)
        self.assertEqual(differences("test file", files, files), [])
        self.assertEqual(differences("Rust test", rust_tests, rust_tests), [])
        self.assertEqual(
            differences("test file", files, files | {"tests/test_unlisted_host.py"}),
            ["paused test file is not listed: tests/test_unlisted_host.py"],
        )
        self.assertEqual(
            differences("test file", files, files - {min(files)}),
            [f"paused test file is listed but a workflow runs it: {min(files)}"],
        )
        self.assertEqual(
            differences("Rust test", rust_tests, rust_tests | {"runtime/tests/extra.rs::extra::host_case"}),
            ["paused Rust test is not listed: runtime/tests/extra.rs::extra::host_case"],
        )
        self.assertEqual(
            differences("Rust test", rust_tests, rust_tests - {min(rust_tests)}),
            [f"paused Rust test is listed but a workflow runs it: {min(rust_tests)}"],
        )

    def test_workflow_check_matches_current_paused_names(self):
        manifest = load_paused_gaps(ROOT)
        rows = manifest["rustTests"]
        entries = {row["suite"]: {"group": "paused-hosts", "only": [row["name"]]}
                   for row in rows}
        tests = [(row["suite"], type("RustTest", (), {
            "path": ROOT / row["path"], "name": row["name"]
        })()) for row in rows]

        class Coverage:
            registry = {"groups": {"paused-hosts": {
                "python": json.loads(policy.REGISTRY.read_bytes())["groups"]["paused-hosts"]["python"]
            }}}

            def unrun_tests(self):
                return tests

            def entries(self, suite):
                return [entries[suite]]

            def group_tests(self, suite, entry):
                return entry["only"]

        self.assertEqual(SUITES["paused_gap_problems"](Coverage(), ROOT), [])

    def test_claim_inventory_follows_the_runner(self):
        patterns = runpy.run_path(str(ROOT / "scripts/list-unrun-tests.py"))["named_patterns"]
        active = set(policy.claim_tests())
        self.assertTrue(active.isdisjoint(patterns([("", "python3 -B tests/test_paused_hosts.py")])))
        found = patterns([("", "python3 -B scripts/check-claim-tests.py")])
        self.assertEqual({name for name in found if name.startswith("tests/")}, active)

    def test_workflows_keep_node_and_exclude_package_commands(self):
        workflows = "\n".join(p.read_text() for p in (ROOT / ".github/workflows").glob("*.yml"))
        for command in ["sdk/node/tests/binding.test.mjs", "native_client_ffi", "--test collection_reads"]:
            self.assertIn(command, workflows)
        for token in ["paused-hosts", "sdk/android/", "sdk/swift/", "sdk/bridge/check-kotlin.sh",
                      "sdk/bridge/check-swift.sh", "run-c-programs.py", "refresh-paused-hosts.py",
                      "check-private-claim-retained-receipts.sh", "test_private_claim_*.py",
                      "test_native_k7_", "test_native_k9_", "test_device_qualification.py",
                      "test_swift_rust_record.py"]:
            with self.subTest(token=token):
                self.assertFalse(token in workflows, token)
        selected = policy.claim_tests()
        self.assertIn("tests/test_private_claim_record.py", selected)
        self.assertNotIn("tests/test_private_claim_evidence_join.py", selected)

    def test_sdk_package_tests_are_manual(self):
        sdk = runpy.run_path(str(ROOT / "tests/test_sdk_host_conformance.py"))
        loader = unittest.defaultTestLoader
        suite = loader.loadTestsFromTestCase(sdk["ReplayTests"])
        active = sdk["load_tests"](loader, [suite], None)
        names = {test.id().split(".")[-1] for test in active}
        self.assertIn("test_a_report_binds_every_file_that_its_run_uses", names)
        self.assertFalse(any("cpp" in n or "android" in n or "paused" in n for n in names))
        self.assertEqual(suite.countTestCases() - len(names), 6)

    def test_group_has_no_active_overlap(self):
        paused = RUNNER["group_entries"](REGISTRY, "paused-hosts")
        self.assertEqual(set(paused), {"collection_reads", "merkle_reads", "swift_bytes33_map_fixture",
                                      "swift_generic_record_map_fixture", "swift_nested_set_fixture",
                                      "swift_nested_fixed_byte_record_map_fixture"})
        sources = {name: ROOT / f"runtime/tests/{name}.rs" for name in paused}
        tests = RUNNER["rust"].inventory(sources)
        for name, entry in paused.items():
            names = {t.name for t in tests[name]}
            chosen = set(entry.get("only", names))
            self.assertTrue(chosen and chosen <= names)
            for group in REGISTRY["groups"].keys() - {"paused-hosts"}:
                other = RUNNER["group_entries"](REGISTRY, group).get(name)
                if other:
                    self.assertFalse(chosen.intersection(other.get("only", names)))
                    self.assertNotIn("NOCTIUM_ANDROID_COLLECTION_PLAN", other.get("env", {}))
        self.assertIn("native_ffi", RUNNER["group_entries"](REGISTRY, "keyed"))
        self.assertIn("c_abi_has_owned_copy_free_null_and_stale_token_behavior",
                      RUNNER["group_entries"](REGISTRY, "plain")["aggregates"]["only"])

    def test_normal_origins_and_snapshot_refresh_are_runtime_owned(self):
        inventory = REPLAY["Inventory"]()
        refresh = runpy.run_path(str(ROOT / "scripts/regenerate-snapshot-fixtures.py"))
        self.assertEqual(refresh["FIXTURES"], ROOT / "runtime/tests/fixtures/snapshots")
        for paths in [inventory.origins, REPLAY["fixture_files"](), refresh["fixture_files"](),
                      refresh["PINNED"], refresh["compiler_origins"]()]:
            self.assertTrue(paths)
            self.assertFalse([p for p in paths if policy.paused(str(p.relative_to(ROOT)))])
        self.assertEqual(len([p for p in inventory.origins if refresh["FIXTURES"] in p.parents]), 14)
        for path in [*ROOT.glob("runtime/tests/**/*.rs"), *ROOT.glob("tests/compact/*.mjs"),
                     ROOT / "tests/compact-snapshot-lookups.sh"]:
            if not path.name.startswith("swift_"):
                self.assertFalse("sdk/swift/" in path.read_text(), str(path))
        paused = RUNNER["group_entries"](REGISTRY, "paused-hosts")
        for program, test, _ in refresh["exporters"](lambda *args, **kwargs: Path(".")):
            if program in paused:
                self.assertNotIn(test, paused[program].get("only", [test]))
                self.assertIn(test, (ROOT / f"runtime/tests/{program}.rs").read_text())

    def test_paused_receipts_and_checks_never_enter_active_replay(self):
        inventory = REPLAY["Inventory"]()
        self.assertEqual(len(policy.active(inventory.recipes["receiptChecks"])), 5)
        for key, entry in inventory.rows.items():
            self.assertFalse(any(map(policy.paused, inventory.checks(key))), key)
            self.assertFalse(any(map(policy.paused, inventory.bound_files(key))), key)
            self.assertFalse(any(map(policy.paused, entry["row"]["evidence"])), key)
        self.assertIn("compact_snapshot_lookups", inventory.checks("C-ADT-MAP-LOOKUP"))
        self.assertIn("public_address_callback_preserves_tag_and_both_arms",
                      inventory.checks("C-STDLIB-PUBLICADDRESS"))

    def test_swift_snapshot_statements_are_separate(self):
        inventory = REPLAY["Inventory"]()
        states = json.loads(REPLAY["STATUS"].read_bytes())["rows"]
        matrix = json.loads((COMPAT / "compact-feature-matrix.json").read_bytes())
        features = {r["id"]: r for r in matrix["features"]}
        for key in ("C-ADT-COUNTER-READ", "C-ADT-LIST-ITERATOR", "C-ADT-MAP-ITERATOR"):
            row = inventory.rows[key]["row"]
            self.assertNotEqual(row["status"], "paused")
            paused = row["pausedHosts"]
            self.assertEqual(paused["status"], "paused")
            self.assertTrue(paused["statement"].startswith("Swift "))
            feature = features[key]
            self.assertEqual(feature["pausedHosts"]["status"], "paused")
            self.assertEqual(feature["pausedHosts"]["statement"], paused["statement"])
            self.assertFalse(any(map(policy.paused, feature["observedEvidence"])))
            self.assertNotIn("swift", feature["notes"].lower())
            self.assertEqual(paused["profileSha256"], REPLAY["GATE"]["PROFILE_SHA"])
            self.assertTrue(paused["evidence"])
            self.assertTrue(all(map(policy.paused, paused["evidence"])))
            self.assertFalse(any(map(policy.paused, row["result"]["files"])))
            self.assertFalse(any(map(policy.paused, states[key]["receipts"])))
            self.assertIn("history", states[key])

    def test_row_selection_names_paused_scripts(self):
        inventory = REPLAY["Inventory"]()
        _, excluded = RUNNER["sort_checks"](inventory)
        self.assertEqual({k for k, v in excluded.items() if v == "paused-hosts"},
                         set(policy.GROUP["checks"]) - {"packaged_swift_snapshot_pages"})

    def test_acceptance_rejects_an_old_host_digest(self):
        gate = REPLAY["GATE"]
        row = REPLAY["Inventory"]().rows["C-ARTIFACT-HOST"]["row"]
        row["result"]["subjectSha256"] = gate["subject"](row)
        row["result"]["files"]["sdk/swift/Package.swift"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "counts paused host evidence"):
            gate["check_result"](row)

    def test_default_receipt_refresh_does_not_select_a_paused_pin(self):
        local = runpy.run_path(str(ROOT / "scripts/record-local-receipts.py"))
        selected = {}
        with patch.dict(local["main"].__globals__, record=selected.update), patch.object(sys, "argv", ["local"]):
            local["main"]()
        self.assertEqual(len(selected), 5)
        self.assertFalse(any(map(policy.paused, selected)))
        self.assertIn("docs/development/nested-fixed-byte-record-map-lookup-abi-receipt.json", selected)

    def test_upgrade_does_not_request_a_paused_receipt(self):
        upgrade = runpy.run_path(str(ROOT / "scripts/release/profile_upgrade.py"))
        scope = json.loads((ROOT / "scripts/release/scope.json").read_text())
        scalar = next(r for r in scope["operations"] if r["operation"].endswith("ScalarWitness.claim"))
        records = [{"operation": r["operation"], "k": r["k"],
                    "evidence": {"trustedObservation": [{"files": {s["file"]: "changed"}, "replay": s["replay"]}
                                                         for s in r["receipts"]], "modelAgreement": []}}
                   for r in (scope["operations"][0], scalar)]
        old = {"operations": records, "constructors": [], "compositions": [], "lifecycle": [],
               "hostArtifacts": [{**scope["hostArtifacts"][0], "hosts": {"swift": {}}, "sha256": "old"}]}
        affected = upgrade["affected_records"](old, {"ledger": {}}, None)
        self.assertEqual(len(affected), 2)
        self.assertIn("receipt", affected[0]["replays"])
        self.assertEqual(set(affected[1]["replays"]), {"build"})
        self.assertEqual(upgrade["cited"](old)["operation " + scalar["operation"]], [])

    def test_history_never_credits_a_host(self):
        inventory = REPLAY["Inventory"]()
        key = "C-ARTIFACT-HOST"
        row = inventory.rows[key]["row"]
        self.assertEqual(row["status"], "paused")
        states = json.loads(REPLAY["STATUS"].read_bytes())["rows"]
        self.assertFalse(REPLAY["is_accepted"](states[key]))
        self.assertFalse(REPLAY["is_accepted"](states["C-SDK-INTEGRATION"]))
        features = json.loads((COMPAT / "compact-feature-matrix.json").read_bytes())["features"]
        self.assertEqual(next(r for r in features if r["id"] == key)["noctiumStatus"], "paused")
        self.assertEqual(sum(len(r.get("pausedHostCases", [])) for r in features), 5)
        for feature in features:
            self.assertFalse(any(map(policy.paused, feature["observedEvidence"])), feature["id"])
        for name in ("C / C++", "Swift / Apple", "Kotlin / Android"):
            self.assertIn(f"| {name} | [paused](", (COMPAT / "comparison.md").read_text())
        self.assertIn("Swift, Kotlin and C/C++ hosts are [paused](docs/development/paused-hosts.md)",
                      (ROOT / "README.md").read_text())

    def test_only_node_tracks_the_scalar_state_pin(self):
        writer = runpy.run_path(str(ROOT / "scripts/proofs/write-scalar-states.py"))
        self.assertEqual(set(writer["COPIES"]), {"sdk/node/tests/localnet-replay.mjs"})
        self.assertEqual(len(writer["HOST_COPIES"]), 3)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in writer["HOST_COPIES"]:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("stale" if policy.paused(name) else (ROOT / name).read_text())
            with patch.dict(writer["differences"].__globals__, ROOT=root):
                self.assertEqual(writer["differences"](writer["STATES"]), {})
                node = next(iter(writer["COPIES"]))
                (root / node).write_text("stale")
                with self.assertRaisesRegex(SystemExit, node):
                    writer["differences"](writer["STATES"])

    def test_release_and_sdk_refresh_select_active_hosts(self):
        release = runpy.run_path(str(ROOT / "scripts/release/release_manifest.py"))
        self.assertEqual(set(release["HOSTS"]), {"rust", "node", "browser", "typescript"})
        self.assertIn("runtime/include/", release["HOSTS"]["node"])
        sdk = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-hosts.py"))
        self.assertEqual(sdk["LOCAL"], ["rust", "node"])
        reports = {p.stem for p in sdk["active_reports"]()}
        self.assertTrue({"node", "rust"} <= reports)
        self.assertFalse(reports & sdk["FORMAT"]["PAUSED"])
        self.assertEqual(sdk["FORMAT"]["PAUSED"], {"cpp", "android-emulator", "swift-macos",
                                                   "swift-ios-simulator"})
        self.assertTrue(policy.paused("docs/development/private-claim-hosts-all-2026-12-18.json"))
        self.assertFalse(policy.paused("runtime/include/noctium_native.h"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
