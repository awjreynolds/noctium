"""Check source-to-bundle identity without starting a local ledger."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from replay_build import compare_build
from replay_corpus import (
    CRASH_CLAIM, CRASH_NAME, EDITION, FINALITY, MAP_CRASH_NAME, NAMED_CRASH_NAME, PROCESSOR_CRASH_NAME,
    live_fields, retained_receipt_scenario, verify_replay_browser_adapter, verify_replay_node_adapter,
)
from replay_graph import (
    LIVE_GRAPH_OUTPUTS, LIVE_GRAPH_SDK, LIVE_GRAPH_SOURCES, checked_live_graph, verify_live_graph,
)


# Independent pins from the named-result build before worker reply handling changed.
NAMED_GRAPH_OUTPUTS = {
    "web/TypedWitness.ScalarWitness.claim.js": "3f941ba630d6442a39755432def537ec22edf359a37d12c2bd2d1109cc1da7f7",
    "web/app.js": "836a7174dfe43014bcbdd308d55b0e0c5bf3ff035cb4fa1dcc79c78ad5bc695e",
    "web/chunk-CKYIU37L.js": "8728b3f76dad54d87fbe4fc17b3ecfc8985bf6735ba2f39f1e3e254999f2ed18",
    "web/chunk-Q67BHH4Y.js": "ba410122299c1c19fd07edf300e6d561fc45d47c5d836078b3eadedf27a55060",
    "web/recover.js": "d5bacebff10ad776750d3ffe85739fba430b153630fc9d669a403365465240aa",
}
NAMED_GRAPH_SOURCES = {
    "application": "1d024b502d28df776c950c71b09b877b082af8b3eeddfbef5f854ca877e889a7",
    "binding": "3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d",
    "recovery": "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070",
}
NAMED_GRAPH_SDK = {
    "typescript/dist/binding.js": "c9a53bdebb62e41b14781030a825fcd793a3309633ff7abb07bbc28f3c49f0a0",
    "typescript/dist/index.js": "c798b3b954984ad8ef297f0eda456b6bf1ee8827da8f0b612679452991dea90a",
    "typescript/dist/transaction-host.d.ts": "e138e8409322b0b4bf09175a23f0ac9514b62946b12d6cbac8e0133e6d7f0e78",
    "typescript/dist/transaction-host.js": "5a5bce26580520b8b7b56dacbb4aeb2afba100f4b6eff935622f6a337122ddfd",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


class ReplayGraph(unittest.TestCase):
    def test_current_node_adapter_matches_replay_pin(self):
        adapter = Path(__file__).resolve().parents[2] / "node/transaction.mjs"
        verify_replay_node_adapter({"nodeAdapter": digest(adapter.read_bytes())})

    def test_current_browser_adapter_matches_replay_pin(self):
        sdk = Path(__file__).resolve().parents[2]
        typescript = sdk / "typescript"
        tools = typescript / "node_modules/.bin"
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            # Keep esbuild's source paths identical to the offline installed archive.
            package = Path("node_modules/@noctium/sdk")
            adapter = package / "web/transaction.mjs"
            (work / adapter.parent).mkdir(parents=True)
            shutil.copyfile(sdk / "web/transaction.mjs", work / adapter)
            subprocess.run([tools / "tsc", "-p", typescript / "tsconfig.json",
                            "--outDir", work / package / "typescript/dist"], check=True)
            output = "web/transaction.mjs"
            subprocess.run([tools / "esbuild", adapter, "--bundle", "--format=esm",
                            "--platform=browser", f"--outfile={output}", "--log-level=error"],
                           cwd=work, check=True)
            verify_replay_browser_adapter(work / output)

    def test_worker_reply_node_receipts(self):
        path = Path(__file__).resolve().parents[3] / "docs/development/sdk-worker-reply-node.json"
        raw = path.read_bytes()
        self.assertEqual(digest(raw), "4fb7773f429df1d78a23db763cabc14c7fa5aff128b0d118287087c00224ac9c")
        record = json.loads(raw, object_pairs_hook=FINALITY["unique"])
        self.assertIs(record["releaseCredit"], False)
        self.assertEqual(record["host"], "node")
        build = record["buildSha256"]
        verify_live_graph(build)
        self.assertEqual(build["scalarDevelopmentEdition"], EDITION["CURRENT_RECORD_PIN"])
        self.assertEqual(build["transactionHost"], LIVE_GRAPH_SDK["typescript/dist/transaction-host.js"])
        self.assertEqual(set(record["scenarios"]), {"normal", "lost"})
        probe = record["postCommitProbe"]
        self.assertEqual(probe["driverSha256"], "82cb221d21666f590eec4759689471b3a0cca9daf22042bc92385a555988a2c5")
        self.assertNotEqual(probe["driverSha256"], build["nodeWorker"])
        # Recreate the exact instrumented worker in isolation from the installed package.
        worker = Path(__file__).resolve().parents[2] / "node/tests/localnet-replay.mjs"
        self.assertEqual(digest(worker.read_bytes()), build["nodeWorker"])
        changes = Path(__file__).resolve().parent / "proof/lost-after-commit.patch"
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "lost-after-commit.mjs"
            subprocess.run(["patch", "-s", "-o", str(output), str(worker), str(changes)],
                           cwd=temp, check=True, stdin=subprocess.DEVNULL)
            self.assertEqual(digest(output.read_bytes()), probe["driverSha256"])
        prior = []
        for name, run in (record["scenarios"] | {"probe": probe}).items():
            if name != "probe":
                self.assertIs(run["interrupted"], name == "lost")
            rows = FINALITY["validate_continuation"](run["receipts"])
            FINALITY["after_start"](rows, run["start"])
            for row in rows.values():
                for other in prior:
                    self.assertNotEqual(row["contractAddress"], other["contractAddress"])
                    FINALITY["distinct_receipts"](row, other)
            prior.extend(rows.values())

    def test_crash_records_have_distinct_build_identities(self):
        checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
        names = (CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME)
        reports = {name: json.loads(checker["head_report"](name)) for name in names}
        operation = json.dumps(json.loads(checker["RECORD"].read_bytes())[0]["operationProfile"],
                               separators=(",", ":")).encode()
        for name, report in reports.items():
            with self.subTest(name=name):
                build = report["buildSha256"]
                selected, retained = retained_receipt_scenario(report)
                self.assertEqual(selected, name)
                self.assertIs(retained[CRASH_CLAIM], True)
                if name == NAMED_CRASH_NAME:
                    self.assertEqual(build["scalarDevelopmentEdition"], EDITION["NAMED_RESULT_RECORD_PIN"])
                    with patch.dict(LIVE_GRAPH_OUTPUTS, NAMED_GRAPH_OUTPUTS, clear=True), patch.dict(
                        LIVE_GRAPH_SDK, NAMED_GRAPH_SDK, clear=True
                    ), patch.dict(LIVE_GRAPH_SOURCES, NAMED_GRAPH_SOURCES, clear=True), patch.dict(
                        EDITION, CURRENT_RECORD_PIN=EDITION["NAMED_RESULT_RECORD_PIN"],
                        CURRENT_RECORD=EDITION["NAMED_RESULT_RECORD"]
                    ):
                        verify_live_graph(build)
                        fields = live_fields(report)
                        self.assertEqual(fields, {key: retained[key] for key in fields})
                    with self.assertRaisesRegex(ValueError, "unexpected live SDK application graph"):
                        verify_live_graph(build)
                    with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
                        live_fields(report)
                else:
                    with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
                        live_fields(report)
                    with self.assertRaisesRegex(ValueError, "unexpected live SDK application graph"):
                        verify_live_graph(build)

                profile = (build, report["protocolVersions"], report["toolVersions"], operation)
                result = compare_build(*profile, name=name)
                self.assertEqual(result["recordSha256"], checker["HEAD_REPORTS"][name])
                self.assertEqual(result["archiveSha256"], build["archive"])
                self.assertIs(result["liveLedgerRun"], False)
                for other in reports.keys() - {name}:
                    with self.subTest(other=other):
                        with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
                            retained_receipt_scenario(report, expected=other)
                        with self.assertRaisesRegex(ValueError, "replay differs from retained buildSha256"):
                            compare_build(*profile, name=other)

    def test_later_crashes_require_their_full_builds_and_termination_claims(self):
        checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
        historical = json.loads(checker["head_report"](CRASH_NAME))
        for name in (MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME):
            retained = json.loads(checker["head_report"](name))
            for field, replacement in {
                "scalarDevelopmentEdition": historical["buildSha256"]["scalarDevelopmentEdition"],
                "browserProvider": "0" * 64,
            }.items():
                changed = deepcopy(retained)
                changed["buildSha256"][field] = replacement
                with self.subTest(name=name, field=field), self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
                    retained_receipt_scenario(changed, expected=name)

            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
                retained_receipt_scenario(retained | {CRASH_CLAIM: 1}, expected=name)

    def test_retained_named_result_survives_live_edition_changes(self):
        checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
        retained = json.loads(checker["head_report"](NAMED_CRASH_NAME))
        with patch.dict(EDITION, CURRENT_RECORD_PIN=EDITION["FINALITY_RECORD_PIN"],
                        CURRENT_RECORD=EDITION["FINALITY_RECORD"]), patch.dict(
            LIVE_GRAPH_SDK, {"typescript/dist/binding.js": "0" * 64}
        ):
            self.assertEqual(retained_receipt_scenario(retained)[0], NAMED_CRASH_NAME)
            with self.assertRaises(ValueError):
                live_fields(retained)

    def test_live_evidence_requires_current_edition_and_graph(self):
        checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
        retained = json.loads(checker["head_report"](PROCESSOR_CRASH_NAME))
        historical_build = retained["buildSha256"]
        # Reuse the public receipt fields to exercise live validation without a ledger run.
        current_build = {name: pin for name, pin in historical_build.items() if not name.startswith("web/")}
        current_build.update(LIVE_GRAPH_SOURCES | LIVE_GRAPH_OUTPUTS)
        current_build.update(
            installedFiles=historical_build["installedFiles"] | LIVE_GRAPH_SDK,
            scalarDevelopmentEdition=EDITION["CURRENT_RECORD_PIN"],
            transactionHost=LIVE_GRAPH_SDK["typescript/dist/transaction-host.js"],
        )
        current = retained | {"buildSha256": current_build}
        expected = {key: retained[key] for key in (
            "publicReceipts", "startHeads", "toolVersions", "protocolVersions", "followupReceipts",
        )}
        self.assertEqual(live_fields(current), expected)
        verify_live_graph(current_build)

        old_edition = current_build | {
            "scalarDevelopmentEdition": historical_build["scalarDevelopmentEdition"],
        }
        verify_live_graph(old_edition)
        with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
            live_fields(current | {"buildSha256": old_edition})

        old_outputs = {name: pin for name, pin in historical_build.items() if name.startswith("web/")}
        old_graph = {
            name: pin for name, pin in current_build.items() if name not in LIVE_GRAPH_OUTPUTS
        } | old_outputs
        self.assertEqual(live_fields(current | {"buildSha256": old_graph}), expected)
        with self.assertRaisesRegex(ValueError, "unexpected live SDK application graph"):
            verify_live_graph(old_graph)

    def test_graph_binds_sources_and_installed_modules(self):
        inputs = dict(LIVE_GRAPH_SOURCES, installedFiles=LIVE_GRAPH_SDK)
        verify_live_graph(inputs | LIVE_GRAPH_OUTPUTS)
        for name in LIVE_GRAPH_SOURCES:
            changed = inputs | {name: "0" * 64}
            with self.subTest(source=name), self.assertRaisesRegex(ValueError, "unexpected live SDK application graph"):
                verify_live_graph(changed | LIVE_GRAPH_OUTPUTS)
        for name in LIVE_GRAPH_SDK:
            changed = inputs | {"installedFiles": LIVE_GRAPH_SDK | {name: "0" * 64}}
            with self.subTest(sdk=name), self.assertRaisesRegex(ValueError, "unexpected live SDK application graph"):
                verify_live_graph(changed | LIVE_GRAPH_OUTPUTS)

    def test_rehashing_tampered_outputs_does_not_make_them_reviewed(self):
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            (work / "web").mkdir()
            approved = {}
            for name in LIVE_GRAPH_OUTPUTS:
                contents = name.encode()
                (work / name).write_bytes(contents)
                approved[name] = digest(contents)
            manifest = work / "shared-outputs.json"
            manifest.write_text(json.dumps(approved))
            inputs = dict(LIVE_GRAPH_SOURCES, installedFiles=LIVE_GRAPH_SDK)
            with patch("replay_graph.LIVE_GRAPH_OUTPUTS", approved):
                self.assertEqual(checked_live_graph(work, inputs), approved)
                for name in approved:
                    with self.subTest(output=name):
                        path = work / name
                        original = path.read_bytes()
                        changed = original + b"\n// Changed output"
                        try:
                            path.write_bytes(changed)
                            with self.assertRaisesRegex(ValueError, "shared client changed after bundling"):
                                checked_live_graph(work, inputs)
                            manifest.write_text(json.dumps(approved | {name: digest(changed)}))
                            with self.assertRaisesRegex(ValueError, "unexpected live SDK application graph"):
                                checked_live_graph(work, inputs)
                        finally:
                            path.write_bytes(original)
                            manifest.write_text(json.dumps(approved))
                self.assertEqual(checked_live_graph(work, inputs), approved)


if __name__ == "__main__":
    unittest.main()
