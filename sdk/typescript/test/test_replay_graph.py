"""Check source-to-bundle identity without starting a local ledger."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

from replay_build import compare_build
from replay_corpus import (
    CRASH_CLAIM, CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, live_fields, retained_receipt_scenario,
)
from replay_graph import (
    LIVE_GRAPH_OUTPUTS, LIVE_GRAPH_SDK, LIVE_GRAPH_SOURCES, checked_live_graph, verify_live_graph,
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


class ReplayGraph(unittest.TestCase):
    def test_crash_records_have_distinct_build_identities(self):
        checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
        names = (CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME)
        reports = {name: json.loads(checker["head_report"](name)) for name in names}
        operation = json.dumps(json.loads(checker["RECORD"].read_bytes())[0]["operationProfile"],
                               separators=(",", ":")).encode()
        with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
            live_fields(reports[CRASH_NAME])

        for name, report in reports.items():
            with self.subTest(name=name):
                build = report["buildSha256"]
                selected, retained = retained_receipt_scenario(report)
                self.assertEqual(selected, name)
                self.assertIs(retained[CRASH_CLAIM], True)
                if name in {MAP_CRASH_NAME, PROCESSOR_CRASH_NAME}:
                    self.assertEqual(live_fields(report), {
                        key: retained[key] for key in (
                            "publicReceipts", "startHeads", "toolVersions", "protocolVersions", "followupReceipts",
                        )
                    })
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

    def test_map_and_processor_crashes_require_their_full_builds_and_termination_claims(self):
        checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
        historical = json.loads(checker["head_report"](CRASH_NAME))
        for name in (MAP_CRASH_NAME, PROCESSOR_CRASH_NAME):
            current = json.loads(checker["head_report"](name))
            for field, replacement in {
                "scalarDevelopmentEdition": historical["buildSha256"]["scalarDevelopmentEdition"],
                "browserProvider": "0" * 64,
            }.items():
                changed = deepcopy(current)
                changed["buildSha256"][field] = replacement
                with self.subTest(name=name, field=field), self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
                    retained_receipt_scenario(changed, expected=name)

            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
                retained_receipt_scenario(current | {CRASH_CLAIM: 1}, expected=name)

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
