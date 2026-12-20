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
from replay_corpus import CRASH_NAME, ROOT, live_fields, retained_receipt_fields
from replay_graph import (
    LIVE_GRAPH_OUTPUTS, LIVE_GRAPH_SDK, LIVE_GRAPH_SOURCES, checked_live_graph, verify_live_graph,
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


class ReplayGraph(unittest.TestCase):
    def test_current_edition_does_not_qualify_as_retained_crash(self):
        checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
        retained = json.loads(checker["head_report"](CRASH_NAME))
        retained_fields = retained_receipt_fields(retained, expected=CRASH_NAME)
        with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
            live_fields(retained)

        current = deepcopy(retained)
        build = current["buildSha256"]
        for name in tuple(build):
            if name.startswith("web/"):
                del build[name]
        build.update(LIVE_GRAPH_OUTPUTS)
        build["scalarDevelopmentEdition"] = digest((ROOT / "docs/development/sdk-scalar-edition-map.json").read_bytes())
        build["installedFiles"].update(LIVE_GRAPH_SDK)
        build["transactionHost"] = LIVE_GRAPH_SDK["typescript/dist/transaction-host.js"]
        self.assertEqual(live_fields(current), {
            key: retained_fields[key] for key in (
                "publicReceipts", "startHeads", "toolVersions", "protocolVersions", "followupReceipts",
            )
        })
        verify_live_graph(build)
        with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
            retained_receipt_fields(current, expected=CRASH_NAME)

        operation = json.dumps(json.loads(checker["RECORD"].read_bytes())[0]["operationProfile"],
                               separators=(",", ":")).encode()
        with self.assertRaisesRegex(ValueError, "replay differs from retained buildSha256"):
            compare_build(build, current["protocolVersions"], current["toolVersions"], operation)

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
