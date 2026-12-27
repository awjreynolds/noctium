"""Check source-to-bundle identity without starting a local ledger."""
import hashlib
import re
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from replay_corpus import EDITION, live_fields, verify_replay_browser_adapter, verify_replay_node_adapter
from replay_graph import (
    LIVE_GRAPH_OUTPUTS, LIVE_GRAPH_SDK, LIVE_GRAPH_SOURCES, checked_live_graph, verify_live_graph,
)
import synthetic_run as synthetic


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

    def test_post_commit_probe_applies_to_the_current_worker(self):
        worker = Path(__file__).resolve().parents[2] / "node/tests/localnet-replay.mjs"
        changes = Path(__file__).resolve().parent / "proof/lost-after-commit.patch"
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp) / "lost-after-commit.mjs"
            patched = subprocess.run(["patch", "-F", "0", "-o", str(output), str(worker), str(changes)],
                                     cwd=temp, capture_output=True, text=True, stdin=subprocess.DEVNULL)
            self.assertEqual(patched.returncode, 0, patched.stdout + patched.stderr)
            subprocess.run(["node", "--check", output], check=True)
            # The probe must commit for real, keep that reply and then lose it.
            self.assertEqual(output.read_text().count(
                "              async submit(options) {\n"
                "                committedReply = await attempt.transaction.submit(options);\n"
                '                throw Error("lost worker channel after commit");\n'
                "              },\n"), 1)

    def test_live_evidence_requires_current_edition_and_graph(self):
        run = synthetic.summary()
        self.assertEqual(live_fields(run), {key: run[key] for key in (
            "publicReceipts", "startHeads", "toolVersions", "protocolVersions", "followupReceipts")})
        verify_live_graph(run["buildSha256"])
        with patch.dict(EDITION, CURRENT_RECORD_PIN="0" * 64), \
                self.assertRaisesRegex(ValueError, "invalid SDK audit corpus: scalarDevelopmentEdition$"):
            live_fields(run)
        run["buildSha256"]["scalarDevelopmentEdition"] = "0" * 64
        verify_live_graph(run["buildSha256"])
        with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus: scalarDevelopmentEdition$"):
            live_fields(run)

    def test_graph_binds_sources_and_installed_modules(self):
        inputs = dict(LIVE_GRAPH_SOURCES, installedFiles=LIVE_GRAPH_SDK)
        verify_live_graph(inputs | LIVE_GRAPH_OUTPUTS)
        for name in LIVE_GRAPH_SOURCES:
            changed = inputs | {name: "0" * 64}
            with self.subTest(source=name), self.assertRaisesRegex(ValueError, rf"^unexpected live SDK application graph: {re.escape(name)}$"):
                verify_live_graph(changed | LIVE_GRAPH_OUTPUTS)
        for name in LIVE_GRAPH_SDK:
            changed = inputs | {"installedFiles": LIVE_GRAPH_SDK | {name: "0" * 64}}
            with self.subTest(sdk=name), self.assertRaisesRegex(ValueError, rf"^unexpected live SDK application graph: {re.escape(name)}$"):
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
                            with self.assertRaisesRegex(ValueError, rf"^unexpected live SDK application graph: {re.escape(name)}$"):
                                checked_live_graph(work, inputs)
                        finally:
                            path.write_bytes(original)
                            manifest.write_text(json.dumps(approved))
                self.assertEqual(checked_live_graph(work, inputs), approved)


if __name__ == "__main__":
    unittest.main()
