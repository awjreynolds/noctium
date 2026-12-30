"""Check which build a live run accepts, without building the SDK or starting a ledger."""
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import replay_build
import replay_corpus

PINS = {name: hashlib.sha256(name.encode()).hexdigest() for name in replay_build.pair_builds.RUNS["scalar-sdk"]}
PINS.update({name: "f" * 64 for name in replay_build.PACKED})
PINS["installedFiles"] = dict.fromkeys(replay_build.PACKED.values(), "f" * 64)


class ReplayBuild(unittest.TestCase):
    def compare(self, recorded, *, pins=PINS, protocols=replay_build.PROTOCOLS, operation=b"op"):
        with tempfile.TemporaryDirectory() as directory:
            record = Path(directory) / "builds.json"
            record.write_text(json.dumps({"scalar-sdk": recorded}))
            with patch.object(replay_build.pair_builds, "RECORD", record), \
                    patch.object(replay_build, "OPERATION_SHA256", hashlib.sha256(b"op").hexdigest()):
                return replay_build.compare_build(pins, protocols, operation)

    def test_the_build_must_equal_the_two_recorded_builds(self):
        recorded = {name: PINS[name] for name in replay_build.pair_builds.RUNS["scalar-sdk"]}
        self.assertEqual(self.compare(recorded), recorded)
        with self.assertRaisesRegex(ValueError, "no reviewed archive"):
            self.compare(None)
        for name in recorded:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "scalar-sdk has " + name):
                self.compare({**recorded, name: "0" * 64})
            with self.subTest(missing=name), self.assertRaisesRegex(ValueError, "no reviewed " + name):
                self.compare({key: pin for key, pin in recorded.items() if key != name})

    def test_a_build_outside_its_archive_or_contract_is_refused(self):
        recorded = {name: PINS[name] for name in replay_build.pair_builds.RUNS["scalar-sdk"]}
        for name in replay_build.PACKED:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "differ from the archive"):
                self.compare(recorded, pins={**PINS, name: "0" * 64})
        for key, value in (("abiVersion", True), ("sdkVersion", 2)):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "protocol versions"):
                self.compare(recorded, protocols={**replay_build.PROTOCOLS, key: value})
        with self.assertRaisesRegex(ValueError, "operation profile"):
            self.compare(recorded, operation=b"other")

    def test_every_input_has_a_pin_or_a_recorded_build(self):
        from replay_corpus import PUBLIC, REPLAY_BOOTSTRAP, REPLAY_WORKERS
        from replay_graph import LIVE_GRAPH_OUTPUTS, LIVE_GRAPH_SOURCES
        checked = {"browserAdapter", "nodeAdapter", "clientDescriptor", "proofParameters",
                   "scalarDevelopmentEdition", "sdkBoundaryReport"}
        pinned = {*REPLAY_WORKERS, *LIVE_GRAPH_SOURCES, *LIVE_GRAPH_OUTPUTS, *replay_build.PACKED,
                  *replay_build.pair_builds.RUNS["scalar-sdk"], *checked}
        self.assertEqual(PUBLIC - pinned, set())
        self.assertEqual(pinned - PUBLIC, {name for name in LIVE_GRAPH_OUTPUTS if "chunk-" in name})
        self.assertTrue(PUBLIC.isdisjoint(REPLAY_BOOTSTRAP))

    def test_build_identity_requires_the_reviewed_page_and_controller(self):
        source = replay_build.root
        library = "libnoctium_runtime.dylib" if sys.platform == "darwin" else "libnoctium_runtime.so"
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            package = "node_modules/@noctium/sdk"
            for name in (
                "sdk.tgz", "native.mjs", "replay-worker.mjs", "scalar-fixture.mjs", "app.ts", "recover.ts",
                "TypedWitness.ScalarWitness.claim.ts",
                "web/noctium_witness_bg.wasm", "web/noctium_witness.js", "web/witness-smoke.js", "web/scalar-fixture.mjs",
                "web/browser-localnet.js", "web/client.json", "web/srs", f"{package}/node/proof-worker.mjs",
                f"{package}/web/proof-worker.mjs", f"{package}/node/transaction.mjs",
                f"{package}/node/noctium_node.node", f"{package}/typescript/dist/transaction.js",
                f"{package}/typescript/dist/transaction-host.js", "examples/sdk_scalar_receipt_audit",
                "examples/browser_localnet_provider", library,
            ):
                (work / name).parent.mkdir(parents=True, exist_ok=True)
                (work / name).touch()
            shutil.copyfile(source / "docs/development/sdk-boundaries.json", work / "sdk-boundaries.json")
            page, controller = work / "web/witness-smoke.html", work / "sdk/web/tests/run-localnet.py"
            controller.parent.mkdir(parents=True)
            original = runpy.run_path(str(source / "tests/pending_inputs.py"))["test_input"]
            page.write_bytes(original("sdk/typescript/test/replay_corpus.py", "sdk/web/tests/witness-smoke.html",
                                      replay_corpus.REPLAY_BOOTSTRAP["browserBootstrap"]))
            controller.write_bytes(original("sdk/typescript/test/replay_corpus.py", "sdk/web/tests/run-localnet.py",
                                            replay_corpus.REPLAY_BOOTSTRAP["browserController"]))
            with (
                patch.object(replay_build, "root", work),
                patch.object(replay_build, "verify_archive", return_value={}),
                patch.object(replay_build, "verify_replay_workers"),
                patch.object(replay_build, "verify_replay_node_adapter"),
                patch.object(replay_build, "verify_replay_browser_adapter", return_value=""),
            ):
                # The reviewed files pass. The empty client is then the first thing refused.
                with self.assertRaisesRegex(ValueError, "changed client or proving inputs"):
                    replay_build.build_identity(work, work)
                for file in (page, controller):
                    reviewed = file.read_bytes()
                    file.write_bytes(reviewed + b"\n")
                    with self.subTest(changed=file.name), self.assertRaisesRegex(
                        ValueError, "unexpected browser restart controller"
                    ):
                        replay_build.build_identity(work, work)
                    file.write_bytes(reviewed)

    def test_the_script_takes_no_argument(self):
        script = Path(__file__).with_name("describe-replay-build.sh")
        result = subprocess.run(["bash", script, "--record"], capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn("usage:", result.stderr)


if __name__ == "__main__":
    unittest.main()
