"""Check tool capture and retained validation without launching SDK builds or a browser."""
import json
from pathlib import Path
import subprocess
import tomllib
import unittest
from unittest.mock import patch

import replay_versions as versions


class VersionTests(unittest.TestCase):
    record = {
        "scope": "replay-environment", "node": "24.14.1", "platform": "darwin", "arch": "arm64",
        "python": "3.15.1", "npm": "11.11.0", "chrome": "159.0.8154.110",
        "typescript": "5.9.3", "esbuild": "0.28.2", "wasmBindgen": "0.2.130",
        "cargo": "1.100.0", "rustc": "1.100.0", "lean": "4.35.0",
    }

    def test_repository_pins(self):
        root = versions.ROOT
        packages = json.loads((root / "sdk/typescript/package-lock.json").read_bytes())["packages"]
        rust = tomllib.loads((root / "runtime/rust-toolchain.toml").read_text())["toolchain"]["channel"]
        wasm = tomllib.loads((root / "runtime/web/Cargo.toml").read_text())["dependencies"]["wasm-bindgen"]
        self.assertEqual((root / "lean-toolchain").read_text().strip(), "leanprover/lean4:v" + versions.PINNED["lean"])
        self.assertEqual(rust, versions.PINNED["rustc"])
        self.assertEqual(rust, versions.PINNED["cargo"])
        self.assertEqual(wasm, "=" + versions.PINNED["wasmBindgen"])
        for tool in ("typescript", "esbuild"):
            self.assertEqual(packages["node_modules/" + tool]["version"], versions.PINNED[tool])

    def test_offline_record(self):
        with patch.object(subprocess, "run", side_effect=AssertionError("unexpected tool invocation")):
            self.assertEqual(versions.validate_versions(self.record), self.record)
        for name in self.record:
            missing = self.record.copy()
            del missing[name]
            for invalid in (missing, {**self.record, name: True}, {**self.record, name: "private-marker"}):
                reason = "fields" if invalid is missing else f"{name} type" if invalid[name] is True else name
                with self.subTest(field=name), self.assertRaisesRegex(ValueError, f"^invalid SDK replay tool versions: {reason}$"):
                    versions.validate_versions(invalid)
        for changed in [{"extra": "unreviewed"}, {"node": "23.14.1"}, {"python": "3.10.9"},
                        {"chrome": "159.0.8154"}, {"npm": "11.011.0"}, {"node": "24.14.1\n"},
                        *[{key: "9.9.9"} for key in versions.PINNED]]:
            name = next(iter(changed))
            reason = {"extra": "fields", "python": "python minimum"}.get(name, name)
            with (
                self.subTest(change=changed),
                self.assertRaisesRegex(ValueError, f"^invalid SDK replay tool versions: {reason}$"),
            ):
                versions.validate_versions({**self.record, **changed})

    @patch.dict("os.environ", {"CHROME": "/private-marker/Google Chrome"})
    def test_normalized_probes(self):
        outputs = {
            "node": "24.14.1 darwin arm64", "npm": "11.11.0",
            "lean": "Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7, Release)",
            "wasm-bindgen": "wasm-bindgen 0.2.130", "esbuild": "0.28.2", "tsc": "Version 5.9.3",
            "Google Chrome": "Google Chrome 159.0.8154.110 ",
            "cargo": "cargo 1.100.0 (3acc79c0c 2026-11-05)",
            "rustc": "rustc 1.100.0 (0ef1bc386 2026-11-09)",
        }

        def run(command, **settings):
            self.assertTrue(settings["capture_output"] and settings["check"] and settings["timeout"])
            name = Path(command[0]).name
            if name in ("tsc", "esbuild"):
                self.assertEqual(command[0], versions.BIN / name)
            if name in ("rustc", "cargo"):
                self.assertEqual(command[1], "+1.100.0")
            return subprocess.CompletedProcess(command, 0, (outputs[name] + "\n").encode(), b"private-marker")

        with patch.object(subprocess, "run", side_effect=run), patch.object(versions.sys, "version_info", (3, 15, 1)):
            self.assertEqual(versions.capture_versions(), self.record)

    def test_failed_probe_redacts_details(self):
        marker = "private-marker"
        for failure in [OSError(marker), subprocess.TimeoutExpired(marker, 20),
                        subprocess.CalledProcessError(1, marker, stderr=marker)]:
            with patch.object(subprocess, "run", side_effect=failure), self.assertRaisesRegex(
                    ValueError, "unavailable or invalid SDK replay tool: npm") as error:
                versions._probe("npm", ["npm", "--version"], versions.VERSION)
            self.assertNotIn(marker, str(error.exception))
        for stdout in (b"11.11.0\nprivate-marker", b"\xff", b""):
            with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, stdout)), \
                    self.assertRaisesRegex(ValueError, "^unavailable or invalid SDK replay tool: npm$"):
                versions._probe("npm", ["npm", "--version"], versions.VERSION)


if __name__ == "__main__":
    unittest.main()
