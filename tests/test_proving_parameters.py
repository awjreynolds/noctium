import hashlib
import io
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = str(ROOT / "scripts/proving_parameters.py")
PARAMETERS = runpy.run_path(SCRIPT)
SMALLER = re.compile(r"bls_midnight_2p[5-8]\b|midnight-srs-2p[5-8]\b|verified-params/ledger-")
FOLDERS = ("scripts", "sdk", ".github")
SUFFIXES = {".py", ".sh", ".mjs", ".yml", ".json", ".md"}
FEE_PIN = re.compile(r'(?i:dust_?srs(?:_?sha256)?)\b[^;,]{0,40}?["\']([0-9a-f]{64})["\']')


class ProvingParametersTest(unittest.TestCase):
    def test_hand_checks_require_an_explicit_offline_directory(self):
        with tempfile.TemporaryDirectory() as folder, mock.patch.dict(os.environ, HOME=folder):
            for name in ("MIDNIGHT_PP", "XDG_CACHE_HOME"):
                os.environ.pop(name, None)
            with self.assertRaisesRegex(ValueError, "set MIDNIGHT_PP"):
                PARAMETERS["offline_environment"]()
            result = subprocess.run(["node", ROOT / "tests/private-claim-lowering-checker.mjs",
                                     "absent.zkir", "absent-cli"], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("set MIDNIGHT_PP", result.stderr)
            os.environ.update(MIDNIGHT_PP=folder, MIDNIGHT_PARAM_SOURCE="https://example.invalid")
            env = PARAMETERS["offline_environment"]()
            self.assertEqual(env["MIDNIGHT_PP"], str(Path(folder).resolve()))
            self.assertEqual(env["MIDNIGHT_PARAM_SOURCE"], "file:///unavailable/")

    def test_a_key_uses_at_least_the_smallest_published_degree(self):
        self.assertEqual([PARAMETERS["key_degree"](k) for k in (6, 8, 9, 13)], [9, 9, 9, 13])

    def test_no_script_or_workflow_names_a_smaller_file_or_an_old_folder(self):
        named = [f"{path.relative_to(ROOT)}: {match.group()}"
                 for folder in FOLDERS for path in (ROOT / folder).rglob("*")
                 if path.suffix in SUFFIXES and "node_modules" not in path.parts and path.is_file()
                 for match in SMALLER.finditer(path.read_text(errors="replace"))]
        self.assertEqual(named, [])

    def test_every_host_names_the_parameters_of_the_fee_circuit(self):
        named = {str(path.relative_to(ROOT)): FEE_PIN.findall(path.read_text())
                 for folder in ("runtime/src", "runtime/examples", "sdk/node/tests")
                 for path in (ROOT / folder).rglob("*")
                 if path.suffix in {".rs", ".mjs"} and "node_modules" not in path.parts}
        named = {path: pins for path, pins in named.items() if pins}
        self.assertLessEqual({"runtime/examples/sdk_private_claim_localnet.rs",
                              "runtime/src/localnet/staged_upgrade_node.rs"}, named.keys())
        self.assertEqual({pin for pins in named.values() for pin in pins}, {PARAMETERS["SRS"][12]})

    def test_a_missing_or_changed_file_is_named(self):
        content = b"published parameters"
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            expected = (*(f"bls_midnight_2p{k}" for k in PARAMETERS["SRS"]),
                        *PARAMETERS["DUST"], *PARAMETERS["ZSWAP"])
            pins = {k: hashlib.sha256(content).hexdigest() for k in expected}
            for file in expected:
                (folder / file).parent.mkdir(parents=True, exist_ok=True)
                (folder / file).write_bytes(content)
            scope = PARAMETERS["wrong_files"].__globals__
            degrees = {k: pins[f"bls_midnight_2p{k}"] for k in PARAMETERS["SRS"]}
            with mock.patch.dict(scope, SRS=degrees, DUST={k: pins[k] for k in PARAMETERS["DUST"]},
                                 ZSWAP={k: pins[k] for k in PARAMETERS["ZSWAP"]}):
                self.assertEqual(PARAMETERS["wrong_files"](folder), [])
                (folder / "zswap/11/sign.prover").write_bytes(content + b"!")
                (folder / "dust/11/spend.bzkir").write_bytes(b"")
                (folder / "bls_midnight_2p12").unlink()
                self.assertEqual(PARAMETERS["wrong_files"](folder), [
                    "bls_midnight_2p12", "dust/11/spend.bzkir", "zswap/11/sign.prover"])

    def test_the_program_fails_and_names_the_files(self):
        with tempfile.TemporaryDirectory() as folder:
            found = subprocess.run([sys.executable, "-B", SCRIPT, folder],
                                   capture_output=True, text=True, check=False)
        self.assertEqual(found.returncode, 1)
        self.assertRegex(found.stderr, r"^missing or changed: bls_midnight_2p9, .*sign\.verifier")

    def test_a_fetched_file_replaces_the_old_one_only_with_the_pinned_content(self):
        published = {"midnight-srs-2p9": b"nine", "dust/11/spend.prover": b"dust"}
        asked = []

        def urlopen(url, timeout):
            asked.append(url)
            return io.BytesIO(published[url.removeprefix("https://srs.midnight.network/")])

        scope = PARAMETERS["fetch"].__globals__
        pins = {"SRS": {9: hashlib.sha256(b"nine").hexdigest()}, "ZSWAP": {},
                "DUST": {"dust/11/spend.prover": hashlib.sha256(b"dust").hexdigest()}}
        with tempfile.TemporaryDirectory() as name, \
                mock.patch.dict(scope, pins, urlopen=urlopen), \
                mock.patch("sys.argv", ["proving_parameters.py", "--fetch", name]):
            folder = Path(name)
            (folder / "bls_midnight_2p9").write_bytes(b"old")
            published["midnight-srs-2p9"] = b"another"
            self.assertRaisesRegex(ValueError, "2p9 does not have the pinned content",
                                   PARAMETERS["main"])
            self.assertEqual((folder / "bls_midnight_2p9").read_bytes(), b"old")
            published["midnight-srs-2p9"] = b"nine"
            PARAMETERS["main"]()
            self.assertEqual(PARAMETERS["wrong_files"](folder), [])
            asked.clear()
            PARAMETERS["main"]()
            self.assertEqual(asked, [])


if __name__ == "__main__":
    unittest.main()
