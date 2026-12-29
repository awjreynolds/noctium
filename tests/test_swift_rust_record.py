"""Exercise the recorder of the Swift and Rust replay on synthetic outputs of one run."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
record = runpy.run_path(str(ROOT / "scripts/proofs/record-swift-rust-k7.py"))
SCOPE = record["finish"].__globals__
Compiler = record["COMMITTED_COMPILER"].__globals__["Compiler"]
ReplayError = record["ReplayError"]
TARGET = (ROOT / record["TARGET"]).read_bytes()
COMMIT, COMPILER = "2" * 40, "1" * 64
PARTS = {"circuit": b"circuit", "plan": b"plan", "witnessControl": b"control",
         "verifierKey": b"key", "profile": TARGET}
CASES = {"proof": "WitnessSessionTests testProof", "transaction": "WitnessHandoffTests testStale"}


def sha256(value):
    return hashlib.sha256(value).hexdigest()


class SwiftRustRecord(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.run_directory = Path(folder.name) / "run"
        self.output = Path(folder.name) / "record.json"
        self.bundle = self.run_directory / "fixture/bundle"
        self.bundle.mkdir(parents=True)
        for role, value in PARTS.items():
            (self.bundle / role).write_bytes(value)
        self.manifest()
        (self.run_directory / "fixture/srs").write_bytes(b"srs")
        for mode, case in CASES.items():
            archive = self.run_directory / mode / record["ARCHIVE"]
            archive.parent.mkdir(parents=True)
            archive.write_bytes(mode.encode())
            (self.run_directory / f"{mode}.log").write_text(
                f"Test Case '-[NoctiumTests.{case}]' started.\n"
                f"report Test Case '-[NoctiumTests.{case}]' passed (1.0 seconds).\n")
        (self.run_directory / "statement.json").write_text(
            json.dumps({"intent": {"publicIntentSha256": "3" * 64}}))
        self.report = {
            "result": "14", "bundleManifestSha256": sha256(
                (self.bundle / "manifest.json").read_bytes()),
            "proofParametersSha256": sha256(b"srs"), "swiftIntentSha256": "3" * 64,
            "publicStatementFields": 22, **dict.fromkeys(record["REJECTED"], True)}
        self.log()
        self.commit, self.compiler = COMMIT, COMPILER

    def manifest(self, profile=record["PROFILE"], compiler=COMPILER, target=TARGET):
        (self.bundle / "profile").write_bytes(target)
        entries = [{"role": role, "path": role, "sha256": sha256((self.bundle / role).read_bytes())}
                   for role in PARTS]
        name = record["SCALAR"].source
        source = (ROOT / name).read_bytes()
        path = self.bundle / "source" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(source)
        entries.append(dict(role="source", name=name, path="source/" + name, size=len(source), sha256=sha256(source)))
        (self.bundle / "manifest.json").write_text(json.dumps(
            {"profile": profile, "entries": entries, "compiler": {"sourceDigest": compiler}}))

    def log(self, *reports, passed="ok"):
        lines = [json.dumps(report) for report in reports or (self.report,)]
        (self.run_directory / "rust.log").write_text("\n".join(
            [*lines, f"test {record['RUST_CASE']} ... {passed}", ""]))

    def step(self, name):
        tools = {**record["REPLAY"], "committed_revision": lambda records=(): self.commit}
        with patch.dict(SCOPE, REPLAY=tools, tool=lambda *command: " ".join(command),
                        COMMITTED_COMPILER=lambda root: Compiler(self.compiler, "4" * 40, None)):
            record[name](self.run_directory, self.output)

    def refuse(self, message, step="finish"):
        with self.assertRaisesRegex(ReplayError, message):
            self.step(step)
        self.assertFalse(self.output.exists())

    def test_the_record_names_commit_compiler_digest_and_target(self):
        self.step("begin")
        self.step("finish")
        value = json.loads(self.output.read_text())
        self.assertEqual((value["commit"], value["compilerDigest"]), (COMMIT, COMPILER))
        self.assertEqual(value["target"], {"profile": record["PROFILE"], "sha256": sha256(TARGET)})
        self.assertEqual(value["sourceSha256"], sha256((ROOT / record["SCALAR"].source).read_bytes()))
        self.assertEqual(value["circuitSha256"], sha256(b"circuit"))
        self.assertEqual(value["verifierKeySha256"], sha256(b"key"))
        self.assertEqual(value["swiftArchiveSha256"],
                         {mode: sha256(mode.encode()) for mode in CASES})
        self.assertEqual(value["swiftCases"], sorted(f"-[NoctiumTests.{case}]"
                                                     for case in CASES.values()))
        self.assertEqual(value["result"], self.report)

    def test_a_bundle_of_another_compiler_target_or_content_is_refused(self):
        self.manifest(compiler="5" * 64)
        self.refuse("compiler 5+ made the bundle", "begin")
        self.manifest(profile="midnight-ledger-9-zkir-3.2.1")
        self.refuse("not for the target", "begin")
        self.manifest(target=b"{}")
        self.refuse("not for the target", "begin")
        self.manifest()
        (self.bundle / "circuit").write_bytes(b"altered")
        self.refuse("circuit differs from its manifest", "begin")
        self.assertFalse((self.run_directory / "identity.json").exists())

    def test_a_checkout_that_changes_during_the_run_leaves_no_record(self):
        self.step("begin")
        self.commit = "6" * 40
        self.refuse("began with another commit")
        self.commit = COMMIT
        (self.run_directory / "fixture/srs").write_bytes(b"other")
        self.refuse("began with another proofParametersSha256")

    def test_a_report_of_another_run_or_without_a_refusal_is_refused(self):
        self.step("begin")
        for name in ("bundleManifestSha256", "proofParametersSha256"):
            with self.subTest(name=name):
                self.log({**self.report, name: "7" * 64})
                self.refuse(f"names another {name}")
        self.log({**self.report, "swiftIntentSha256": "7" * 64})
        self.refuse("another Swift intent")
        for name in record["REJECTED"]:
            with self.subTest(name=name):
                self.log({**self.report, name: "true"})
                self.refuse(f"no refusal for {name}")

    def test_each_host_must_have_passed_with_one_report(self):
        self.step("begin")
        self.log(passed="FAILED")
        self.refuse("one passing")
        self.log(self.report, self.report)
        self.refuse("one passing")
        self.log()
        (self.run_directory / "transaction.log").write_text("Test Case '-[A b]' failed\n")
        self.refuse("no Swift case passed in transaction.log")

    def test_only_the_record_itself_may_differ_from_the_commit(self):
        asked = []
        tools = {**record["REPLAY"], "committed_revision": lambda records=(): asked.append(records)}
        with patch.dict(SCOPE, REPLAY=tools):
            record["revision"](ROOT / "docs/development/new.json")
            record["revision"](self.output)
        self.assertEqual(asked, [("docs/development/new.json",), ()])

    def test_the_replay_starts_and_ends_the_record_around_both_hosts(self):
        script = (ROOT / "scripts/proofs/replay-swift-rust-k7.sh").read_text()
        steps = [script.index(text) for text in (
            "stage_scalar_fixture.py", "record-swift-rust-k7.py begin",
            "\nrun_swift_cases proof", "cargo +1.100.0 test", "\nrun_swift_cases transaction",
            "record-swift-rust-k7.py finish")]
        self.assertEqual(steps, sorted(steps))
        for name in ("rust.log", "statement.json"):
            self.assertRegex(script, re.escape(f"$scratch/{name}"))

    def test_a_missing_record_folder_stops_the_replay_before_the_run(self):
        missing = self.run_directory / "missing" / "record.json"
        done = subprocess.run(
            ["bash", ROOT / "scripts/proofs/replay-swift-rust-k7.sh", "--record", missing,
             self.run_directory / "no-fixture"],
            capture_output=True, text=True, check=False, timeout=60)
        self.assertNotEqual(done.returncode, 0)
        self.assertEqual(done.stdout, "")
        self.assertIn(f"cd: {missing.parent}: No such file or directory", done.stderr)
        self.assertNotIn("no-fixture", done.stderr)


if __name__ == "__main__":
    unittest.main()
