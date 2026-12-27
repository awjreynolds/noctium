"""Test the command that checks new SDK readbacks and the command that renews the records."""
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = runpy.run_path(str(ROOT / "tests/sdk_readback_checkout.py"))
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-named-sdk-readbacks.py"))
WRITE = runpy.run_path(str(ROOT / "scripts/proofs/write-sdk-readbacks.py"))
COUNTS = FIXTURE["COUNTS"]
SCRIPTS = {
    "check-sdk-constructor-conformance.py": ("sdk-constructor-readback.json",),
    "check-sdk-inspect-readback.py": ("sdk-inspect-readback.json",),
    "check-sdk-scalar-readback.py": ("sdk-scalar-readback.json",),
    "check-sdk-pair-readback.py": ("sdk-pair-witness-readback.json",
                                   "sdk-pair-arguments-readback.json"),
    "check-sdk-caller-readback.py": ("sdk-caller-readback.json",),
}


class CommandProcesses(unittest.TestCase):
    def test_waiting_records_match_the_full_replay(self):
        coverage = CHECK["COVERAGE"]
        names = {Path(spec["RUNTIME"]).name for spec in coverage["READBACKS"]}
        names.update(Path(coverage[k]["REPLAY_RECEIPT"]).name for k in ("REGISTRATION", "PAIR_REGISTRATION"))
        self.assertEqual(len(names), 8)
        WRITE["check_records"](dict.fromkeys(names))
        for invalid in (names | {"foreign.json"}, names - {"sdk-pair-registration-replay.json"}):
            with self.assertRaisesRegex(ValueError, "unexpected SDK record inventory"):
                WRITE["check_records"](dict.fromkeys(invalid))

    def test_empty_run_refuses_without_output_or_edits(self):
        scripts = ROOT / "scripts/proofs"
        paths = [ROOT / spec["RUNTIME"] for spec in WRITE["SPECS"]]
        paths.extend(scripts / name for name in SCRIPTS)
        before = {path: path.read_bytes() for path in paths}
        with tempfile.TemporaryDirectory() as directory:
            for command in ("check-named-sdk-readbacks.py", "write-sdk-readbacks.py"):
                with self.subTest(command=command):
                    result = subprocess.run([sys.executable, "-B", scripts / command, directory],
                                            cwd=directory, capture_output=True, text=True)
                    self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
                    if command.startswith("write"):
                        self.assertIn("No record or digest was changed.", result.stderr)
                        self.assertRegex(result.stderr, "wrong SDK readback inventory|uncommitted source changes")
                    else:
                        self.assertIn("wrong SDK readback inventory", result.stderr)
                    self.assertEqual({path: path.read_bytes() for path in paths}, before)


class Commands(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.checkout = FIXTURE["Checkout"](Path(temporary.name))
        self.pinfile = self.checkout.root / "scripts/record-pins/sdk-readbacks.json"
        self.write_pins()
        self.checkout.commit("digests")
        self.checkout.run()
        self.use_checkout()
        self.signature = self.enterContext(patch.object(WRITE["COVERAGE"]["scalar_review"], "main"))

    def test_unsigned_source_stops_the_direct_writer(self):
        self.signature.side_effect = SystemExit("unsigned source")
        before = self.files()
        self.assertEqual(self.invoke(WRITE, self.checkout.root / "build")[0], "unsigned source")
        self.signature.assert_called_once_with([])
        self.assertEqual(self.files(), before)

    def write_pins(self):
        self.checkout.write("scripts/record-pins/sdk-readbacks.json", json.dumps({
            "docs/development/" + name: self.checkout.digests[name] for name in COUNTS}).encode())

    def use_checkout(self):
        """Let both commands work on the small checkout with the digests that it has now."""
        coverage = CHECK["COVERAGE"]
        checks = {name: {"measure": lambda _run, records=records:
                         {record: self.checkout.body(record) for record in records}}
                  for name, records in SCRIPTS.items()}
        for target, values in (
                (coverage["SDK"], {"ROOT": self.checkout.root}),
                (coverage["check_readbacks"].__globals__, {"READBACKS": self.checkout.specs()}),
                (WRITE["main"].__globals__,
                 {"ROOT": self.checkout.root, "HERE": self.checkout.root / "scripts/proofs",
                  "SPECS": self.checkout.specs(), "CHECKS": checks})):
            patched = patch.dict(target, values)
            patched.start()
            self.addCleanup(patched.stop)

    def files(self):
        root = self.checkout.root
        return {path: path.read_bytes() for folder in ("docs", "scripts", "build")
                for path in (root / folder).rglob("*") if path.is_file()}

    def invoke(self, command, argument):
        output, errors = io.StringIO(), io.StringIO()
        code = 0
        with (patch("sys.argv", ["command", str(argument)]), contextlib.redirect_stdout(output),
              contextlib.redirect_stderr(errors)):
            try:
                command["main"]()
            except SystemExit as stopped:
                code = stopped.code
        return code, output.getvalue(), errors.getvalue()

    def assert_write_refused(self, reason):
        before = self.files()
        code, output, errors = self.invoke(WRITE, self.checkout.root / "build")
        self.assertEqual((code, output), (1, ""))
        self.assertIn(reason, errors)
        self.assertIn("No record or digest was changed.", errors)
        self.assertEqual(self.files(), before)

    def test_the_check_summarizes_the_new_records_and_writes_nothing(self):
        before = self.files()
        code, output, errors = self.invoke(CHECK, self.checkout.new)
        self.assertEqual((code, errors), (0, ""))
        digests = {name: hashlib.sha256(before[self.checkout.new / name]).hexdigest()
                   for name in COUNTS}
        self.assertEqual(json.loads(output), {
            "schemaVersion": 1, "releaseCredit": False, "totalCount": 589824,
            "readbacks": {name: {"operation": name.removesuffix("-readback.json"), "count": count,
                                 "sha256": digests[name]} for name, count in COUNTS.items()}})
        self.assertEqual(self.files(), before)

    def test_a_refused_check_prints_no_summary_and_writes_nothing(self):
        self.checkout.make_old(self.checkout.new / "sdk-caller-readback.json")
        before = self.files()
        code, output, errors = self.invoke(CHECK, self.checkout.new)
        self.assertEqual((code, output), (1, ""))
        self.assertIn("old record format", errors)
        self.assertEqual(self.files(), before)

    def test_the_writer_replaces_old_records_and_their_digests(self):
        for name in COUNTS:
            self.checkout.make_old(self.checkout.current / name)
        self.write_pins()
        self.checkout.commit("old records")
        self.checkout.run()
        self.use_checkout()
        self.assertIn("old record format", self.invoke(CHECK, self.checkout.new)[2])
        code, output, errors = self.invoke(WRITE, self.checkout.root / "build")
        self.assertEqual((code, errors), (0, ""))
        scripts = self.pinfile.read_text()
        for name in COUNTS:
            new = (self.checkout.new / name).read_bytes()
            digest = hashlib.sha256(new).hexdigest()
            self.assertEqual((self.checkout.current / name).read_bytes(), new)
            self.assertEqual(scripts.count(digest), 1)
            old = self.checkout.digests[name]
            self.assertIn(f"docs/development/{name}: {old} -> {digest}", output)
            self.assertNotIn(old, scripts)
            self.checkout.digests[name] = digest
        self.use_checkout()
        self.assertEqual(self.invoke(CHECK, self.checkout.new)[0], 0)

    def test_full_replay_refuses_an_edited_producer_output(self):
        path = self.checkout.current / "sdk-scalar-readback.json"
        raw = path.read_bytes()
        self.assertEqual(self.invoke(CHECK, self.checkout.new)[0], 0)
        path.write_bytes(raw + b" ")
        self.assertNotEqual(self.invoke(CHECK, self.checkout.new)[0], 0)
        path.write_bytes(raw)
        self.assertEqual(self.invoke(CHECK, self.checkout.new)[0], 0)

    def test_the_writer_refuses_uncommitted_sources(self):
        self.checkout.write("runtime/source.rs", b"changed")
        self.assert_write_refused("uncommitted source changes")

    def test_the_writer_refuses_a_run_at_another_commit(self):
        self.checkout.write("runtime/source.rs", b"changed")
        self.checkout.commit("later source")
        self.assert_write_refused("another commit")

    def test_the_writer_refuses_records_that_differ_from_their_rows(self):
        faults = {"changed value": {"resultsSha256": "0" * 64}, "incomplete run": {"count": 1},
                  "old target": {"targetProfile": {}},
                  "wrong compiler digest": {"compilerDigest": ""}}
        for name in COUNTS:
            path = self.checkout.new / name
            good = path.read_bytes()
            for reason, fields in faults.items():
                with self.subTest(name=name, reason=reason):
                    self.checkout.change(path, **fields)
                    self.assert_write_refused(reason)
                path.write_bytes(good)
        self.checkout.change(self.checkout.new / FIXTURE["INSPECT"],
                             constructorReadbackSha256="0" * 64)
        self.assert_write_refused("names another constructor record")

    def test_the_writer_needs_all_six_records(self):
        (self.checkout.new / "sdk-caller-readback.json").unlink()
        self.assert_write_refused("missing sdk-caller-readback.json")

    def test_the_writer_needs_each_old_digest_once(self):
        self.pinfile.write_text("{}")
        self.checkout.commit("digest is gone")
        self.checkout.run()
        self.assert_write_refused("unexpected SDK readback pins")

    def test_a_failed_write_restores_every_file(self):
        self.checkout.commit("next")
        self.checkout.run()
        replace, calls = os.replace, []

        def fail_at_the_seventh(source, target):
            calls.append(target)
            if len(calls) == 7:
                raise OSError("disk is full")
            replace(source, target)

        with patch("os.replace", fail_at_the_seventh):
            self.assert_write_refused("disk is full")
        self.assertEqual(len(calls), 7)


if __name__ == "__main__":
    unittest.main()
