"""Test how one new set of SDK readbacks is recorded and compared with the current records."""
import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = runpy.run_path(str(ROOT / "tests/sdk_readback_checkout.py"))
NAMED = FIXTURE["NAMED"]
COUNTS = FIXTURE["COUNTS"]
OLD_TARGET = {"name": "midnight-ledger-9-zkir-3.2.1", "sha256": "0" * 64}


class NamedReadback(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.checkout = FIXTURE["Checkout"](Path(temporary.name))
        self.assertEqual(list(self.check()), list(COUNTS))

    def check(self, live=True):
        checkout = self.checkout
        return NAMED["check"](checkout.new, checkout.specs(), checkout.root, live=live)

    def assert_refused(self, reason, path=None):
        with self.assertRaises(ValueError) as refused:
            self.check()
        self.assertTrue(str(refused.exception).startswith(reason), refused.exception)
        if path is not None:
            self.assertIn(str(path), str(refused.exception))

    def assert_fault_refused(self, plant, path, reason):
        """Plant one fault, require its own refusal and take the fault away again."""
        good, digests = path.read_bytes(), dict(self.checkout.digests)
        plant(path)
        self.assert_refused(reason, path)
        path.write_bytes(good)
        self.checkout.digests = digests

    def commit_of_run(self):
        commit, = {json.loads(path.read_bytes())["commit"] for path in self.checkout.new.iterdir()}
        return commit

    def test_a_record_names_its_commit_compiler_and_target(self):
        root = self.checkout.root
        for name, count in COUNTS.items():
            report = json.loads((self.checkout.new / name).read_bytes())
            self.assertEqual(report["schemaVersion"], 2)
            self.assertEqual(report["commit"], FIXTURE["git"](root, "rev-parse", "HEAD"))
            self.assertEqual(report["compilerDigest"],
                             NAMED["COMPILER"]["compiler_digest"](root, "HEAD"))
            self.assertEqual(report["targetProfile"]["name"], "midnight-ledger-10-zkir-4.0.0-rc.2")
            self.assertEqual(report["count"], count)

    def test_every_old_format_target_compiler_and_count_is_named(self):
        change = self.checkout.change
        faults = {
            "old record format": self.checkout.make_old,
            "old target": lambda path: change(path, targetProfile=OLD_TARGET),
            "wrong compiler digest": lambda path: change(path, compilerDigest="0" * 64),
            "incomplete run": lambda path: change(path, count=COUNTS[path.name] - 1),
        }
        for reason, plant in faults.items():
            for directory in (self.checkout.new, self.checkout.current):
                for name in COUNTS:
                    with self.subTest(reason=reason, directory=directory.name, name=name):
                        self.assert_fault_refused(plant, directory / name, reason)
        self.check()

    def test_one_changed_value_is_named(self):
        for name in COUNTS:
            for field, value in {"resultsSha256": "0" * 64, "operation": "other", "extra": 1,
                                 "clientSha256": {}, "releaseCredit": True}.items():
                with self.subTest(name=name, field=field):
                    self.assert_fault_refused(
                        lambda path, field=field, value=value:
                            self.checkout.change(path, **{field: value}),
                        self.checkout.new / name, "changed value")

    def test_the_inspection_record_belongs_to_the_constructor_record_beside_it(self):
        for directory in (self.checkout.new, self.checkout.current):
            with self.subTest(directory=directory.name):
                self.assert_fault_refused(
                    lambda path: self.checkout.change(path, constructorReadbackSha256="0" * 64),
                    directory / FIXTURE["INSPECT"], "changed value")
                self.assert_fault_refused(
                    lambda path: self.checkout.drop(path, "constructorReadbackSha256"),
                    directory / FIXTURE["INSPECT"], "changed value")
                for value in (None, NAMED["digest"](directory / NAMED["CONSTRUCTOR"])):
                    self.assert_fault_refused(
                        lambda path, value=value:
                            self.checkout.change(path, constructorReadbackSha256=value),
                        directory / "sdk-scalar-readback.json", "changed value")

    def test_two_records_with_the_same_wrong_link_are_refused(self):
        faults = {FIXTURE["INSPECT"]: lambda path: self.checkout.drop(
                      path, "constructorReadbackSha256"),
                  "sdk-scalar-readback.json": lambda path: self.checkout.change(
                      path, constructorReadbackSha256=None)}
        for name, plant in faults.items():
            with self.subTest(name=name):
                current = self.checkout.current / name
                good, digests = current.read_bytes(), dict(self.checkout.digests)
                plant(current)
                self.assert_fault_refused(plant, self.checkout.new / name, "changed value")
                current.write_bytes(good)
                self.checkout.digests = digests

    def test_a_missing_or_extra_field_without_a_value_is_refused(self):
        path = self.checkout.new / "sdk-scalar-readback.json"
        self.assert_fault_refused(lambda path: self.checkout.change(path, extra=None),
                                  path, "changed value")
        self.assert_fault_refused(lambda path: self.checkout.drop(path, "resultsSha256"),
                                  path, "changed value")

    def test_a_current_record_has_the_reviewed_digest_and_a_commit(self):
        path = self.checkout.current / "sdk-scalar-readback.json"
        reviewed = dict(self.checkout.digests)
        self.checkout.change(path, resultsSha256="0" * 64)
        self.checkout.digests = reviewed
        self.assert_refused("changed value", path)
        self.checkout.change(path, commit="uncommitted")
        self.assert_refused("no commit", path)

    def test_other_bytes_for_the_same_values_are_refused(self):
        self.assert_fault_refused(lambda path: path.write_bytes(path.read_bytes() + b" "),
                                  self.checkout.new / "sdk-scalar-readback.json",
                                  "unexpected bytes")

    def test_a_linked_file_is_refused(self):
        path = self.checkout.new / "sdk-scalar-readback.json"
        path.unlink()
        path.symlink_to(self.checkout.current / path.name)
        self.assert_refused("expected regular readback file", path)

    def test_a_new_set_comes_from_one_run_at_this_commit(self):
        path = self.checkout.new / "sdk-scalar-readback.json"
        good = path.read_bytes()
        self.checkout.change(path, commit="0" * 40)
        self.assert_refused("another commit")
        path.write_bytes(good)
        for name in COUNTS:
            (self.checkout.new / name).write_bytes((self.checkout.current / name).read_bytes())
        self.assert_refused("another commit")
        self.check(live=False)

    def test_a_run_with_changed_sources_names_no_commit(self):
        self.checkout.write("docs/development/note.md", b"note")
        self.checkout.run()
        self.assertRegex(self.commit_of_run(), "^[0-9a-f]{40}$")
        self.checkout.write("runtime/source.rs", b"changed")
        self.checkout.run()
        self.assertEqual(self.commit_of_run(), "uncommitted")
        self.check()
        FIXTURE["git"](self.checkout.root, "checkout", "-q", "--", "runtime/source.rs")
        self.assert_refused("another commit")

    def test_a_changed_compiler_is_not_the_recorded_one(self):
        self.checkout.write("Noctium/Compiler.lean", b"changed")
        self.checkout.run()
        current = self.checkout.current / NAMED["CONSTRUCTOR"]
        self.assert_refused("wrong compiler digest", current)
        self.checkout.commit("another compiler")
        self.checkout.run()
        self.assert_refused("wrong compiler digest", current)

    def test_artifacts_for_an_old_target_give_no_record(self):
        manifest = self.checkout.root / FIXTURE["MANIFEST"]
        manifest.write_text(json.dumps({"targetProfile": {"name": OLD_TARGET["name"]}}))
        path = self.checkout.new / "another.json"
        with self.assertRaisesRegex(ValueError, "^old target: .*midnight-ledger-9"):
            NAMED["record"](path, manifest, self.checkout.root, {})
        self.assertFalse(path.exists())


class RepeatedRun(unittest.TestCase):
    """Compare the record of a new run with the current one, as the registration receipts do."""

    def setUp(self):
        self.receipts = runpy.run_path(str(ROOT / "tests/sdk_registration_receipts.py"))
        directory = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.current, self.fresh = directory / "current.json", directory / "fresh.json"
        self.report = {"schemaVersion": 2, "entrypointIndex": 0, "proofReportSha256": "4" * 64,
                       "artifactSha256": {"claim.zkir": "5" * 64, "claim.ts": "6" * 64}}
        self.current.write_bytes(NAMED["render"]({**self.report, **self.receipts["RUN"]}))
        self.report |= self.receipts["LATER"]
        self.fresh.write_bytes(NAMED["render"](self.report))

    def assert_refused(self, reason, raw):
        self.fresh.write_bytes(raw)
        with self.assertRaisesRegex(ValueError, reason):
            NAMED["repeated"](self.fresh, self.current, ROOT)

    def test_only_the_commit_may_differ(self):
        NAMED["repeated"](self.fresh, self.current, ROOT)
        groups = set()
        for path, raw in self.receipts["faults"](self.report):
            groups.add(path[0])
            with self.subTest(path=path):
                reason = {"commit": "^no commit", "targetProfile": "^old target"}.get(
                    path[0], f"^changed value: .* another {path[0]} ")
                self.assert_refused(reason, raw)
        self.assertEqual(groups, set(self.report))

    def test_a_missing_or_malformed_run_is_refused(self):
        for key, raw in self.receipts["bad_runs"](self.report):
            with self.subTest(key=key, raw=raw):
                self.assert_refused(f"does not name its {key}|^no {key}|^old target", raw)

    def test_a_missing_or_extra_field_and_other_bytes_are_refused(self):
        render = NAMED["render"]
        self.assert_refused("another note", render({**self.report, "note": None}))
        del self.report["proofReportSha256"]
        self.assert_refused("another proofReportSha256", render(self.report))
        self.assert_refused("^unexpected bytes", self.current.read_bytes() + b" ")

    def test_a_link_to_the_current_record_is_refused(self):
        self.fresh.unlink()
        self.fresh.symlink_to(self.current)
        with self.assertRaisesRegex(ValueError, "expected regular readback file"):
            NAMED["repeated"](self.fresh, self.current, ROOT)


class CommittedSources(unittest.TestCase):
    def test_the_run_is_named_by_git_and_only_from_committed_sources(self):
        checkout = FIXTURE["Checkout"](Path(self.enterContext(tempfile.TemporaryDirectory())))
        named = NAMED["committed_identity"]
        self.assertEqual(named(checkout.root), NAMED["identity"](checkout.root))
        self.assertEqual(named(checkout.root)["commit"], FIXTURE["git"](checkout.root, "rev-parse", "HEAD"))
        checkout.write("docs/development/note.md", b"note")
        named(checkout.root)
        for name in ("runtime/source.rs", "scripts/new.py", "Noctium/Compiler.lean"):
            with self.subTest(name=name):
                checkout.write(name, b"changed")
                with self.assertRaisesRegex(ValueError, f"(?s)^uncommitted source changes.*{name}"):
                    named(checkout.root)
                checkout.commit(name)
                named(checkout.root)


class ReviewedClient(unittest.TestCase):
    def test_the_readbacks_and_the_live_replay_use_one_sdk(self):
        folder = ROOT / "sdk/typescript/test"
        with patch.object(sys, "path", [str(folder), *sys.path]):
            live = runpy.run_path(str(folder / "replay_graph.py"))["LIVE_GRAPH_SDK"]
        for name in ("binding.js", "index.js"):
            self.assertEqual(NAMED["CLIENT"][f"node_modules/@noctium/sdk/dist/{name}"],
                             live[f"typescript/dist/{name}"])


class NativeLog(unittest.TestCase):
    def test_each_native_test_must_pass_once(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory, "native.log")
            log.write_text("test first ... ok\ntest second ... ok\n")
            NAMED["passed"](log, ("first", "second"))
            for text in ("test first ... ok\n", "test first ... ok\ntest second ... FAILED\n",
                         "test first ... ok\ntest second ... ok\ntest second ... ok\n"):
                with self.subTest(text=text):
                    log.write_text(text)
                    with self.assertRaisesRegex(ValueError, "^incomplete run: .* second$"):
                        NAMED["passed"](log, ("first", "second"))


if __name__ == "__main__":
    unittest.main()
