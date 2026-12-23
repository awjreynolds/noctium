"""Check that altered sources, inputs and results cannot pass as the retained replay."""

import copy
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import evidence


class RetainedRecord(unittest.TestCase):
    def setUp(self) -> None:
        self.data = json.loads(evidence.RETAINED.read_bytes())

    def refuse(self, message: str) -> None:
        with self.assertRaisesRegex(SystemExit, message):
            evidence.validate(self.data)

    def test_retained_record_passes(self) -> None:
        evidence.check(None)
        evidence.check(evidence.RETAINED)

    def test_any_edit_breaks_the_pin(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            edited = Path(directory) / "evidence.json"
            edited.write_bytes(evidence.RETAINED.read_bytes() + b"\n")
            with mock.patch.object(evidence, "RETAINED", edited):
                with self.assertRaisesRegex(SystemExit, "retained record changed"):
                    evidence.check(None)

    def test_changed_input(self) -> None:
        for file in evidence.INPUTS:
            with self.subTest(file):
                changed = copy.deepcopy(self.data)
                changed["inputs"][file] = "0" * 64
                with self.assertRaisesRegex(SystemExit, "changed after the replay"):
                    evidence.validate(changed)

    def test_omitted_input(self) -> None:
        del self.data["inputs"]["sdk/midnight/install.mjs"]
        self.refuse("input list changed")

    def test_every_harness_file_is_an_input(self) -> None:
        listed = evidence.output("git", "ls-files", "sdk/midnight", "examples/midnight")
        own = {"README.md", "evidence.json", "evidence.py", "test_evidence.py"}
        harness = {file for file in listed.splitlines() if Path(file).name not in own}
        self.assertLessEqual(harness, set(evidence.INPUTS))

    def test_failed_test(self) -> None:
        self.data["applications"]["bboard"]["tests"][6]["status"] = "failed"
        self.refuse("bboard tests")

    def test_skipped_test(self) -> None:
        self.data["applications"]["counter"]["tests"].pop()
        self.refuse("counter tests")

    def test_rejection_for_another_reason(self) -> None:
        removal = self.data["applications"]["bboard"]["rejections"][3]
        self.assertEqual(removal["case"], "removal by another user")
        removal["error"] = evidence.EMPTY
        self.refuse("rejections changed")

    def test_missing_duplicate_post_rejection(self) -> None:
        del self.data["applications"]["bboard"]["rejections"][1]
        self.refuse("rejections changed")

    def test_other_application_sources(self) -> None:
        self.data["applications"]["counter"]["archive"]["sha256"] = "0" * 64
        self.refuse("counter ran other sources")

    def test_other_ledger_package(self) -> None:
        self.data["applications"]["bboard"]["packages"]["ledger-v8"] = "9.0.0"
        self.refuse("other package versions")

    def test_unchecked_altered_plan(self) -> None:
        self.data["applications"]["bboard"]["refusedAlteredArtifacts"].pop()
        self.refuse("altered plans changed")

    def test_simulator_run_presented_as_deployment(self) -> None:
        self.data["notRun"].remove("Ledger 9 deployment")
        self.refuse("omitted checks changed")

    def test_ui_presented_as_started(self) -> None:
        self.data["startup"]["bboardUi"] = "started"
        self.refuse("startup results changed")

    def test_local_path(self) -> None:
        self.data["tools"]["node"] = "/Users/someone/node"
        self.refuse("local path")

    def test_fresh_replay_must_emit_the_same_artifacts(self) -> None:
        artifacts = self.data["applications"]["bboard"]["artifacts"]
        artifacts["noctium.json"] = "0" * 64
        with tempfile.TemporaryDirectory() as directory:
            fresh = Path(directory) / "evidence.json"
            fresh.write_text(json.dumps(self.data))
            with self.assertRaisesRegex(SystemExit, "fresh replay differs"):
                evidence.check(fresh)

    def test_fresh_replay_may_use_another_host(self) -> None:
        self.data["tools"]["platform"] = "Linux x86_64"
        with tempfile.TemporaryDirectory() as directory:
            fresh = Path(directory) / "evidence.json"
            fresh.write_text(json.dumps(self.data))
            evidence.check(fresh)


class ArchivedSources(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.app = Path(directory.name)
        (self.app / "package-lock.json").write_text("{}\n")
        (self.app / "app.ts").write_text("original\n")
        self.git("init", "-q")
        self.git("add", ".")
        self.git(
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@example.com",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "fixture",
        )
        lock = evidence.sha256(b"{}\n")
        source = evidence.sha256(b"original\n")
        listing = f"{source}  app.ts\n{lock}  package-lock.json\n"
        self.pin = {
            "commit": evidence.output("git", "rev-parse", "HEAD", cwd=self.app),
            "files": 2,
            "sha256": evidence.sha256(listing.encode()),
            "locksAndTests": {"package-lock.json": lock},
        }
        patch = mock.patch.dict(evidence.ARCHIVES, {"counter": self.pin})
        patch.start()
        self.addCleanup(patch.stop)

    def git(self, *command: str) -> None:
        subprocess.run(["git", *command], cwd=self.app, check=True)

    def refuse(self, message: str, *, pristine: bool = False) -> None:
        with self.assertRaisesRegex(SystemExit, message):
            evidence.archive("counter", self.app, pristine=pristine)

    def test_unchanged_checkout(self) -> None:
        self.assertEqual(evidence.archive("counter", self.app, pristine=True)["files"], 2)

    def test_changed_lock(self) -> None:
        (self.app / "package-lock.json").write_text('{"changed": true}\n')
        self.refuse("counter changed package-lock.json")

    def test_changed_source_hidden_from_git(self) -> None:
        self.git("update-index", "--assume-unchanged", "app.ts")
        (self.app / "app.ts").write_text("changed\n")
        self.refuse("sources differ from their recorded digest")

    def test_missing_source(self) -> None:
        (self.app / "app.ts").unlink()
        self.refuse("missing app.ts")

    def test_other_commit(self) -> None:
        self.pin["commit"] = "0" * 40
        self.refuse("commit changed")

    def test_added_file_before_the_replay(self) -> None:
        (self.app / "extra.ts").write_text("extra\n")
        self.refuse("not pristine", pristine=True)
        evidence.archive("counter", self.app)


if __name__ == "__main__":
    unittest.main()
