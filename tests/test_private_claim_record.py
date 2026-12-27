"""Join synthetic outputs of the claim checks in a small Git repository."""
import copy
import hashlib
import io
import json
from contextlib import redirect_stdout
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
record = runpy.run_path(str(ROOT / "scripts/proofs/record-private-claim-evidence.py"))
identity = runpy.run_path(str(ROOT / "scripts/run_identity.py"))
SCOPE, REVISION = record["join"].__globals__, record["REPLAY"]["committed_revision"].__globals__
Compiler = record["COMMITTED_COMPILER"].__globals__["Compiler"]
ReplayError, CURRENT = record["ReplayError"], record["CURRENT"]
LOWERING, PRIVACY = record["LOWERING_RECORD"], record["PRIVACY_RECORD"]
SOURCE = "examples/PrivateClaim.lean"
COMPILER, WASM = "1" * 64, "2" * 64
BOUND = {"b/audit.json": "auditSha256", "b/native-checker.json": "nativeCheckerSha256"}


def sha256(value):
    return hashlib.sha256(value).hexdigest()


class Checkout(unittest.TestCase):
    """A repository with one commit, whose compiler has a fixed digest."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        for name in (SOURCE, CURRENT.profile_path, LOWERING, PRIVACY):
            self.write(name, name)
        self.git("init", "-q")
        self.commit = self.save()

        def built(root):
            return Compiler(COMPILER, self.commit, None)
        self.enterContext(patch.dict(SCOPE, ROOT=self.root, SOURCE=self.root / SOURCE,
                                     COMMITTED_COMPILER=built))
        self.enterContext(patch.dict(REVISION, ROOT=self.root))
        self.enterContext(patch.dict(identity["IDENTITY"], committed_compiler=built))

    def write(self, name, text):
        (self.root / name).parent.mkdir(parents=True, exist_ok=True)
        (self.root / name).write_text(text)

    def git(self, *arguments):
        return subprocess.run(
            ["git", "-c", "user.name=test", "-c", "user.email=test@localhost",
             "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", *arguments],
            cwd=self.root, check=True, capture_output=True, text=True).stdout.strip()

    def save(self):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "change")
        return self.git("rev-parse", "HEAD")


class RunIdentity(Checkout):
    def test_a_clean_checkout_names_commit_compiler_and_target(self):
        with tempfile.TemporaryDirectory() as directory:
            manifest = Path(directory) / "noctium.json"
            manifest.write_text('{"target": "one", "contracts": []}')
            self.assertEqual(identity["run_identity"](self.root, manifest), {
                "commit": self.commit, "uncommittedChanges": [], "compilerDigest": COMPILER,
                "target": "one"})

    def test_changed_and_new_files_are_named_without_a_compiler(self):
        self.write(SOURCE, "changed")
        self.write("new.lean", "new")
        self.assertEqual(identity["checkout"](self.root), {
            "commit": self.commit, "uncommittedChanges": [f" M {SOURCE}", "?? new.lean"],
            "compilerDigest": None})


class ClaimRecords(Checkout):
    def setUp(self):
        super().setUp()
        self.parts = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.run_name = {"commit": self.commit, "uncommittedChanges": [],
                         "compilerDigest": COMPILER, "target": CURRENT.name}
        common = {"run": self.run_name, "retainedArtifacts": "/private/folder",
                  "sourceSha256": sha256(SOURCE.encode())}
        lowering = {"status": "passed", **common, **self.files("c", record["LOWERING_FILES"])}
        privacy = {"status": "formal-privacy-package-passed-exact-byte-build-integration-pending",
                   "nativeSamplesChecked": True, **common,
                   **self.files("b", record["PRIVACY_FILES"])}
        checker = {"nativeVersion": CURRENT.zkir, "checkerWasmSha256": WASM}
        self.good = {
            "c/summary.json": lowering, "b/summary.json": privacy,
            "b/audit.json": {"status": "native-scoped-privacy-checked"},
            "b/native-checker.json": checker,
            "proof.log": {**checker, "artifactSha256": lowering["artifactSha256"],
                          "cases": [{"id": name, "checkerAccepted": accepted}
                                    for name, accepted in record["CASES"].items()],
                          "proof": {"otherVerifierKeyRefused": True, "proofBytes": 2993},
                          "run": self.run_name}}
        for name, value in self.good.items():
            self.store(name, value)

    def files(self, part, files):
        for name in files.values():
            path = self.parts / part / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(f"{part}/{name}")
        return {key: sha256(f"{part}/{name}".encode()) for key, name in files.items()}

    def store(self, name, value):
        """Write one output. The privacy summary names the digests of two others."""
        (self.parts / name).write_text(json.dumps(value))
        if name in BOUND:
            summary = self.good["b/summary.json"]
            summary[BOUND[name]] = sha256(json.dumps(value).encode())
            self.store("b/summary.json", summary)

    def join(self):
        arguments = ["record", "--lowering", str(self.parts / "c"), "--privacy",
                     str(self.parts / "b"), "--claim-proof", str(self.parts / "proof.log")]
        with patch("sys.argv", arguments), redirect_stdout(io.StringIO()):
            record["main"]()

    def refuse(self, message):
        """Refuse with this message, and leave both old records."""
        for name in (LOWERING, PRIVACY):
            self.write(name, "old")
        with self.assertRaises(ReplayError) as caught:
            self.join()
        self.assertIn(message, str(caught.exception))
        for name in (LOWERING, PRIVACY):
            self.assertEqual((self.root / name).read_text(), "old")

    def refuse_change(self, name, path, value, message):
        """Accept the good part, refuse it with one changed value, and restore it."""
        self.join()
        changed = copy.deepcopy(self.good[name])
        *parents, last = path
        inner = changed
        for key in parents:
            inner = inner[key]
        if value is None:
            del inner[last]
        else:
            inner[last] = value
        self.store(name, changed)
        self.refuse(message)
        self.store(name, self.good[name])

    def test_the_records_hold_the_parts_with_commit_compiler_and_target(self):
        self.join()
        lowering, privacy = (json.loads((self.root / name).read_text())
                             for name in (LOWERING, PRIVACY))
        for value in (lowering, privacy):
            self.assertEqual((value["commit"], value["compilerDigest"]), (self.commit, COMPILER))
            self.assertEqual(value["target"], {
                "profile": CURRENT.name, "sha256": sha256(CURRENT.profile_path.encode())})
            self.assertNotIn("run", {*value, *value["nativeQualification"]})
            self.assertNotIn("retainedArtifacts", value)
        self.assertEqual(lowering["nativeQualification"]["proof"], self.good["proof.log"]["proof"])
        self.assertEqual(lowering["artifactSha256"], self.good["c/summary.json"]["artifactSha256"])
        self.assertEqual(privacy["nativeQualification"], self.good["b/native-checker.json"])
        self.assertEqual(privacy["typedAudit"], self.good["b/audit.json"])

    def test_a_part_of_another_run_is_refused(self):
        for name, part in (("c/summary.json", "lowering"), ("b/summary.json", "privacy"),
                           ("proof.log", "claim proof")):
            for path, value, message in (
                (["run"], None, f"{part}: the output does not name its run"),
                (["run", "uncommittedChanges"], [" M a.lean"],
                 f"{part}: uncommittedChanges is [' M a.lean'], expected []"),
                (["run", "commit"], "3" * 40, f"{part}: commit is {'3' * 40}"),
                (["run", "compilerDigest"], "4" * 64, f"{part}: compilerDigest is {'4' * 64}"),
                (["run", "target"], "other", f"{part}: target is other"),
            ):
                with self.subTest(part=part, path=path):
                    self.refuse_change(name, path, value, message)

    def test_an_incomplete_part_is_refused(self):
        for name, path, value, message in (
            ("c/summary.json", ["status"], "failed", "lowering: status is failed"),
            ("b/summary.json", ["status"], "failed", "privacy: status is failed"),
            ("b/summary.json", ["nativeSamplesChecked"], False,
             "privacy: nativeSamplesChecked is False"),
            ("proof.log", ["proof"], None, "claim proof: the output has no proof"),
            ("proof.log", ["proof", "otherVerifierKeyRefused"], None,
             "claim proof: otherVerifierKeyRefused is None"),
            ("proof.log", ["cases", 3], None, "no result for ['wrong-root']"),
            ("proof.log", ["cases", 3, "checkerAccepted"], True, "no result for ['wrong-root']"),
        ):
            with self.subTest(message=message):
                self.refuse_change(name, path, value, message)

    def test_a_missing_or_cut_output_is_refused(self):
        for name in self.good:
            with self.subTest(name=name):
                self.join()
                (self.parts / name).write_text('{"status": "passed"')
                self.refuse(f"privacy: {BOUND[name]} is" if name in BOUND
                            else f"{name} is not one JSON value")
                (self.parts / name).unlink()
                self.refuse(f"{name} is missing")
                self.store(name, self.good[name])

    def test_parts_that_do_not_belong_together_are_refused(self):
        other = "5" * 64
        for name, key, message in (
            ("c/summary.json", "sourceSha256", "lowering: sourceSha256"),
            ("b/summary.json", "sourceSha256", "privacy: sourceSha256"),
            ("b/native-checker.json", "nativeVersion", "native checker: nativeVersion"),
            ("proof.log", "nativeVersion", "claim proof: nativeVersion"),
            ("proof.log", "artifactSha256", "claim proof: artifactSha256"),
            ("proof.log", "checkerWasmSha256", "claim proof: checkerWasmSha256"),
        ):
            with self.subTest(message=message):
                self.refuse_change(name, [key], other, f"{message} is {other}")

    def test_a_file_that_a_later_run_replaced_is_refused(self):
        for part, folder, files in (("lowering", "c", record["LOWERING_FILES"]),
                                    ("privacy", "b", record["PRIVACY_FILES"])):
            for key, name in files.items():
                with self.subTest(name=name):
                    self.join()
                    path = self.parts / folder / name
                    before = path.read_text()
                    path.write_text("later")
                    self.refuse(f"{part}: {key} is {sha256(before.encode())}, "
                                f"expected {sha256(b'later')}")
                    path.write_text(before)

    def test_a_check_that_stops_leaves_no_earlier_summary(self):
        for folder, name in (("c", "lowering"), ("b", "privacy")):
            with self.subTest(name=name):
                self.join()
                check = runpy.run_path(str(ROOT / f"scripts/proofs/check-private-claim-{name}.py"))
                stopped = AssertionError("the build stopped")
                with (patch.dict(check["main"].__globals__, run=Mock(side_effect=stopped)),
                      patch("sys.argv", ["check", "--output-dir", str(self.parts / folder)]),
                      self.assertRaisesRegex(AssertionError, "the build stopped")):
                    check["main"]()
                self.refuse(f"{folder}/summary.json is missing")
                self.store(f"{folder}/summary.json", self.good[f"{folder}/summary.json"])

    def test_only_the_records_may_differ_from_the_commit(self):
        self.join()
        self.join()
        self.write("new.lean", "new")
        self.refuse("commit or remove local changes first: ['new.lean']")
        (self.root / "new.lean").unlink()
        self.join()
        self.commit = self.save()
        self.refuse("lowering: commit is")


if __name__ == "__main__":
    unittest.main()
