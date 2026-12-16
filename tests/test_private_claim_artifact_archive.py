import importlib.util
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/check-private-claim-artifacts.py"
SPEC = importlib.util.spec_from_file_location("private_claim_artifacts", SCRIPT)
CHECKER = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECKER)


def archive_bytes(members):
    output = io.BytesIO()
    with tarfile.open(fileobj=output, mode="w") as archive:
        for name, kind, value in members:
            member = tarfile.TarInfo(name)
            if kind == "directory":
                member.type = tarfile.DIRTYPE
                archive.addfile(member)
            elif kind == "symlink":
                member.type = tarfile.SYMTYPE
                member.linkname = value
                archive.addfile(member)
            else:
                data = value
                member.size = len(data)
                archive.addfile(member, io.BytesIO(data))
    return output.getvalue()


class NativeParserBuildTests(unittest.TestCase):
    def test_reuses_explicit_target_and_only_selects_current_executable(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / "shared target"
            binary = target / "triple/debug/noctium-artifact-json-probe"
            binary.parent.mkdir(parents=True)
            binary.touch()
            event = {"reason": "compiler-artifact", "target": {"name": binary.name},
                     "executable": str(binary)}
            cargo = root / "mock cargo"
            cargo.write_text('#!/bin/bash\nset -eu\n'
                             '[[ "$CARGO_TARGET_DIR" == "$EXPECTED_TARGET" ]]\n'
                             '[[ " $* " != *" --target-dir "* ]]\n'
                             'cat "$EVENTS"\n')
            cargo.chmod(0o700)
            events = root / "events"
            with patch.dict(os.environ, CARGO_TARGET_DIR=str(target),
                            EXPECTED_TARGET=str(target), EVENTS=str(events)):
                events.write_text(json.dumps(event) + "\n")
                self.assertEqual(CHECKER.build_native_probe(cargo, root), binary)
                for count in [0, 2]:
                    events.write_text((json.dumps(event) + "\n") * count)
                    with self.assertRaisesRegex(RuntimeError, "expected one native"):
                        CHECKER.build_native_probe(cargo, root)


class PrivateClaimArchiveTests(unittest.TestCase):
    def extract(self, members):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        destination = Path(temporary.name) / "source"
        return destination, CHECKER.extract_archive(archive_bytes(members), destination)

    def test_qualified_aliases_are_typed_and_not_extracted(self):
        alias = ".claude/skills/factory-improvement"
        target = "../../.agents/skills/factory-improvement"
        members = [
            (".claude", "directory", None),
            (".claude/skills", "directory", None),
            (".claude/skills/factory-improvement", "symlink", target),
            (".agents", "directory", None),
            (".agents/skills", "directory", None),
            (".agents/skills/factory-improvement", "directory", None),
            (".agents/skills/factory-improvement/SKILL.md", "file", b"skill"),
        ]
        destination, identity = self.extract(members)

        self.assertEqual(identity["symlinks"][alias], {"type": "symlink", "target": target})
        self.assertFalse((destination / alias).exists())
        self.assertFalse((destination / alias).is_symlink())
        self.assertEqual((destination / ".agents/skills/factory-improvement/SKILL.md").read_bytes(), b"skill")
        self.assertEqual(
            identity["sha256"],
            CHECKER.digest(CHECKER.canonical({"files": identity["files"], "symlinks": identity["symlinks"]})),
        )

    def test_mismatched_alias_target_is_rejected(self):
        with self.assertRaisesRegex(AssertionError, "source_symlink_target_not_qualified"):
            self.extract([(".claude/skills/factory-improvement", "symlink", "../../../outside")])

    def test_unlisted_symlink_is_rejected(self):
        with self.assertRaisesRegex(AssertionError, "source_symlink_not_qualified"):
            self.extract([("examples/PrivateClaim.lean", "symlink", "other.lean")])

    def test_alias_cannot_be_a_parent_of_another_archive_path(self):
        with self.assertRaisesRegex(AssertionError, "source_path_descends_from_symlink"):
            self.extract([
                (".claude/skills/factory-improvement", "symlink", "../../.agents/skills/factory-improvement"),
                (".claude/skills/factory-improvement/extra", "file", b"unexpected"),
            ])

    def test_archive_member_cannot_escape_source_root(self):
        with self.assertRaisesRegex(AssertionError, "source_archive_path_not_qualified"):
            self.extract([("../../outside", "file", b"unexpected")])

    def test_regular_file_closure_digest_keeps_legacy_shape(self):
        _, identity = self.extract([("examples/PrivateClaim.lean", "file", b"source")])
        self.assertNotIn("symlinks", identity)
        self.assertEqual(identity["sha256"], CHECKER.digest(CHECKER.canonical(identity["files"])))


if __name__ == "__main__":
    unittest.main()
