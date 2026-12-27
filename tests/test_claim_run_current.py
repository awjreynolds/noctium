import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-claim-run-current.py"))
SOURCE = "runtime/src/lib.rs"


class ClaimRunCurrent(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root, self.run_folder = Path(directory.name) / "checkout", Path(directory.name) / "run"
        self.write(self.root / SOURCE, "one")
        self.git("init", "-q")
        self.commit()
        record = {"specification": {"compilerDigest": "a" * 64}, "runtimeSourceCommit": self.git("rev-parse", "HEAD")}
        for committed, produced in CHECK["RECORDS"].items():
            text = json.dumps(record) if committed == CHECK["CURRENT"] else committed
            self.write(self.root / committed, text)
            self.write(self.run_folder / produced, text)
        self.commit()

    def git(self, *arguments):
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t", "-c", "commit.gpgsign=false",
                               *arguments], cwd=self.root, check=True, capture_output=True, text=True).stdout.strip()

    def write(self, path, text):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def commit(self):
        self.git("add", "-A")
        self.git("-c", "core.hooksPath=/dev/null", "commit", "-qm", "test")

    def check(self, compiler="a" * 64):
        with patch.dict(CHECK["check"].__globals__, compiler_digest=lambda root, commit: compiler):
            return CHECK["check"](self.root, self.run_folder)

    def test_a_reviewed_run_stays_valid_after_its_pins_are_committed(self):
        self.write(self.root / "tests/check-private-claim-current.py", "new pins")
        self.commit()
        self.assertEqual(self.check(), len(CHECK["RECORDS"]))

    def test_each_record_must_come_from_the_run(self):
        for committed, produced in CHECK["RECORDS"].items():
            path = self.run_folder / produced
            original = path.read_text()
            path.write_text(original + " ")
            with self.subTest(committed), self.assertRaisesRegex(ValueError, committed + " is not the file"):
                self.check()
            path.write_text(original)

    def test_another_compiler_needs_a_new_run(self):
        with self.assertRaisesRegex(ValueError, "another compiler"):
            self.check("b" * 64)

    def test_changed_runtime_source_needs_a_new_run(self):
        self.write(self.root / SOURCE, "two")
        self.commit()
        with self.assertRaisesRegex(ValueError, "sources changed since the run.*" + SOURCE):
            self.check()


if __name__ == "__main__":
    unittest.main()
