import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = "scripts/release/build-local.sh"
COMMANDS = {
    "uname": "echo Darwin arm64",
    "df": "printf 'head\\ndisk 0 0 %s\\n' \"$FREE_KIB\"",
    "lake": "echo reached the build; exit 7",
}


class LocalBuildSpace(unittest.TestCase):
    def build(self, free_gib, **limit):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / SCRIPT).parent.mkdir(parents=True)
            shutil.copy(ROOT / SCRIPT, root / SCRIPT)
            target = Path(SCRIPT).with_name("macos-target")
            shutil.copy(ROOT / target, root / target)
            for name, body in COMMANDS.items():
                command = root / "bin" / name
                command.parent.mkdir(exist_ok=True)
                command.write_text(f"#!/bin/sh\n{body}\n")
                command.chmod(0o755)
            env = {name: value for name, value in os.environ.items() if name != "NOCTIUM_MIN_FREE_GIB"}
            env |= {"PATH": f"{root / 'bin'}:{env['PATH']}", "FREE_KIB": str(free_gib << 20), **limit}
            done = subprocess.run(["bash", root / SCRIPT], env=env, text=True, capture_output=True)
            return done.returncode, (done.stdout + done.stderr).strip()

    def test_the_default_limit_is_60_gib(self):
        self.assertEqual(self.build(59), (1, "Need 60 GiB free"))
        self.assertEqual(self.build(60), (7, "reached the build"))

    def test_a_job_can_name_a_smaller_limit(self):
        self.assertEqual(self.build(4, NOCTIUM_MIN_FREE_GIB="5"), (1, "Need 5 GiB free"))
        self.assertEqual(self.build(5, NOCTIUM_MIN_FREE_GIB="5"), (7, "reached the build"))

    def test_a_limit_that_is_no_positive_number_is_refused(self):
        for limit in ("0", "-1", "five", "5 GiB"):
            with self.subTest(limit=limit):
                self.assertEqual(self.build(100, NOCTIUM_MIN_FREE_GIB=limit),
                                 (1, "NOCTIUM_MIN_FREE_GIB must be a whole number of GiB"))


if __name__ == "__main__":
    unittest.main()
