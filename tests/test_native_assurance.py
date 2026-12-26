"""The runner of the patched native tests refuses a driver or helper that nobody has read."""
import re
import runpy
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
RUNNER = runpy.run_path(str(ROOT / "scripts/proofs/run-native-assurance.py"))
HUNK = re.compile(r"^@@ -(\d+),\d+ \+\d+,\d+ @@.*\n", re.M)


class NativeAssuranceTest(unittest.TestCase):
    def test_refuses_one_changed_byte_in_each_reviewed_file(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for suite, files in RUNNER["PINS"].items():
                for name in files:
                    copy = root / "runtime/tests" / name
                    copy.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ROOT / "runtime/tests" / name, copy)
                RUNNER["require_reviewed"](root, suite)
                for name in files:
                    with self.subTest(suite=suite, file=name):
                        copy = root / "runtime/tests" / name
                        data = copy.read_bytes()
                        copy.write_bytes(data[:-1] + b" ")
                        message = f"Review changed test driver {copy.name} before replay"
                        with self.assertRaisesRegex(SystemExit, f"^{message}$"):
                            RUNNER["require_reviewed"](root, suite)
                        copy.write_bytes(data)

    def test_a_run_stops_at_a_changed_driver_before_it_patches_or_builds(self):
        run = RUNNER["run"]
        with tempfile.TemporaryDirectory() as directory:
            root, scratch = Path(directory, "root"), Path(directory, "scratch")
            driver = root / "runtime/tests/confidential_token.rs"
            driver.parent.mkdir(parents=True)
            driver.write_text("changed")
            with mock.patch.dict(run.__globals__, ROOT=root), \
                    mock.patch("subprocess.run") as start:
                with self.assertRaisesRegex(SystemExit, "^Review changed test driver"):
                    run(scratch, "confidential_token", False, [])
            start.assert_not_called()

    def test_the_harness_patch_applies_to_the_pinned_driver(self):
        driver = ROOT / "runtime/tests/confidential_token.rs"
        with tempfile.TemporaryDirectory() as directory:
            copy = Path(directory, "runtime/tests/confidential_token.rs")
            copy.parent.mkdir(parents=True)
            shutil.copyfile(driver, copy)
            RUNNER["patch_driver"](directory)
            self.assertNotEqual(copy.read_bytes(), driver.read_bytes())

    def test_each_hunk_of_the_harness_patch_names_its_own_line(self):
        driver = (ROOT / "runtime/tests/confidential_token.rs").read_text().splitlines()
        patch = (RUNNER["EXTENSIONS"] / "harness.patch").read_text()
        hunks = HUNK.split(patch)[1:]
        self.assertTrue(hunks)
        for start, body in zip(hunks[::2], hunks[1::2], strict=True):
            with self.subTest(line=start):
                before = [line[1:] for line in body.splitlines() if not line.startswith("+")]
                first = int(start) - 1
                self.assertEqual(driver[first:first + len(before)], before)

    def test_pins_every_helper_that_a_driver_loads(self):
        for suite, files in RUNNER["PINS"].items():
            driver = (ROOT / "runtime/tests" / f"{suite}.rs").read_text()
            loaded = {line.split('"')[1] for line in driver.splitlines()
                      if line.startswith("#[path = ")}
            self.assertEqual(loaded | {f"{suite}.rs"}, files.keys())


if __name__ == "__main__":
    unittest.main()
