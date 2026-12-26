"""Tests for scripts/zkir/published_tool.py."""

import io
from pathlib import Path
import runpy
import tempfile
import unittest
import zipfile

ROOT = Path(__file__).resolve().parents[1]
tool = runpy.run_path(str(ROOT / "scripts/zkir/published_tool.py"))
PROGRAMS = tool["RELEASES"]["compactc"]["programs"]
ASSETS = tool["RELEASES"]["compactc"]["assets"]
HOST = tool["release_platform"]("Linux", "x86_64")
ASSET = f"compactc_v{tool['RELEASES']['compactc']['version']}_{HOST}.zip"


def archive(program: bytes) -> bytes:
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w") as file:
        file.writestr("zkir-v4", program)
    return buffer.getvalue()


class PublishedTool(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)
        saved = ASSETS[ASSET], dict(PROGRAMS[HOST])
        self.addCleanup(lambda: (ASSETS.update({ASSET: saved[0]}), PROGRAMS[HOST].update(saved[1])))

    def test_every_platform_has_its_own_program_pin(self):
        self.assertEqual(set(PROGRAMS), set(tool["PLATFORMS"].values()))
        pins = [programs["zkir-v4"] for programs in PROGRAMS.values()]
        self.assertEqual(len(set(pins)), len(pins))
        for pin in pins:
            self.assertRegex(pin, r"\Asha256:[0-9a-f]{64}\Z")

    def test_a_platform_without_a_release_is_refused(self):
        with self.assertRaisesRegex(ValueError, "publishes no zkir-v4 for Windows AMD64"):
            tool["release_platform"]("Windows", "AMD64")

    def test_another_program_is_refused_before_it_runs(self):
        marker, program = self.directory / "ran", self.directory / "zkir-v4"
        program.write_text(f"#!/bin/sh\ntouch '{marker}'\necho midnight-zkir 4.0.0-rc.2\n")
        program.chmod(0o755)
        with self.assertRaisesRegex(ValueError, "is not the published zkir-v4"):
            tool["published_program"](program)
        self.assertFalse(marker.exists())

    def test_a_pinned_program_with_another_version_is_refused(self):
        program = self.directory / "zkir-v4"
        program.write_text("#!/bin/sh\necho midnight-zkir 3.2.0\n")
        program.chmod(0o755)
        host = tool["release_platform"]()
        saved = PROGRAMS[host]["zkir-v4"]
        self.addCleanup(PROGRAMS[host].update, {"zkir-v4": saved})
        PROGRAMS[host]["zkir-v4"] = tool["sha256"](program.read_bytes())
        with self.assertRaisesRegex(ValueError, "reports another version"):
            tool["published_program"](program)

    def test_a_changed_archive_writes_nothing(self):
        with self.assertRaisesRegex(ValueError, "is not the published archive"):
            tool["unpack"](archive(b"other"), HOST, self.directory / "out")
        self.assertFalse((self.directory / "out").exists())

    def test_a_changed_program_in_the_archive_writes_nothing(self):
        data = archive(b"other")
        ASSETS[ASSET] = tool["sha256"](data)
        with self.assertRaisesRegex(ValueError, "holds another zkir-v4"):
            tool["unpack"](data, HOST, self.directory / "out")
        self.assertFalse((self.directory / "out").exists())

    def test_the_pinned_program_is_written_and_executable(self):
        data = archive(b"program")
        ASSETS[ASSET] = tool["sha256"](data)
        PROGRAMS[HOST]["zkir-v4"] = tool["sha256"](b"program")
        program = tool["unpack"](data, HOST, self.directory / "out")
        self.assertEqual(program.read_bytes(), b"program")
        self.assertEqual(program.stat().st_mode & 0o777, 0o755)


if __name__ == "__main__":
    unittest.main()
