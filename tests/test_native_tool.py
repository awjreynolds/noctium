import contextlib
import io
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
import runpy
from unittest import mock

TOOL = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/zkir/native_tool.py"))
SETTINGS = TOOL["verified_tool"].__globals__


class MachineHostTest(unittest.TestCase):
    def test_this_machine_has_the_name_that_the_bootstrap_writes(self):
        script = "process.stdout.write(`${process.platform}-${process.arch}`)"
        named = subprocess.run(["node", "-e", script], check=True, capture_output=True, text=True)
        self.assertEqual(TOOL["machine_host"](), named.stdout)


class NativeToolTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        (self.directory / "bin").mkdir()
        self.binary = self.directory / "bin/zkir"
        self.binary.write_bytes(b"program")
        self.reviewed = json.loads(TOOL["REVIEWED"].read_bytes())
        self.machine("darwin", "arm64")

    def machine(self, system, processor):
        for name, replacement in (("sys.platform", system),
                                  ("platform.machine", lambda: processor)):
            patch = mock.patch(name, replacement)
            patch.start()
            self.addCleanup(patch.stop)

    def manifest(self, **changes):
        build = {**self.reviewed, "binarySha256": TOOL["digest"](self.binary), **changes}
        (self.directory / "build-manifest.json").write_text(json.dumps(build))

    def review(self, program):
        path = self.directory / "reviewed.json"
        path.write_text(json.dumps({**self.reviewed, "binarySha256": TOOL["digest"](program)}))
        patch = mock.patch.dict(SETTINGS, REVIEWED=path)
        patch.start()
        self.addCleanup(patch.stop)

    def verify(self):
        output = io.StringIO()
        with contextlib.redirect_stderr(output):
            found = TOOL["verified_tool"](self.directory)
        return found, output.getvalue()

    def refused(self, reason):
        with self.assertRaisesRegex(TOOL["ToolError"], reason):
            self.verify()

    def test_the_reviewed_program_is_accepted_without_a_notice(self):
        self.review(self.binary)
        self.manifest()
        self.assertEqual(self.verify(), (self.binary, ""))

    def test_another_program_with_a_matching_manifest_is_refused(self):
        self.manifest()
        self.refused("is not the reviewed program for darwin-arm64.*request a digest review")

    def test_a_manifest_cannot_name_another_host_than_the_machine(self):
        for host in ("linux-x64", "darwin-x64", None):
            with self.subTest(host=host):
                self.manifest(host=host)
                self.refused(f"was built on {host}, but this machine is darwin-arm64")

    def test_a_build_on_another_host_is_accepted_with_a_notice(self):
        for system, processor, host in (("linux", "x86_64", "linux-x64"),
                                        ("linux", "aarch64", "linux-arm64"),
                                        ("darwin", "x86_64", "darwin-x64"),
                                        ("win32", "AMD64", "win32-x64")):
            with self.subTest(host=host):
                self.machine(system, processor)
                self.manifest(host=host)
                found, notice = self.verify()
                self.assertEqual(found, self.binary)
                self.assertIn(f"has no reviewed digest for {host}", notice)

    def test_another_source_compiler_or_lock_is_refused(self):
        for field in sorted(self.reviewed.keys() - {"host", "binarySha256"}):
            with self.subTest(field=field):
                self.manifest(**{field: "other"})
                self.refused(field)

    def test_a_program_other_than_its_manifest_is_refused(self):
        self.manifest()
        self.binary.write_bytes(b"other")
        self.refused("is not the program that its build manifest names")


if __name__ == "__main__":
    unittest.main()
