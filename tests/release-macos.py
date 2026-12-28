import shutil
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts/release"))
import archive


class Deployment(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.folder = Path(work.name)

    def object(self, version):
        path = self.folder / f"target-{version}.o"
        subprocess.run(["/usr/bin/clang", "-x", "c", "-", "-c", "-o", path,
                        f"-mmacosx-version-min={version}"], input=b"int value;", check=True)
        return path

    def test_sandboxed_node_with_checkout_log(self):
        script = Path(archive.ROOT, "scripts/release/check-candidate.sh").read_text()
        isolated = script[script.index("isolated() {"):script.index("reject() {")]
        log = self.folder.resolve() / "checkout.log"
        with log.open("w") as output:
            result = subprocess.run(
                ["/bin/bash", "-c", "set -eo pipefail\n" + isolated +
                 r"""tmp=$1
policy="(version 1)(allow default)(deny network*)(deny file-read* file-write* (literal \"$2\"))"
isolated "$3" -e 'console.log("started")'
""", "test", self.folder, log, shutil.which("node")],
                stdout=output, stderr=subprocess.STDOUT)
        self.assertEqual(result.returncode, 0, log.read_text())
        self.assertEqual(log.read_text().strip(), "started")

    def test_object_ceiling(self):
        self.object("13.5")
        self.assertEqual(archive.inspect(self.folder, [])[0], (13, 5))
        for version in ("13.5.1", "15.0", "26.0"):
            path = self.object(version)
            self.assertIn(f"{path.name} requires macOS {version}, target 13.5",
                          archive.inspect(self.folder, [])[2])

    def test_renamed_archive_with_later_member(self):
        objects = [self.object(version) for version in ("11.0", "15.0", "13.5")]
        subprocess.run(["/usr/bin/ar", "rcs", self.folder / "objects", *objects], check=True)
        for path in objects:
            path.unlink()
        self.assertIn("objects requires macOS 15.0, target 13.5",
                      archive.inspect(self.folder, [])[2])


if __name__ == "__main__":
    unittest.main()
