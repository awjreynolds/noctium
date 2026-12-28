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

    def test_links_must_survive_relocation(self):
        source = self.folder / "source"
        source.mkdir()
        target = source / "file"
        target.write_text("TEST")
        link = source / "link"
        link.symlink_to(target)
        self.assertIn("link points outside the release", archive.inspect(source, [])[2])
        link.unlink()
        link.symlink_to(target.name)
        moved = self.folder / "moved"
        shutil.copytree(source, moved, symlinks=True)
        shutil.rmtree(source)
        self.assertEqual((moved / "link").read_text(), "TEST")
        self.assertNotIn("link points outside the release", archive.inspect(moved, [])[2])
        (moved / "extra").symlink_to("../outside")
        (self.folder / "outside").write_text("TEST")
        with self.assertRaisesRegex(archive.PackError, "extra points outside the release"):
            archive.write_archive(moved, self.folder / "outside.tar.xz", 1)
        (moved / "extra").unlink()
        (moved / "file").unlink()
        with self.assertRaisesRegex(archive.PackError, "link points outside the release"):
            archive.write_archive(moved, self.folder / "bad.tar.xz", 1)

    def test_every_object_requires_macos(self):
        other = self.folder / "other.o"
        subprocess.run(["/usr/bin/clang", "-target", "arm64-apple-ios13.0", "-x", "c", "-",
                        "-c", "-o", other], input=b"int other;", check=True)
        with self.subTest(kind="object"):
            self.assertIn("other.o has no macOS build version", archive.inspect(self.folder, [])[2])
        mac = self.object("13.0")
        for index, members in enumerate(((mac, other), (other, mac), (other,), (mac, other, mac))):
            with self.subTest(index=index):
                path = self.folder / f"objects-{index}"
                subprocess.run(["/usr/bin/ar", "rcs", path, *members], check=True)
                with self.assertRaisesRegex(archive.PackError, "macOS build version"):
                    archive.archive_version(path)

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
