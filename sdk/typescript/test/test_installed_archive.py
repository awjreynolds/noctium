"""Offline SDK archive controls. Optionally pass --archive PATH for an isolated npm install."""
from contextlib import contextmanager
import gzip
import hashlib
import io
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

from replay_host import proof_passed
from installed.archive import CHUNK, FILES, WASM, validate_archive_pins, verify_archive

ROOT = Path(__file__).resolve().parents[3]
ARCHIVE = None
MARKER = "PRIVATE-ARCHIVE-MARKER"


@contextmanager
def altered(path):
    # Preserve the length, including for the large WASM file.
    with path.open("r+b") as stream:
        stream.seek(-1, 2)
        last = stream.read(1)
        stream.seek(-1, 2)
        stream.write(bytes([last[0] ^ 1]))
    try:
        yield
    finally:
        with path.open("r+b") as stream:
            stream.seek(-1, 2)
            stream.write(last)


def package_tree(work):
    return work / "node_modules/@noctium/sdk"


def pack(work, dest, *, omit=None, extra=None):
    with tarfile.open(dest, "w:gz", format=tarfile.USTAR_FORMAT, compresslevel=1) as archive:
        for name in sorted(FILES):
            if name != omit:
                def canonical(entry):
                    entry.mode = 0o755 if entry.name == "package/node/noctium_node.node" else 0o644
                    return entry

                archive.add(package_tree(work) / name, arcname="package/" + name, filter=canonical)
        if extra:
            archive.addfile(extra, io.BytesIO(b""))


def package_checker(record):
    """Return the package check with the given record as its reviewed edition."""
    edition = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-edition.py"))
    edition.update(CURRENT_RECORD=record, CURRENT_RECORD_PIN=hashlib.sha256(record.read_bytes()).hexdigest())
    checker = runpy.run_path(str(ROOT / "sdk/typescript/test/check-replay-package.py"))

    def check(work, tarball):
        with patch.object(runpy, "run_path", return_value=edition):
            checker["verify_package"](work, tarball)

    return check


class InstalledArchive(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        parent = ROOT / "build/experiments"
        parent.mkdir(parents=True, exist_ok=True)
        cls.scratch = Path(cls.enterClassContext(tempfile.TemporaryDirectory(dir=parent, prefix="sdk-archive.")))
        cls.base = cls.scratch / "base"
        cls.base.mkdir()
        cls.archive = ARCHIVE or cls.scratch / "fixture.tgz"
        if ARCHIVE:
            (cls.base / "package.json").write_text('{"private":true,"type":"module"}')
            subprocess.run(["npm", "install", "--offline", "--ignore-scripts", "--no-audit", "--no-fund",
                            "--prefix", cls.base, "--cache", cls.scratch / "cache", ARCHIVE], check=True)
        else:
            for name in FILES:
                path = package_tree(cls.base) / name
                path.parent.mkdir(parents=True, exist_ok=True)
                payload = b"x" * (2 * CHUNK + 1) if name.endswith(".wasm") else b""
                path.write_bytes(name.encode() + payload)
            pack(cls.base, cls.archive)
        (cls.base / "web").mkdir()
        for name in WASM:
            shutil.copyfile(package_tree(cls.base) / name, cls.base / name)
        (cls.base / "web/app.js").write_text("unrelated application bundle")

    def setUp(self):
        work = self.enterContext(tempfile.TemporaryDirectory(dir=self.scratch))
        self.work = Path(work)
        self.package = package_tree(self.work)
        shutil.copytree(package_tree(self.base), self.package)
        shutil.copytree(self.base / "web", self.work / "web")

    def refuse(self, reason, path=None):
        with self.assertRaisesRegex(ValueError, f"^invalid SDK archive or installed files: {reason}$"):
            verify_archive(self.work, path or self.archive)

    def test_closed_public_map(self):
        pins = verify_archive(self.work, self.archive)
        self.assertEqual(len(pins), 26)
        self.assertEqual(len(WASM), 4)
        self.assertEqual(pins.keys(), FILES)
        for name in FILES:
            with (self.package / name).open("rb") as stream:
                self.assertEqual(pins[name], hashlib.file_digest(stream, "sha256").hexdigest())
        for bad in (None, pins | {MARKER: "0" * 64}, {k: v for k, v in pins.items() if k != "LICENSE"},
                    *(pins | {"LICENSE": v} for v in (False, "A" * 64, "0" * 63, MARKER))):
            reason = "digest encoding" if bad and bad.keys() == FILES else "inventory"
            with self.assertRaisesRegex(ValueError, f"^invalid SDK archive or installed files: {reason}$"):
                validate_archive_pins(bad)

    def test_member_modes_are_independent_of_the_build_umask(self):
        with tarfile.open(self.archive, "r:gz") as archive:
            for member in archive:
                expected = 0o755 if member.name == "package/node/noctium_node.node" else 0o644
                self.assertEqual(member.mode, expected, member.name)
        changed = self.work / "permissions.tgz"
        with tarfile.open(self.archive, "r:gz") as original, tarfile.open(
                changed, "w:gz", format=tarfile.USTAR_FORMAT, compresslevel=1) as archive:
            for member in original:
                if member.name == "package/package.json":
                    member.mode = 0o600
                archive.addfile(member, original.extractfile(member))
        self.refuse("member mode", changed)

    def test_an_incomplete_inventory_is_refused(self):
        pins = verify_archive(self.work, self.archive)
        for name in FILES:
            with (
                self.subTest(name=name),
                self.assertRaisesRegex(ValueError, "^invalid SDK archive or installed files: inventory$"),
            ):
                validate_archive_pins({key: value for key, value in pins.items() if key != name})

    def test_replay_package_must_match_reviewed_typescript_output(self):
        sdk = ROOT / "sdk/typescript"
        emitted = self.work / "emitted"
        subprocess.run([sdk / "node_modules/.bin/tsc", "-p", sdk / "tsconfig.json",
                        "--outDir", emitted], check=True)
        for host in ("node", "web"):
            for name in ("proof.mjs", "proof.d.mts", "proof-worker.mjs", "transaction.mjs"):
                shutil.copyfile(ROOT / "sdk" / host / name, self.package / host / name)
        shutil.copyfile(ROOT / "sdk/node/index.mjs", self.package / "node/index.mjs")
        for name in ("index", "binding", "transaction", "transaction-host"):
            for suffix in (".js", ".d.ts"):
                shutil.copyfile(emitted / (name + suffix), self.package / "typescript/dist" / (name + suffix))
        # Native addons are host-specific and have no source-byte comparison.
        (self.package / "node/noctium_node.node").write_bytes(b"synthetic native addon")

        sources = {f"sdk/typescript/src/{name}": hashlib.sha256((sdk / "src" / name).read_bytes()).hexdigest()
                   for name in ("binding.ts", "transaction-host.ts")}
        record = self.work / "edition.json"
        record.write_text(json.dumps({"sourceSha256": sources}))
        check = package_checker(record)

        for member, reason in (
            (None, None),
            ("node/transaction.mjs", "node/transaction.mjs differs from the current source"),
            ("web/transaction.mjs", "web/transaction.mjs differs from the current source"),
            ("web/proof.d.mts", "web/proof.d.mts differs from the current source"),
            ("node/proof.d.mts", "node/proof.d.mts differs from the current source"),
            ("typescript/dist/binding.d.ts", "binding.d differs from the reviewed edition build"),
            ("typescript/dist/binding.js", "binding differs from the reviewed edition build"),
            ("typescript/dist/transaction.js", "transaction differs from the reviewed edition build"),
            ("typescript/dist/transaction-host.js", "transaction-host differs from the reviewed edition build"),
            ("typescript/dist/transaction-host.d.ts", "transaction-host.d differs from the reviewed edition build"),
        ):
            with self.subTest(member=member):
                case = Path(self.enterContext(tempfile.TemporaryDirectory(dir=self.work)))
                shutil.copytree(self.package, package_tree(case))
                shutil.copytree(self.work / "web", case / "web")
                if member is not None:
                    candidate = package_tree(case) / member
                    candidate.write_bytes(candidate.read_bytes() + b"\n// Alternate portable module.\n")
                tarball = case / "portable.tgz"
                pack(case, tarball)
                verify_archive(case, tarball)
                if member is None:
                    check(case, tarball)
                    continue
                with self.assertRaises(SystemExit) as refused:
                    check(case, tarball)
                self.assertEqual(refused.exception.code, "installed SDK " + reason)

        tarball = self.work / "portable.tgz"
        pack(self.work, tarball)
        for source in sources:
            with self.subTest(source=source):
                record.write_text(json.dumps({"sourceSha256": sources | {source: "0" * 64}}))
                case = Path(self.enterContext(tempfile.TemporaryDirectory(dir=self.work)))
                shutil.copytree(self.package, package_tree(case))
                shutil.copytree(self.work / "web", case / "web")
                with self.assertRaisesRegex(ValueError, Path(source).name):
                    package_checker(record)(case, tarball)

    def test_chrome_verdict_must_match_the_selected_proof_mode(self):
        normal = {"passed": True, "publicBytes": 128,
                  "calls": ["cache", "cache", "lookup", "cache", "lookup"]}
        refused = ["cache-1", "cache-2", "cache-3", "lookup-1", "lookup-2", "lookup-both"]
        modes = {
            "--installed-normal": dict(normal, refusedCallbacks=refused),
            "--installed-broken": {"passed": True, "rejected": "unavailable_capability"},
            "--proof": dict(normal, staleReplyRejected=True, pendingCancellation=True),
        }
        for mode, expected in modes.items():
            with self.subTest(mode=mode):
                for name, value in modes.items():
                    self.assertEqual(proof_passed(value, mode), name == mode)
                self.assertFalse(proof_passed(expected, "--unknown"))
                for key in expected:
                    self.assertFalse(proof_passed({k: v for k, v in expected.items() if k != key}, mode))
                for bad in [None, [], {"passed": True}, dict(expected, passed=1),
                            dict(expected, extra="private"), dict(expected, rejected="other")]:
                    self.assertFalse(proof_passed(bad, mode))
                if "calls" in expected:
                    self.assertFalse(proof_passed(dict(expected, calls=normal["calls"][::-1]), mode))
                    for size in [True, 0, -1, 1.0, "1"]:
                        self.assertFalse(proof_passed(dict(expected, publicBytes=size), mode))
        for key in ("staleReplyRejected", "pendingCancellation"):
            self.assertFalse(proof_passed({**modes["--proof"], key: 1}, "--proof"))
        for callbacks in (refused[:-1], refused[::-1], refused + [MARKER],
                          refused + [refused[-1]], ",".join(refused), True):
            with self.subTest(callbacks=callbacks):
                self.assertFalse(proof_passed(dict(normal, refusedCallbacks=callbacks), "--installed-normal"))

    def test_each_install_and_served_copy_must_match(self):
        for root, names in [(self.package, FILES), (self.work, WASM)]:
            for name in names:
                with self.subTest(name=name, installed=root == self.package), altered(root / name):
                    self.refuse("file bytes")
        # Agreement between the two copies alone is insufficient.
        name = "web/noctium_witness_bg.wasm"
        with altered(self.package / name), altered(self.work / name):
            self.refuse("file bytes")

    def test_served_browser_adapter_requires_a_separate_replay_pin(self):
        from replay_corpus import verify_replay_browser_adapter

        name = "web/transaction.mjs"
        served = self.work / name
        served.write_bytes(b"// Synthetic served bundle")
        approved = hashlib.sha256(served.read_bytes()).hexdigest()
        installed = verify_archive(self.work, self.archive)
        self.assertNotEqual(installed[name], approved)
        with patch("replay_corpus.REPLAY_BROWSER_ADAPTER", approved):
            self.assertEqual(verify_replay_browser_adapter(served), approved)
            with altered(served):
                self.assertEqual(verify_archive(self.work, self.archive), installed)
                with self.assertRaisesRegex(ValueError, "^unexpected SDK replay browser adapter$"):
                    verify_replay_browser_adapter(served)
            with self.assertRaisesRegex(ValueError, "^unexpected SDK replay browser adapter$"):
                verify_replay_browser_adapter(self.package / name)

    def test_missing_extra_and_linked_entries(self):
        for path in [self.package / "node/index.mjs", self.work / "web/noctium_witness.js"]:
            stored = path.rename(self.work / MARKER)
            self.refuse("package contents" if path.is_relative_to(self.package) else "served files")
            path.symlink_to(stored)
            self.refuse("file type")
            path.unlink()
            path.hardlink_to(stored)
            self.refuse("hard link")
            path.unlink()
            stored.rename(path)
        for path in [self.package / MARKER, self.work / "web" / ("noctium_witness" + MARKER)]:
            path.write_bytes(b"")
            self.refuse("package contents" if path.is_relative_to(self.package) else "served files")
            path.unlink()
        (self.package / "node" / MARKER).mkdir()
        self.refuse("package contents")

    def test_parent_links_are_not_installations(self):
        for path in [self.package / "typescript/dist", self.package, self.work / "node_modules",
                     self.work / "web"]:
            saved = path.rename(self.work / MARKER)
            path.symlink_to(saved, target_is_directory=True)
            self.refuse("package directory" if path.is_relative_to(self.package) else "installation directory")
            path.unlink()
            saved.rename(path)

    def test_archive_must_match_the_same_ordinary_members(self):
        tarball = self.work / "changed.tgz"
        pack(self.work, tarball, omit="README.md")
        self.refuse("member header", tarball)
        for name in ("package/README.md", "package/" + MARKER, "package/node/../README.md", "/README.md"):
            pack(self.work, tarball, extra=tarfile.TarInfo(name))
            self.refuse("end marker", tarball)
        for kind in [tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.DIRTYPE, tarfile.FIFOTYPE]:
            entry = tarfile.TarInfo("package/README.md")
            entry.type = kind
            if kind in (tarfile.SYMTYPE, tarfile.LNKTYPE):
                entry.linkname = MARKER
            pack(self.work, tarball, omit="README.md", extra=entry)
            self.refuse("member type", tarball)
        with altered(self.package / "node/transaction.mjs"):
            pack(self.work, tarball)
        self.refuse("file bytes", tarball)

    def test_truncated_and_appended_streams(self):
        tarball = self.work / "changed.tgz"
        shutil.copyfile(self.archive, tarball)
        with tarball.open("r+b") as stream:
            stream.truncate(tarball.stat().st_size - 4)
        self.refuse("archive stream", tarball)
        shutil.copyfile(self.archive, tarball)
        with gzip.open(tarball, "ab") as more:
            more.write(tarfile.TarInfo("package/" + MARKER).tobuf())
        self.refuse("trailing data", tarball)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--archive"]:
        ARCHIVE = Path(sys.argv[2]).resolve(strict=True)
        del sys.argv[1:3]
    unittest.main()
