"""Check what the release packer and the installer refuse, with small folders of real programs."""

import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "scripts/release"
INSTALL, SIGN = TOOLS / "install.sh", TOOLS / "sign.sh"
ARCHIVE = runpy.run_path(str(TOOLS / "archive.py"))
NOTICES = sys.modules["notices"]
PackError = ARCHIVE["PackError"]
PLATFORM = "macos-arm64"
ANSWERS = {"bin/noctium": "Noctium 0.1.0 (Lean 4.35.0)", "libexec/node": None}
COMMIT = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, check=True,
                        capture_output=True, text=True).stdout.strip()


def program(path, answer, *flags):
    path.parent.mkdir(parents=True, exist_ok=True)
    source = f'#include <stdio.h>\nint main(void) {{ puts({json.dumps(answer)}); return 0; }}\n'
    subprocess.run(["/usr/bin/clang", "-x", "c", "-", "-o", path, "-mmacosx-version-min=13.5", *flags], input=source,
                   text=True, check=True, capture_output=True)


def held(name):
    return subprocess.run(["git", "show", f"{COMMIT}:{name}"], cwd=ROOT, check=True,
                          capture_output=True).stdout


def small_release(folder):
    """Write a release folder with every required part and small programs."""
    node = subprocess.run(["node", "--version"], check=True, capture_output=True,
                          text=True).stdout.strip()
    for name in ARCHIVE["PROGRAMS"]:
        program(folder / name, ANSWERS.get(name) or (node if name.endswith("node") else name))
    for name in ARCHIVE["PARTS"]:
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(name)
    for name, source in ARCHIVE["SOURCES"].items():
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(held(source))
    (folder / "scripts/project-parameters.ts").write_bytes(held("scripts/project-parameters.ts"))
    (folder / "scripts/project-host.ts").write_bytes(held("scripts/project-host.ts"))
    for name in ("LICENSE", "LICENSES"):
        (folder / "toolchain" / name).write_text(name)
    (folder / "toolchain/lib").mkdir()
    (folder / "toolchain/lib/lib.1").write_text("library")
    (folder / "toolchain/lib/lib").symlink_to("lib.1")
    releases = json.loads(held("midnight-releases.json"))["releases"]
    zkir = next(item for item in releases if item["name"] == "zkir")
    (folder / "profiles/native-zkir.json").write_text(
        json.dumps({"revision": zkir["commit"], "rust": "1.100.0"}))
    (folder / "profiles/pins.json").write_bytes(ARCHIVE["release_profile"]())


def run(*command, **options):
    return subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                          **options)


def signing_key(folder, name):
    key = folder / f"TEST-{name}"
    subprocess.run(["/usr/bin/ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-C", "throwaway test",
                    "-f", key], check=True)
    return key


def relist(downloads, key):
    """Sign the present archives again, as a careless builder with the real key would."""
    for path in (*downloads.glob("*.sha256*"), downloads / "noctium-release.pub"):
        path.unlink(missing_ok=True)
    signer = downloads.parent / "TEST-signer"
    signer.mkdir(exist_ok=True)
    for tool in (SIGN, INSTALL):
        shutil.copy2(tool, signer)
    fingerprint = run("ssh-keygen", "-lf", f"{key}.pub").stdout.split()[1]
    (signer / "owner.json").write_text(json.dumps({"signerFingerprint": fingerprint}))
    done = run(signer / SIGN.name, downloads, key)
    if done.returncode:
        raise AssertionError(done.stderr)


class Installer(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.work = Path(work.name).resolve()
        self.downloads = self.work / "downloads"
        self.downloads.mkdir()
        self.dest = self.work / "installed"
        key = signing_key(self.work, "installer")
        self.signers = self.work / "signers"
        version = "0.1.0-rehearsal"
        root = self.work / f"noctium-{version}-macos-arm64"
        program = root / "bin/noctium"
        program.parent.mkdir(parents=True)
        program.write_text("#!/bin/sh\necho 'Noctium TEST (Lean TEST)'\n")
        program.chmod(0o755)
        (root / "release.json").write_text(json.dumps(dict(
            platform="macos-arm64", version=version, problems=0,
            minimumSystem="13.5", compilerVersion="TEST", commit="TEST")))
        ARCHIVE["write_lists"](root, {})
        self.archive = self.downloads / f"{root.name}.tar.xz"
        subprocess.run(["/usr/bin/tar", "-cJf", self.archive, "-C", self.work, root.name], check=True)
        run(SIGN, "--rehearsal", self.downloads, key, check=True)
        self.public = self.downloads / "noctium-TEST-release.pub"
        shutil.copyfile(self.public, self.signers)

    def install(self, step=":", key=None):
        hook = self.work / "mkdir"
        hook.write_text(f'#!/bin/sh\ncase "$1" in */unpacked) {step} || exit 1 ;; esac\nexec /bin/mkdir "$@"\n')
        hook.chmod(0o755)
        result = run(self.downloads / "install.sh", "--rehearsal", "install",
                     self.downloads, key or self.signers, self.dest,
                     env={"PATH": f"{self.work}:/usr/bin:/bin", "ARCHIVE": str(self.archive),
                          "DEST": str(self.dest)})
        self.assertEqual(list(self.work.glob(".noctium-check.*")), [])
        return result

    def test_install_uses_checked_bytes(self):
        result = self.install('rm "$ARCHIVE"')
        self.assertFalse(self.archive.exists())
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("INSTALLED Noctium TEST", result.stdout)
        self.assertTrue((self.dest / "bin/noctium").is_file())

    def test_destination_must_be_new_at_publication(self):
        for kind, step in (("directory", '/bin/mkdir "$DEST"'), ("link", 'ln -s downloads "$DEST"')):
            self.dest = self.work / kind
            with self.subTest(step=step):
                before = set(self.downloads.iterdir())
                result = self.install(step)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn("REFUSED cannot install", result.stderr)
                self.assertEqual(set(self.downloads.iterdir()), before)
                if self.dest.is_symlink():
                    self.dest.unlink()
                else:
                    self.dest.rmdir()

    def test_staging_requires_private_control(self):
        shared = self.work / "shared"
        child = shared / "child"
        child.mkdir(parents=True)
        for mode in (0o777, 0o775, 0o757, 0o755):
            shared.chmod(mode)
            if mode == 0o755:
                run("/bin/chmod", "+a", "everyone allow delete_child", shared, check=True)
            for parent in (shared, child):
                with self.subTest(mode=oct(mode), parent=parent):
                    self.dest = parent / f"dest-{mode}"
                    result = self.install()
                    self.assertIn("REFUSED unsafe staging parent", result.stderr)
                    self.assertFalse(self.dest.exists())
                    self.assertEqual(list(parent.glob(".noctium-check.*")), [])
            result = run(INSTALL, "--rehearsal", "verify", self.downloads, self.signers,
                         env={"TMPDIR": str(child), "PATH": "/usr/bin:/bin"})
            self.assertIn("REFUSED unsafe staging parent", result.stderr)

    def test_verify_relative_temp(self):
        result = run(INSTALL, "--rehearsal", "verify", self.downloads, self.signers,
                     env={"TMPDIR": ".", "PATH": "/usr/bin:/bin"}, cwd=self.work)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("VERIFIED Noctium TEST", result.stdout)
        self.assertEqual(list(self.work.glob(".noctium-check.*")), [])

    def test_signers_must_be_outside_downloads(self):
        nested = self.downloads / "keys"
        nested.mkdir()
        shutil.copyfile(self.public, nested / "signers")
        alias = self.work / "alias"
        alias.symlink_to(self.public)
        hard = self.work / "hard"
        hard.hardlink_to(self.public)
        external = self.work / "external"
        external.symlink_to(self.signers)
        outward = self.downloads / "outward"
        outward.symlink_to(self.work)
        for action in ("verify", "install"):
            for index, key in enumerate((self.public, nested / "signers", alias, hard,
                                         outward / "signers", self.signers, external)):
                with self.subTest(action=action, key=key):
                    self.dest = self.work / f"installed-{index}"
                    result = (self.install(key=key) if action == "install" else
                              run(INSTALL, "--rehearsal", action, self.downloads, key))
                    if key in (self.signers, external):
                        self.assertEqual(result.returncode, 0, result.stderr)
                    else:
                        self.assertEqual(result.returncode, 1, result.stdout)
                        self.assertIn("REFUSED public key must be outside", result.stderr)
                        self.assertFalse(self.dest.exists())


class ReleaseProfiles(unittest.TestCase):
    def setUp(self):
        work = TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.folder = Path(work.name)
        profiles = self.folder / "profiles"
        profiles.mkdir()
        self.target = profiles / "midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
        self.target.write_bytes(held("profiles/" + self.target.name))
        self.path = profiles / "pins.json"
        self.raw = subprocess.check_output([sys.executable, "-B", ROOT / "scripts/project_pins.py", "--release"])
        self.path.write_bytes(self.raw)
        (profiles / "midnight-releases.json").write_bytes(held("midnight-releases.json"))
        revision = next(row["commit"] for row in json.loads(held("midnight-releases.json"))["releases"]
                        if row["name"] == "zkir")
        (profiles / "native-zkir.json").write_text(json.dumps({"revision": revision}))
        self.assertEqual(ARCHIVE["profile_problems"](self.folder), [])

    def test_all_pins(self):
        pins = json.loads(self.raw)

        def faults(obj, path):
            with self.subTest(path=path, change="added"):
                obj["extra"] = None
                try:
                    self.reject(pins)
                finally:
                    del obj["extra"]
            for key, value in list(obj.items()):
                with self.subTest(path=path + [key], change="removed"):
                    del obj[key]
                    self.reject(pins)
                with self.subTest(path=path + [key], change="changed"):
                    obj[key] = None
                    self.reject(pins)
                obj[key] = value
                if isinstance(value, dict):
                    faults(value, path + [key])

        faults(pins, [])

    def reject(self, pins):
        self.path.write_text(json.dumps(pins) + "\n")
        self.assertTrue(ARCHIVE["profile_problems"](self.folder))

    def test_exact_target(self):
        for change in ["added", "changed", "missing"]:
            with self.subTest(change=change):
                if change == "added":
                    extra = self.target.with_name("extra-target.json")
                    extra.write_bytes(self.target.read_bytes())
                    self.assertTrue(any(extra.name in error for error in ARCHIVE["source_problems"](self.folder, COMMIT)))
                    extra.unlink()
                    continue
                if change == "changed":
                    self.target.write_bytes(b"{}")
                else:
                    self.target.unlink()
                problems = ARCHIVE["source_problems"](self.folder, COMMIT)
                self.assertTrue(any(self.target.name in error for error in problems))


class OwnedParameters(unittest.TestCase):
    def test_owned_parameter_is_required(self):
        pins = ARCHIVE["release_pins"]()
        self.assertEqual(set(pins), {"bls_midnight_2p9", "bls_midnight_2p12", "bls_midnight_2p13",
                                     "dust/11/spend.bzkir", "dust/11/spend.prover", "dust/11/spend.verifier"})
        self.assertEqual(pins["bls_midnight_2p13"]["size"], 1573252)


class Release(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temporary = TemporaryDirectory()
        cls.addClassCleanup(temporary.cleanup)
        cls.home = Path(temporary.name).resolve()
        cls.folder = cls.home / "small"
        small_release(cls.folder)
        cls.metadata = NOTICES.cargo_metadata()
        cls.packed = cls.home / "packed"
        cls.pack(cls.folder, cls.packed)
        cls.key = signing_key(cls.home, "key")
        relist(cls.packed, cls.key)
        cls.name = f"noctium-0.1.0-{PLATFORM}"

    @classmethod
    def pack(cls, folder, target, **options):
        with patch.object(NOTICES, "public_problems", return_value=[]):
            return ARCHIVE["pack"](folder, target, COMMIT, **options)

    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.work = Path(temporary.name).resolve()
        self.downloads = self.work / "downloads"

    def copy_downloads(self):
        shutil.copytree(self.packed, self.downloads)

    def copy_folder(self):
        folder = self.work / "folder"
        shutil.copytree(self.folder, folder, symlinks=True)
        return folder

    def install(self, *, key=None, destination=None, **options):
        return run(INSTALL, "install", self.downloads,
                   key or self.packed / "noctium-release.pub",
                   destination or self.work / "installed", **options)

    def refused(self, message, **options):
        done = self.install(**options)
        self.assertEqual(done.returncode, 1, done.stdout)
        self.assertIn(f"REFUSED {message}", done.stderr)
        self.assertFalse((self.work / "installed").exists())
        self.assertEqual(list(self.work.glob(".noctium-check*")), [])

    def pack_refused(self, folder, message, **options):
        with self.assertRaisesRegex(PackError, message):
            self.pack(folder, self.work / "out", **options)
        self.assertEqual(list(self.work.glob("out/*")), [])

    def repack(self, change):
        """Change an unpacked release, pack it without a check and sign it."""
        self.copy_downloads()
        archive = self.downloads / f"{self.name}.tar.xz"
        subprocess.run(["/usr/bin/tar", "-xJf", archive, "-C", self.work], check=True)
        change(self.work / self.name)
        archive.unlink()
        subprocess.run(["/usr/bin/tar", "-cJf", archive, "-C", self.work,
                        *sorted(path.name for path in self.work.iterdir()
                                if path != self.downloads)], check=True)
        relist(self.downloads, self.key)

    def edit_record(self, **fields):
        def change(root):
            path = root / "release.json"
            path.write_text(json.dumps(json.loads(path.read_text()) | fields))
            self.list_again(root)
        return change

    @staticmethod
    def list_again(root):
        (root / "CONTENTS.sha256").unlink()
        (root / "CONTENTS.links").unlink()
        ARCHIVE["write_lists"](root, {})

    def test_an_unchanged_release_installs(self):
        self.copy_downloads()
        done = self.install()
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn("INSTALLED Noctium 0.1.0", done.stdout)
        installed = self.work / "installed"
        self.assertEqual(run(installed / "bin/noctium").stdout.strip(), ANSWERS["bin/noctium"])
        self.assertEqual((installed / "toolchain/lib/lib").read_text(), "library")
        self.assertEqual(list(self.work.glob(".noctium-check*")), [])

    def test_verify_leaves_nothing(self):
        self.copy_downloads()
        done = run(INSTALL, "verify", self.downloads, self.packed / "noctium-release.pub",
                   env={"TMPDIR": str(self.work), "PATH": "/usr/bin:/bin"})
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn(f"VERIFIED Noctium 0.1.0 (Lean 4.35.0), commit {COMMIT}", done.stdout)
        self.assertEqual(list(self.work.iterdir()), [self.downloads])

    def test_two_packs_have_the_same_bytes(self):
        again, _ = self.pack(self.folder, self.work / "again")
        self.assertEqual(again.read_bytes(), (self.packed / again.name).read_bytes())

    def test_a_changed_archive_is_refused(self):
        self.copy_downloads()
        archive = self.downloads / f"{self.name}.tar.xz"
        content = bytearray(archive.read_bytes())
        content[len(content) // 2] ^= 1
        archive.write_bytes(content)
        self.refused(f"{self.name}.tar.xz is changed or incomplete")

    def test_a_cut_archive_is_refused(self):
        self.copy_downloads()
        archive = self.downloads / f"{self.name}.tar.xz"
        archive.write_bytes(archive.read_bytes()[:-1000])
        self.refused(f"{self.name}.tar.xz is changed or incomplete")

    def test_an_absent_archive_is_refused(self):
        self.copy_downloads()
        (self.downloads / f"{self.name}.tar.xz").unlink()
        self.refused(f"{self.name}.tar.xz is not in")

    def test_an_archive_for_another_platform_is_refused(self):
        self.copy_downloads()
        archive = self.downloads / f"{self.name}.tar.xz"
        archive.rename(self.downloads / "noctium-0.1.0-linux-x86_64.tar.xz")
        relist(self.downloads, self.key)
        self.refused(f"the signed list names no {self.name}.tar.xz")

    def test_another_machine_is_refused(self):
        self.copy_downloads()
        fake = self.work / "path"
        fake.mkdir()
        (fake / "uname").write_text("#!/bin/bash\necho Linux x86_64\n")
        (fake / "uname").chmod(0o755)
        self.refused("there is no Noctium release for Linux x86_64",
                     env={"PATH": f"{fake}:/usr/bin:/bin"})

    def test_a_changed_list_is_refused(self):
        self.copy_downloads()
        path = self.downloads / "noctium-0.1.0.sha256"
        path.write_text(path.read_text().replace("install.sh", "install.sH"))
        self.refused("the signature is not valid")

    def test_another_key_is_refused(self):
        self.copy_downloads()
        relist(self.downloads, signing_key(self.work, "other"))
        self.refused("the signature is not valid")

    def test_a_missing_signature_is_refused(self):
        self.copy_downloads()
        (self.downloads / "noctium-0.1.0.sha256.sig").unlink()
        self.refused("the signature")

    def test_a_signature_for_another_purpose_is_refused(self):
        self.copy_downloads()
        path = self.downloads / "noctium-0.1.0.sha256"
        path.with_name(f"{path.name}.sig").unlink()
        subprocess.run(["/usr/bin/ssh-keygen", "-q", "-Y", "sign", "-f", self.key, "-n", "git",
                        path], check=True, capture_output=True)
        self.refused("the signature is not valid")

    def test_an_expired_key_is_refused(self):
        self.copy_downloads()
        key = self.work / "expired.pub"
        text = (self.packed / "noctium-release.pub").read_text()
        key.write_text(text.replace('namespaces=', 'valid-before="20200101Z",namespaces='))
        self.refused("the signature is not valid", key=key)

    def test_a_browser_mark_is_refused_before_unpacking(self):
        self.copy_downloads()
        archive = self.downloads / f"{self.name}.tar.xz"
        archive.write_text("no program")
        relist(self.downloads, self.key)
        subprocess.run(["/usr/bin/xattr", "-w", "com.apple.quarantine", "0083;0;Browser;",
                        archive], check=True)
        self.refused("a browser marked the archive")

    def test_an_existing_destination_stays(self):
        self.copy_downloads()
        taken = self.work / "taken"
        taken.mkdir()
        (taken / "mine").write_text("mine")
        self.refused(f"{taken} already exists", destination=taken)
        self.assertEqual((taken / "mine").read_text(), "mine")

    def test_a_signed_release_without_a_file_is_refused(self):
        self.repack(lambda root: (root / "profiles/pins.json").unlink())
        self.refused("the release has missing or additional files")

    def test_a_signed_release_with_another_file_is_refused(self):
        self.repack(lambda root: (root / "bin/extra").write_text("extra"))
        self.refused("the release has missing or additional files")

    def test_a_signed_release_with_a_changed_file_is_refused(self):
        self.repack(lambda root: (root / "profiles/pins.json").write_text("other"))
        self.refused("a file of the release is changed")

    def test_a_signed_release_with_another_link_is_refused(self):
        def change(root):
            (root / "toolchain/lib/lib").unlink()
            (root / "toolchain/lib/lib").symlink_to("/etc/hosts")
        self.repack(change)
        self.refused("the release has other links")

    def test_a_second_folder_in_the_archive_is_refused(self):
        def change(root):
            (root.parent / "other").mkdir()
        self.repack(change)
        self.refused("the archive holds more than")

    def test_a_wrong_platform_inside_is_refused(self):
        self.repack(self.edit_record(platform="linux-x86_64"))
        self.refused("the release is for linux-x86_64")

    def test_a_wrong_version_inside_is_refused(self):
        self.repack(self.edit_record(version="0.2.0"))
        self.refused("the release calls itself 0.2.0")

    def test_open_problems_are_refused(self):
        self.repack(self.edit_record(problems=["open"]))
        self.refused("the release lists open problems")

    def test_an_older_macos_is_refused(self):
        self.repack(self.edit_record(minimumSystem="98.0"))
        self.refused("macOS")

    def test_a_front_with_another_version_is_refused(self):
        def change(root):
            program(root / "bin/noctium", "Noctium 0.3.0 (Lean 4.35.0)")
            self.list_again(root)
        self.repack(change)
        self.refused("bin/noctium answers Noctium 0.3.0")

    def test_a_rehearsal_needs_the_word(self):
        self.pack(self.folder, self.downloads, rehearsal=True)
        done = run(SIGN, self.downloads, self.key)
        self.assertIn("Refusing to sign a rehearsal", done.stderr)
        done = run(SIGN, "--rehearsal", self.downloads, self.key)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertTrue((self.downloads / "noctium-TEST-release.pub").is_file())
        self.refused("0.1.0-rehearsal is a rehearsal and no release")
        done = run(INSTALL, "--rehearsal", "install", self.downloads,
                   self.packed / "noctium-release.pub", self.work / "installed")
        self.assertEqual(done.returncode, 0, done.stderr)

    def test_owner_decisions(self):
        owner = self.work / "owner.json"
        settings = dict(releaseName="Test", releaseVersion="1.2.3", parameterTerms="TEST",
                        signerFingerprint="TEST", notarization="TEST")
        for field in settings:
            owner.write_text(json.dumps({**settings, field: None}))
            with self.assertRaisesRegex(PackError, field):
                ARCHIVE["owner_settings"](owner, False)
        owner.write_text(json.dumps(settings))
        archive, _ = self.pack(self.folder, self.downloads, owner=ARCHIVE["owner_settings"](owner, False))
        self.assertEqual(archive.name, f"noctium-1.2.3-{PLATFORM}.tar.xz")
        relist(self.downloads, self.key)
        done = self.install()
        self.assertEqual(done.returncode, 0, done.stderr)
        record = json.loads((self.work / "installed/release.json").read_text())
        self.assertEqual(record["name"], "Test")
        self.assertEqual(record["compilerVersion"], "0.1.0")

    def test_rehearsal_rejects_unrelated_problems(self):
        owner = ARCHIVE["owner_settings"](TOOLS / "owner.json", True)
        self.pack_refused(self.folder, "unexpected fault", owner=owner,
                          known=["unexpected fault"], rehearsal=True)

    def test_a_changed_sdk_is_refused_by_the_packer_and_by_the_installed_start(self):
        sdk = self.folder / "sdk/node/project.mjs"
        sdk.parent.mkdir(parents=True, exist_ok=True)
        original = held("sdk/node/project.mjs")
        self.addCleanup(sdk.write_bytes, original)
        manifest = self.folder / "SHA256SUMS"
        self.addCleanup(manifest.write_bytes, manifest.read_bytes())
        sdk.write_bytes(original + b" ")
        self.pack_refused(self.folder, "sdk/node/project.mjs is not the file sdk/node/project.mjs")
        sdk.write_bytes(original)
        relink = (ROOT / "scripts/release/relink.sh").read_text()
        [listing] = re.findall(r"^find .*?> SHA256SUMS$", relink, re.MULTILINE | re.DOTALL)
        for name in ("template", "profiles", "noctium", "scripts", "toolchain", "libexec"):
            (self.folder / name).mkdir(exist_ok=True)
        run("/bin/bash", "-c", listing, cwd=self.folder, check=True)
        startup = ["/usr/bin/shasum", "-a", "256", "-c", "--quiet", "SHA256SUMS"]
        self.assertEqual(run(*startup, cwd=self.folder).returncode, 0)
        sdk.write_bytes(original + b" ")
        refused = run(*startup, cwd=self.folder)
        self.assertEqual(refused.returncode, 1, refused.stdout)
        self.assertIn("sdk/node/project.mjs: FAILED", refused.stdout)

    def test_wrong_signing_fingerprint(self):
        self.downloads.mkdir()
        shutil.copy2(self.packed / f"{self.name}.tar.xz", self.downloads)
        done = run(self.home / "TEST-signer/sign.sh", self.downloads, signing_key(self.work, "wrong"))
        self.assertIn("does not match the owner fingerprint", done.stderr)
        self.assertFalse(list(self.downloads.glob("*.sig")))

    def test_the_packer_refuses_a_missing_part(self):
        folder = self.copy_folder()
        (folder / "libexec/noctium-replay").unlink()
        self.pack_refused(folder, "libexec/noctium-replay is missing")

    def test_the_packer_refuses_another_processor(self):
        folder = self.copy_folder()
        program(folder / "libexec/noctium-replay", "replay", "-arch", "x86_64")
        self.pack_refused(folder, "libexec/noctium-replay is for another processor")

    def test_the_packer_refuses_a_linux_program(self):
        folder = self.copy_folder()
        (folder / "libexec/noctium-replay").write_bytes(b"\x7fELF" + bytes(60))
        self.pack_refused(folder, "libexec/noctium-replay is a Linux program")

    def test_the_packer_refuses_a_home_path(self):
        folder = self.copy_folder()
        program(folder / "libexec/noctium-replay", str(Path.home() / "source"))
        self.pack_refused(folder, "libexec/noctium-replay contains a path in the builder's home")

    def test_the_packer_refuses_a_file_of_another_commit(self):
        folder = self.copy_folder()
        (folder / "template/Tests.lean").write_text("other")
        self.pack_refused(folder, "template/Tests.lean is not the file examples/SharedPrice")

    def test_the_packer_refuses_a_changed_parameter(self):
        folder = self.copy_folder()
        path = folder / "profiles/pins.json"
        for field, value in (("size", 0), ("sha256", "0" * 64), ("url", "https://example.org")):
            pins = json.loads(ARCHIVE["release_profile"]())
            pins["parameters"]["bls_midnight_2p13"][field] = value
            path.write_text(json.dumps(pins) + "\n")
            self.pack_refused(folder, "six pinned parameter")

    def test_the_packer_refuses_another_zkir_commit(self):
        folder = self.copy_folder()
        path = folder / "profiles/native-zkir.json"
        path.write_text(json.dumps({"revision": "0" * 40, "rust": "1.100.0"}))
        self.pack_refused(folder, "names another ZKIR commit")

    def test_the_packer_refuses_an_outside_link(self):
        folder = self.copy_folder()
        (folder / "toolchain/lib/hosts").symlink_to("/etc/hosts")
        self.pack_refused(folder, "toolchain/lib/hosts points outside the release")

    def test_the_packer_refuses_bundled_parameters(self):
        folder = self.copy_folder()
        (folder / "params").mkdir()
        (folder / "params/bls_midnight_2p9").write_text("other")
        self.pack_refused(folder, "must not contain params/", rehearsal=True)

    def test_the_packer_refuses_a_renamed_parameter(self):
        folder = self.copy_folder()
        (folder / "unrelated").write_bytes(b"parameter")
        pins = ARCHIVE["release_pins"]()
        pins["bls_midnight_2p9"]["sha256"] = ARCHIVE["inspect"](folder, [])[1]["unrelated"]
        with patch.dict(ARCHIVE["pack"].__globals__, release_pins=lambda: pins):
            self.pack_refused(folder, "bundled proving parameter at unrelated", rehearsal=True)

    def test_uncommitted_changes_are_a_problem(self):
        clone = self.work / "clone"
        clone.mkdir()
        for command in (["init", "-q"], ["commit", "-q", "--allow-empty", "-m", "empty"]):
            subprocess.run(["git", *command], cwd=clone, check=True)
        self.assertEqual(ARCHIVE["checkout_problems"](clone), [])
        (clone / "new").write_text("new")
        found = ARCHIVE["checkout_problems"](clone)
        self.assertEqual(found, ["the checkout has changes that no commit holds"])
        self.pack_refused(self.folder, "changes that no commit holds", known=found)

    def test_the_record_names_versions_and_digests(self):
        subprocess.run(["/usr/bin/tar", "-xJf", self.packed / f"{self.name}.tar.xz",
                        "-C", self.work], check=True)
        root = self.work / self.name
        record = json.loads((root / "release.json").read_text())
        self.assertEqual(record["parameters"], ARCHIVE["release_pins"]())
        self.assertFalse((root / "params").exists())
        tags = {item["tag"] for item in record["midnight"]}
        self.assertEqual(tags, {"ledger-10.1.0.0-rc.2", "zkir-4.0.0-rc.2",
                                "midnight-zk-stdlib-v3.0.0-rc.2"})
        listed = {row[66:]: row[:64] for row in (root / "CONTENTS.sha256").read_text().splitlines()}
        for item in record["programs"]:
            self.assertEqual(item["sha256"], listed[f"./{item['path']}"])
        self.assertIn("./THIRD-PARTY-NOTICES.txt", listed)

    def test_the_notices_name_each_part_and_its_text(self):
        subprocess.run(["/usr/bin/tar", "-xJf", self.packed / f"{self.name}.tar.xz",
                        "-C", self.work], check=True)
        root = self.work / self.name
        text = (root / "THIRD-PARTY-NOTICES.txt").read_text()
        for crate in json.loads((root / "release.json").read_text())["crates"]:
            heading = re.escape(f"{crate['name']} {crate['version']}")
            self.assertRegex(text, rf"(?m)^{heading}\n    licence: .+\n    source: .+\n"
                                   r"    texts: \d")
        for words in ("  midnight-zkir 4.0.0-rc.2 (Apache-2.0)", "GNU MP library under LGPL-3.0",
                      "Microsoft Corporation, Daan Leijen", "spend.verifier"):
            self.assertIn(words, text)
        self.assertNotIn("<copyright holders>", text)
        self.assertIn("Copyright (c) 2018 Jack O'Connor", text)
        self.assertIn("Copyright (c) 2017 Victor Polevoy", text)
        self.assertIn("objc2-foundation", text)
        self.assertIn("libuv project contributors", (root / "notices/node.txt").read_text())
        self.assertTrue((root / "notices/rust-standard-library.html").stat().st_size)

    def test_archives_of_two_versions_are_not_signed(self):
        self.copy_downloads()
        archive = self.downloads / f"{self.name}.tar.xz"
        shutil.copyfile(archive, self.downloads / f"noctium-0.2.0-{PLATFORM}.tar.xz")
        (self.downloads / "noctium-0.1.0.sha256").unlink()
        (self.downloads / "noctium-0.1.0.sha256.sig").unlink()
        self.assertIn("different versions", run(SIGN, self.downloads, self.key).stderr)

    def test_a_signed_list_is_not_written_again(self):
        self.copy_downloads()
        self.assertIn("already exists", run(SIGN, self.downloads, self.key).stderr)

    def test_every_linked_crate_has_a_text(self):
        texts = ARCHIVE["licence_inputs"]()[1] / "licenses"
        found, problems = NOTICES.crates(self.metadata, texts)
        self.assertEqual(problems, [])
        names = {crate.name for crate in found}
        self.assertLessEqual({"midnight-ledger-v10", "midnight-zkir", "midnight-circuits"}, names)
        self.assertNotIn("base58", names)
        for crate in found:
            if "midnightntwrk" in crate.source and crate.licence == "Apache-2.0":
                self.assertTrue(any("Apache License" in text for text in crate.texts), crate.name)
                self.assertNotIn("carries no licence file", "".join(crate.texts), crate.name)

    def test_public_archive_requires_original_notices(self):
        with self.assertRaisesRegex(PackError, "unresolved upstream MIT copyright for enum_index 0.2.0"):
            ARCHIVE["pack"](self.folder, self.work / "out", COMMIT)

    def test_a_crate_without_a_text_is_a_problem(self):
        empty = self.work / "crate"
        empty.mkdir()
        root = self.metadata["resolve"]["root"]
        package = {"id": "x", "name": "x", "version": "1.0.0", "license": "Custom", "authors": [],
                   "source": None, "repository": None, "manifest_path": str(empty / "Cargo.toml")}
        metadata = {"packages": [package, {**package, "id": root}], "resolve": {
            "root": root, "nodes": [
                {"id": root, "deps": [{"pkg": "x", "dep_kinds": [{"kind": None}]}]},
                {"id": "x", "deps": []}]}}
        self.assertEqual(NOTICES.crates(metadata, empty)[1],
                         ["no licence text for the crate x 1.0.0"])

    def test_a_lean_library_without_a_text_is_a_problem(self):
        toolchain = self.folder / "toolchain"
        self.assertEqual(NOTICES.lean_problems(toolchain, "no names here"),
                         ["no licence text for libuv in the Lean toolchain"])


if __name__ == "__main__":
    unittest.main()
