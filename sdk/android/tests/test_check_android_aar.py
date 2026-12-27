#!/usr/bin/env python3
"""Synthetic distribution checks for default and localnet Android archives."""

from io import BytesIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import zipfile


CHECKER = Path(__file__).with_name("check-android-aar.py")
PACKAGE = "org/noctium/sdk/"
BASE_CLASSES = (
    "WitnessSession", "WitnessSession$Companion", "NativeWitness", "NativeWitness$Companion",
    "NativeProof", "NativeProof$Companion", "LedgerSnapshot", "LedgerSnapshot$Page",
    "LedgerSnapshot$FieldBoolMapPage", "LedgerSnapshot$FieldBoolMapPage$Entry",
    "LedgerSnapshot$Bytes32SetPage",
    "Native", "NoctiumFailure",
)
REFUSAL_CLASSES = (
    "DevelopmentTransaction$Refusal$OutsideTimeToDismiss",
    "DevelopmentTransaction$Refusal", "DevelopmentTransaction$Refusal$ChainParametersChanged",
    "DevelopmentTransaction$Refusal$Companion", "DevelopmentTransaction$Refusal$Conflicted",
    "DevelopmentTransaction$Refusal$FailedInPart",
    "DevelopmentTransaction$Refusal$IncludedElsewhere", "DevelopmentTransaction$Refusal$NoRecord",
    "DevelopmentTransaction$Refusal$Rejected", "DevelopmentTransaction$Refusal$ReportedExpired",
    "DevelopmentTransaction$Refusal$StaleState", "DevelopmentTransaction$Refusal$StateSuperseded",
)
DEVELOPMENT_CLASSES = (
    "ApprovalRequest", "ApprovalRequest$Companion", "ApprovalSubject",
    "DevelopmentLocalnet", "DevelopmentTransaction", "DevelopmentTransaction$Command",
    "DevelopmentTransaction$Companion", "DevelopmentTransactionKt", "LocalnetBridge",
    *REFUSAL_CLASSES,
)
JNI = "jni/arm64-v8a/libnoctium_jni.so"
MANIFEST = (
    '<manifest xmlns:android="http://schemas.android.com/apk/res/android" '
    'package="org.noctium.sdk"><uses-sdk android:minSdkVersion="24"/></manifest>'
).encode()
PROGUARD = b"""-keep class org.noctium.sdk.Native {
    native <methods>;
}
-keep class org.noctium.sdk.LocalnetBridge {
    native <methods>;
}
-keep class org.noctium.sdk.NoctiumFailure {
    <init>(int);
}
"""


def archive_bytes(entries: dict[str, bytes]) -> bytes:
    output = BytesIO()
    with zipfile.ZipFile(output, "w") as archive:
        for name, data in entries.items():
            archive.writestr(name, data)
    return output.getvalue()


def elf(machine: int = 183, elf_class: int = 2, data_format: int = 1) -> bytes:
    header = bytearray(64)
    header[:7] = b"\x7fELF" + bytes((elf_class, data_format, 1))
    header[18:20] = machine.to_bytes(2, "little")
    header[20:24] = (1).to_bytes(4, "little")
    return bytes(header)


def aar_members(localnet: bool = False, *, missing_class: str | None = None) -> dict[str, bytes]:
    classes = BASE_CLASSES + (DEVELOPMENT_CLASSES if localnet else ())
    jar = archive_bytes({PACKAGE + name + ".class": b"class" for name in classes
                         if name != missing_class})
    return {
        "AndroidManifest.xml": MANIFEST,
        "proguard.txt": PROGUARD,
        "classes.jar": jar,
        JNI: elf(),
    }


class AndroidArchiveTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.path = Path(self.temporary.name) / "noctium.aar"

    def check(self, entries: dict[str, bytes] | None = None, *, localnet: bool = False) -> subprocess.CompletedProcess[str]:
        if entries is not None:
            self.path.write_bytes(archive_bytes(entries))
        command = [sys.executable, str(CHECKER)]
        if localnet:
            command.append("--localnet")
        command.append(str(self.path))
        return subprocess.run(command, text=True, capture_output=True, check=False)

    def test_default_and_localnet_archives(self) -> None:
        self.assertEqual(self.check(aar_members()).returncode, 0)
        self.assertEqual(self.check(aar_members(True), localnet=True).returncode, 0)

    def test_variant_mismatch(self) -> None:
        leaked = self.check(aar_members(True))
        self.assertEqual(leaked.returncode, 1)
        self.assertIn("ApprovalRequest", leaked.stderr)
        missing = self.check(aar_members(), localnet=True)
        self.assertEqual(missing.returncode, 1)
        self.assertIn("missing org/noctium/sdk/ApprovalRequest", missing.stderr)

    def test_missing_kotlin_classes(self) -> None:
        for localnet, name in (
            (False, "WitnessSession$Companion"),
            (False, "NativeWitness$Companion"),
            (False, "NativeProof$Companion"),
            (False, "LedgerSnapshot"),
            (False, "LedgerSnapshot$Page"),
            (False, "LedgerSnapshot$FieldBoolMapPage"),
            (False, "LedgerSnapshot$FieldBoolMapPage$Entry"),
            (False, "LedgerSnapshot$Bytes32SetPage"),
            (True, "ApprovalRequest"),
            (True, "ApprovalSubject"),
            (True, "DevelopmentTransaction$Command"),
            (True, "DevelopmentTransaction$Companion"),
            (True, "DevelopmentTransactionKt"),
            *((True, name) for name in REFUSAL_CLASSES),
        ):
            with self.subTest(localnet=localnet, name=name):
                result = self.check(aar_members(localnet, missing_class=name), localnet=localnet)
                self.assertEqual(result.returncode, 1)
                self.assertIn(f"missing {PACKAGE}{name}.class", result.stderr)

    def test_missing_members(self) -> None:
        for name in ("AndroidManifest.xml", "proguard.txt", "classes.jar", JNI):
            with self.subTest(name=name):
                entries = aar_members()
                del entries[name]
                result = self.check(entries)
                self.assertEqual(result.returncode, 1)
                self.assertIn(name, result.stderr)

    def test_malformed_archives(self) -> None:
        self.path.write_bytes(b"not an archive")
        result = self.check()
        self.assertEqual(result.returncode, 1)
        self.assertIn("cannot read archive", result.stderr)
        entries = aar_members()
        entries["classes.jar"] = b"not a jar"
        result = self.check(entries)
        self.assertEqual(result.returncode, 1)
        self.assertIn("malformed classes.jar", result.stderr)

    def test_wrong_native_header(self) -> None:
        for header, error in ((elf(machine=62), "AArch64"),
                              (elf(elf_class=1), "ELF64 little-endian"),
                              (elf(data_format=2), "ELF64 little-endian")):
            with self.subTest(error=error):
                entries = aar_members()
                entries[JNI] = header
                result = self.check(entries)
                self.assertEqual(result.returncode, 1)
                self.assertIn(error, result.stderr)

    def test_extra_jni_member_and_development_nested_class(self) -> None:
        entries = aar_members()
        entries["jni/x86_64/libnoctium_jni.so"] = elf(machine=62)
        result = self.check(entries)
        self.assertEqual(result.returncode, 1)
        self.assertIn("expected only", result.stderr)

        entries = aar_members()
        with zipfile.ZipFile(BytesIO(entries["classes.jar"])) as jar:
            classes = {name: jar.read(name) for name in jar.namelist()}
        classes[PACKAGE + "DevelopmentTransaction$Command.class"] = b"class"
        entries["classes.jar"] = archive_bytes(classes)
        result = self.check(entries)
        self.assertEqual(result.returncode, 1)
        self.assertIn("DevelopmentTransaction$Command.class", result.stderr)

        for name in ("DevelopmentTransactionKt.class", "ApprovalRequest.class"):
            classes = {PACKAGE + base + ".class": b"class" for base in BASE_CLASSES}
            classes[PACKAGE + name] = b"class"
            entries["classes.jar"] = archive_bytes(classes)
            result = self.check(entries)
            self.assertEqual(result.returncode, 1)
            self.assertIn(name, result.stderr)

    def test_manifest_and_proguard_content(self) -> None:
        entries = aar_members()
        entries["AndroidManifest.xml"] = b"<manifest>"
        self.assertIn("malformed AndroidManifest.xml", self.check(entries).stderr)
        entries = aar_members()
        entries["proguard.txt"] = b"-keep class org.noctium.sdk.Native { native <methods>; }"
        self.assertIn("LocalnetBridge keep rule", self.check(entries).stderr)

    def test_proguard_comments(self) -> None:
        entries = aar_members()
        entries["proguard.txt"] = PROGUARD.replace(b"native <methods>;", b"native <methods>; # JNI")
        self.assertEqual(self.check(entries).returncode, 0)

        native_rule, remaining_rules = PROGUARD.split(b"-keep class org.noctium.sdk.LocalnetBridge", 1)
        commented_native = b"".join(b"# " + line for line in native_rule.splitlines(keepends=True))
        for rules in (
            b"".join(b"# " + line for line in PROGUARD.splitlines(keepends=True)),
            commented_native + b"-keep class org.noctium.sdk.LocalnetBridge" + remaining_rules,
            PROGUARD.replace(b"native <methods>;", b"# native <methods>;", 1),
        ):
            with self.subTest(rules=rules):
                entries["proguard.txt"] = rules
                result = self.check(entries)
                self.assertEqual(result.returncode, 1)
                self.assertIn("Native keep rule", result.stderr)


if __name__ == "__main__":
    unittest.main()
