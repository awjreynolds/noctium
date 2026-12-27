#!/usr/bin/env python3
"""Check the distribution boundary of a Noctium Android AAR without extraction."""

import argparse
from io import BytesIO
from pathlib import Path
import re
import struct
import sys
import xml.etree.ElementTree as ET
import zipfile


JNI = "jni/arm64-v8a/libnoctium_jni.so"
PACKAGE = "org/noctium/sdk/"
REQUIRED_CLASSES = {
    "WitnessSession.class",
    "WitnessSession$Companion.class",
    "NativeWitness.class",
    "NativeWitness$Companion.class",
    "NativeProof.class",
    "NativeProof$Companion.class",
    "LedgerSnapshot.class",
    "LedgerSnapshot$Page.class",
    "LedgerSnapshot$FieldBoolMapPage.class",
    "LedgerSnapshot$FieldBoolMapPage$Entry.class",
    "LedgerSnapshot$Bytes32SetPage.class",
    "Native.class",
    "NoctiumFailure.class",
}
DEVELOPMENT_CLASSES = {
    "ApprovalRequest.class",
    "ApprovalRequest$Companion.class",
    "ApprovalSubject.class",
    "DevelopmentLocalnet.class",
    "DevelopmentTransaction.class",
    "DevelopmentTransaction$Command.class",
    "DevelopmentTransaction$Companion.class",
    "DevelopmentTransaction$Refusal.class",
    "DevelopmentTransaction$Refusal$OutsideTimeToDismiss.class",
    "DevelopmentTransaction$Refusal$ChainParametersChanged.class",
    "DevelopmentTransaction$Refusal$Companion.class",
    "DevelopmentTransaction$Refusal$Conflicted.class",
    "DevelopmentTransaction$Refusal$FailedInPart.class",
    "DevelopmentTransaction$Refusal$IncludedElsewhere.class",
    "DevelopmentTransaction$Refusal$NoRecord.class",
    "DevelopmentTransaction$Refusal$Rejected.class",
    "DevelopmentTransaction$Refusal$ReportedExpired.class",
    "DevelopmentTransaction$Refusal$StaleState.class",
    "DevelopmentTransaction$Refusal$StateSuperseded.class",
    "DevelopmentTransactionKt.class",
    "LocalnetBridge.class",
}


class ArchiveError(Exception):
    """An archive does not match its declared packaging variant."""


def members(archive: zipfile.ZipFile, kind: str) -> set[str]:
    names = [info.filename for info in archive.infolist() if not info.is_dir()]
    if len(names) != len(set(names)):
        raise ArchiveError(f"{kind}: duplicate archive member")
    bad = archive.testzip()
    if bad is not None:
        raise ArchiveError(f"{kind}: corrupt member {bad}")
    return set(names)


def require(names: set[str], name: str, kind: str) -> None:
    if name not in names:
        raise ArchiveError(f"{kind}: missing {name}")


def check_manifest(data: bytes) -> None:
    try:
        root = ET.fromstring(data)
    except ET.ParseError as error:
        raise ArchiveError(f"AAR: malformed AndroidManifest.xml: {error}") from error
    if root.tag != "manifest" or root.get("package") != "org.noctium.sdk":
        raise ArchiveError("AAR: AndroidManifest.xml has the wrong package")
    sdk = root.find("uses-sdk")
    if sdk is None or sdk.get("{http://schemas.android.com/apk/res/android}minSdkVersion") != "24":
        raise ArchiveError("AAR: AndroidManifest.xml requires minSdkVersion 24")


def check_proguard(data: bytes) -> None:
    try:
        rules = data.decode("utf-8")
    except UnicodeDecodeError as error:
        raise ArchiveError("AAR: proguard.txt is not UTF-8") from error
    rules = "\n".join(line.partition("#")[0] for line in rules.splitlines())
    for class_name, member in (("Native", r"native\s+<methods>;"),
                               ("LocalnetBridge", r"native\s+<methods>;"),
                               ("NoctiumFailure", r"<init>\(int\);")):
        pattern = rf"-keep\s+class\s+org\.noctium\.sdk\.{class_name}\s*\{{[^}}]*{member}[^}}]*\}}"
        if re.search(pattern, rules) is None:
            raise ArchiveError(f"AAR: proguard.txt lacks {class_name} keep rule")


def check_classes(data: bytes, localnet: bool) -> None:
    try:
        with zipfile.ZipFile(BytesIO(data)) as jar:
            names = members(jar, "classes.jar")
    except (zipfile.BadZipFile, RuntimeError, EOFError, NotImplementedError) as error:
        raise ArchiveError(f"AAR: malformed classes.jar: {error}") from error
    for class_name in sorted(REQUIRED_CLASSES):
        require(names, PACKAGE + class_name, "classes.jar")
    if localnet:
        for class_name in sorted(DEVELOPMENT_CLASSES):
            require(names, PACKAGE + class_name, "classes.jar")
    else:
        leaked = sorted(name for name in names if name.startswith(PACKAGE)
                        and name[len(PACKAGE):].startswith(("Approval", "Development", "LocalnetBridge")))
        if leaked:
            raise ArchiveError(f"classes.jar: development class leaked into default archive: {leaked[0]}")


def check_jni(data: bytes) -> None:
    if len(data) < 64 or data[:4] != b"\x7fELF":
        raise ArchiveError(f"AAR: {JNI} is not an ELF64 library")
    if data[4:7] != b"\x02\x01\x01":
        raise ArchiveError(f"AAR: {JNI} is not ELF64 little-endian")
    if struct.unpack_from("<H", data, 18)[0] != 183:
        raise ArchiveError(f"AAR: {JNI} is not AArch64")
    if struct.unpack_from("<I", data, 20)[0] != 1:
        raise ArchiveError(f"AAR: {JNI} has an invalid ELF version")


def check_archive(path: Path, localnet: bool) -> None:
    try:
        with zipfile.ZipFile(path) as aar:
            names = members(aar, "AAR")
            for name in ("AndroidManifest.xml", "proguard.txt", "classes.jar", JNI):
                require(names, name, "AAR")
            jni_members = sorted(name for name in names if name.startswith("jni/"))
            if jni_members != [JNI]:
                raise ArchiveError(f"AAR: expected only {JNI}, found {jni_members}")
            check_manifest(aar.read("AndroidManifest.xml"))
            check_proguard(aar.read("proguard.txt"))
            check_classes(aar.read("classes.jar"), localnet)
            check_jni(aar.read(JNI))
    except (OSError, zipfile.BadZipFile, RuntimeError, EOFError, NotImplementedError) as error:
        raise ArchiveError(f"AAR: cannot read archive {path}: {error}") from error


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--localnet", action="store_true", help="expect development classes")
    parser.add_argument("archive", type=Path, help="default or localnet AAR to check")
    args = parser.parse_args()
    try:
        check_archive(args.archive, args.localnet)
    except ArchiveError as error:
        print(error, file=sys.stderr)
        return 1
    print(f"{args.archive}: valid {'localnet' if args.localnet else 'default'} Android AAR")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
