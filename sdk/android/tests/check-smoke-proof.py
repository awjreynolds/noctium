#!/usr/bin/env python3
"""Read-only preflight for the default Android scalar witness proof APK."""

import argparse
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import zipfile


HERE = Path(__file__).resolve().parent
AAR = runpy.run_path(str(HERE / "check-android-aar.py"))
PROFILE = "midnight-ledger-9-zkir-3.2.1"
TARGET = HERE.parents[2] / "profiles" / f"{PROFILE}-target.json"
OPERATION = "TypedWitness.ScalarWitness.claim"
K7_SHA256 = "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d"
LIB = "lib/arm64-v8a/libnoctium_jni.so"
BUNDLE = "assets/proof/bundle/"


def digest(data):
    return sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON key")
    return result


def parse(data):
    result = json.loads(data, object_pairs_hook=unique_object)
    require(isinstance(result, dict), "expected a JSON object")
    return result


def check_bundle(apk, names, pin):
    descriptor = parse(apk.read("assets/proof/target.json"))
    require(descriptor.get("profile") == PROFILE, "wrong descriptor profile")
    require(set(descriptor) == {"abiVersion", "profile", "trustedManifestSha256",
                                "proofParametersSha256", "k", "ttl"}
            and type(descriptor["abiVersion"]) is int and descriptor["abiVersion"] == 1
            and type(descriptor["k"]) is int and descriptor["k"] == 7
            and type(descriptor["ttl"]) is int and 0 < descriptor["ttl"] < 2**64,
            "expected a K7 witness target descriptor")
    require(descriptor["proofParametersSha256"] == digest(apk.read("assets/proof/srs")) == K7_SHA256,
            "wrong K7 proof parameters")
    raw = apk.read(BUNDLE + "manifest.json")
    require(descriptor["trustedManifestSha256"] == digest(raw) == pin,
            "trusted manifest digest mismatch")
    manifest = parse(raw)
    target_bytes = TARGET.read_bytes()
    profile = parse(target_bytes)
    require(manifest.get("kind") == "noctium-public-entrypoint-bundle"
            and type(manifest.get("schemaVersion")) is int and manifest["schemaVersion"] == 1
            and manifest.get("profile") == profile["name"] == PROFILE
            and manifest.get("ledgerRevision") == "a2b30128ca4b660b73a068e29b56b48ede8c9a74"
            and manifest.get("zkirRevision") == profile["nativeSource"]["revision"]
            and apk.read(BUNDLE + "profile/target.json") == target_bytes,
            "wrong bundle profile")
    entries = manifest.get("entries")
    require(isinstance(entries, list), "missing bundle entries")
    inventory = {BUNDLE + "manifest.json"}
    for entry in entries:
        require(isinstance(entry, dict) and isinstance(entry.get("path"), str),
                "invalid bundle entry")
        path = entry["path"]
        name = BUNDLE + path
        require(not {"", ".", ".."}.intersection(path.split("/")) and "\\" not in path
                and name not in inventory, "invalid or duplicate bundle path")
        payload = apk.read(name)
        require(type(entry.get("size")) is int and entry["size"] == len(payload)
                and entry.get("sha256") == digest(payload), f"bundle content mismatch for {path}")
        inventory.add(name)
    require({name for name in names if name.startswith(BUNDLE)} == inventory,
            "unexpected bundle payload")
    plan = parse(apk.read(BUNDLE + "plan/entrypoint.impact.json"))
    binding = parse(apk.read(BUNDLE + "witness/entrypoint.binding.json"))
    control = parse(apk.read(BUNDLE + "witness/entrypoint.control.json"))
    circuit = apk.read(BUNDLE + "circuit/entrypoint.zkir")
    require(plan.get("target") == PROFILE and plan.get("targetProfile") == profile
            and plan.get("contractName") == "TypedWitness.ScalarWitness"
            and plan.get("entrypoint") == "claim"
            and plan.get("nativeCircuitFile") == OPERATION + ".zkir",
            "wrong operation or plan profile")
    require(binding.get("target") == {
                "kind": "entrypoint", "targetProfile": PROFILE, "contractName": plan["contractName"],
                "entrypoint": "claim", "nativeCircuitFile": plan["nativeCircuitFile"]}
            and binding.get("nativeRelation") == parse(circuit)
            and control.get("mode") == "native" and isinstance(control.get("binding"), str)
            and parse(control["binding"]) == binding, "wrong witness binding")
    for key in ("prover", "verifier"):
        require(apk.getinfo(BUNDLE + "keys/entrypoint." + key).file_size > 0, "empty proof key")
    return {"profile": PROFILE, "profileSha256": digest(target_bytes), "operation": OPERATION,
            "manifestSha256": pin, "circuitSha256": digest(circuit), "k": 7,
            "proofParametersSha256": K7_SHA256, "ttl": descriptor["ttl"]}


def packages(aar_path, apk_path, pin):
    aar_bytes = aar_path.read_bytes()
    apk_bytes = apk_path.read_bytes()
    AAR["check_archive"](BytesIO(aar_bytes), False)
    with zipfile.ZipFile(BytesIO(aar_bytes)) as aar, zipfile.ZipFile(BytesIO(apk_bytes)) as apk:
        names = AAR["members"](apk, "APK")
        for name in ("AndroidManifest.xml", "classes.dex", "assets/plan.json", LIB):
            AAR["require"](names, name, "APK")
        require({n for n in names if n.startswith("lib/")} == {LIB}
                and apk.read(LIB) == aar.read(AAR["JNI"]), "APK and AAR native libraries differ")
        host = parse(apk.read("assets/plan.json"))
        require(host.get("mode") == "host" and host.get("name") == "scalar",
                "wrong host control plan")
        evidence = check_bundle(apk, names, pin)
        evidence.update(aarSha256=digest(aar_bytes), apkSha256=digest(apk_bytes),
                        jniSha256=digest(apk.read(LIB)), hostPlanSha256=digest(apk.read("assets/plan.json")))
        return evidence


def query(*command):
    result = subprocess.run(command, text=True, capture_output=True, timeout=30)
    require(result.returncode == 0, result.stderr.strip() or "emulator query failed")
    return result.stdout.strip()


def preflight(serial, aar, apk, pin):
    require(re.fullmatch(r"emulator-[0-9]+", serial), "expected an explicit emulator serial")
    evidence = packages(aar, apk, pin)
    adb = os.environ.get("ADB", "adb")
    emulator = os.environ.get("ANDROID_EMULATOR", "emulator")
    query("bash", str(HERE / "check-smoke-emulator.sh"), serial)
    fingerprint = query(adb, "-s", serial, "shell", "getprop", "ro.build.fingerprint")
    require(fingerprint and not any(c.isspace() for c in fingerprint), "missing or invalid fingerprint")
    version = re.search(r"^Android emulator version ([0-9]+(?:\.[0-9]+)+.*)$",
                        query(emulator, "-version"), re.MULTILINE)
    require(version, "missing Android emulator version")
    return {
        "schemaVersion": 1, "status": "preflight-only", "serial": serial,
        "api": 35, "abi": "arm64-v8a", "fingerprint": fingerprint,
        "hostEmulatorVersion": version[1], "artifacts": evidence,
        "install": [adb, "-s", serial, "install", str(apk)],
        "instrument": [adb, "-s", serial, "shell", "am", "instrument", "-w", "-r",
                       "org.noctium.sdk.tests/.WitnessSmoke"],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("serial")
    parser.add_argument("aar", type=Path)
    parser.add_argument("apk", type=Path)
    parser.add_argument("manifest_sha256", help="independently trusted public bundle digest")
    args = parser.parse_args()
    try:
        evidence = preflight(args.serial, args.aar, args.apk, args.manifest_sha256)
    except (AAR["ArchiveError"], OSError, KeyError, ValueError, zipfile.BadZipFile,
            RuntimeError, EOFError, subprocess.TimeoutExpired) as error:
        print(f"Android proof preflight failed: {error}", file=sys.stderr)
        return 1
    print(json.dumps(evidence, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
