"""Read-only controls for the public K9 reader. No devices, prover or build required."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "check-private-claim-hosts.py"
CHECK = runpy.run_path(str(SCRIPT))["check"]
AAR = sha256(b"synthetic AAR").hexdigest()


def encode(obj):
    return json.dumps(obj, sort_keys=True).encode()


def synthetic(record=(HERE / "private-claim-current.json").read_bytes()):
    row = json.loads(record)
    audit, m = row["audit"], row["material"]
    result = dict(
        scope="offline PrivateClaim development proofs and retained state replay", operation=row["operation"],
        k=9, profile="midnight-ledger-10-zkir-4.0.0-rc.2", auditedSourceCommit=audit["sourceAudit"]["sourceCommit"],
        reviewedRecordSha256=sha256(record).hexdigest(),
        compilerDigest=row["specification"]["compilerDigest"],
        syntheticInputsSha256="b88e5f53c9f28e734661ea4aa91a3029aefb55d37e59e2e5279d8c503ca6de20",
        deploymentSha256=row["deploymentSha256"], nativeManifestSha256=m["manifestSha256"],
        proverKeySha256=m["proverKeySha256"], verifierKeySha256=m["verifierKeySha256"],
        planSha256=m["planSha256"], circuitSha256=m["callCircuitSha256"], releaseApproved=False,
        independentProofRevalidation=False, newFinalityVerified=False, statementEquivalenceChecked=False,
        alteredPayloadScope="bundle digest rejection before proving", hosts={},
        stateReplay=dict(checkerSha256="b" * 64, initialStateSha256=m["initialContractStateSha256"],
            finalStateSha256=audit["observations"][1]["contractStateSha256"], deployment="retained audited address",
            counts=dict(operations=21, guaranteedOperations=21, fallibleOperations=0, activityGroups=21,
                        privateInputCount=5, publicTranscriptInputCount=75, publicTranscriptOutputCount=6),
            negativeCases=["secret", "path", "direction", "root", "nullifier"], negativeControls=5,
            initialAccepted=True, exactStateTransition=True, replayRejected=True, stateUnchangedOnRejection=True,
            trailingBytesRefused=True, nodeInvoked=False))
    for i, name in enumerate(("swift", "android", "cpp", "rust")):
        result["hosts"][name] = dict(
            platform="macOS arm64" if name != "android" else "AOSP Android 35 ARM64 emulator",
            operation=row["operation"], status="proved", profile=result["profile"], k=9,
            manifestSha256=m["manifestSha256"], proofParametersSha256=m["srsSha256"], proofVerified=True,
            wrongSecretRejected=True, alteredPlanRefused=True, alteredVerifierRefused=True,
            submitted=False, transactionSubmitted=False, funded=False,
            publicIntentSha256=sha256(name.encode()).hexdigest(), deployment="fresh local SDK deployment",
            verification="SDK self-verification", binaries={name + "Runtime": str(i + 1) * 64, name + "Tests": str(i + 5) * 64})
    result["hosts"]["android"].update(aarSource="caller-supplied with SHA-256",
                                      binaries={"androidAar": AAR, "androidApk": "a" * 64})
    return result


def fields(obj, path=()):
    yield path, obj
    if type(obj) is dict:
        for key, value in obj.items():
            yield from fields(value, (*path, key))
    if type(obj) is list:
        for i, value in enumerate(obj):
            yield from fields(value, (*path, i))


def replace(obj, path, value, drop=False):
    out = deepcopy(obj)
    parent = out
    for key in path[:-1]:
        parent = parent[key]
    if drop:
        del parent[path[-1]]
    else:
        parent[path[-1]] = value
    return out


def controls(raw, **options):
    pin = sha256(raw).hexdigest()
    if CHECK(raw, **options) != pin or CHECK(raw, report_sha256=pin, **options) != pin:
        raise AssertionError("reader changed report identity")
    data = json.loads(raw)
    count = 0

    def refuse(candidate, reason, **overrides):
        nonlocal count
        try:
            CHECK(candidate, **(options | overrides))
        except ValueError as error:
            if str(error) != "invalid PrivateClaim host evidence: " + reason:
                raise AssertionError(f"expected {reason}, got {error}") from error
            count += 1
            return
        raise AssertionError("reader accepted a mutation")

    for path, field in fields(data):
        label = ".".join(("report", *map(str, path)))
        if path:
            missing = label.rsplit(".", 1)[0] + " fields"
            if path == ("hosts",):
                missing = "report.hosts fields"
            elif path[-1] == "binaries":
                missing = label + " fields"
            elif path == ("stateReplay",) or path[-1] in ("checkerSha256", "publicIntentSha256"):
                missing = label
            elif type(path[-1]) is int:
                missing = "report.stateReplay.negativeCases"
            refuse(encode(replace(data, path, None, drop=True)), missing)
        if type(field) is dict:
            crossed = field | {"private-sentinel": "unexpected"}
            refuse(encode(replace(data, path, crossed) if path else crossed), label + " fields")
            first = next(iter(field))
            prefix = json.dumps(first).encode() + b": "
            body = encode(data)
            whole = encode(field)
            duplicate = b"{" + prefix + encode(field[first]) + b", " + whole[1:]
            refuse(body.replace(whole, duplicate, 1), "duplicate key")
        elif type(field) is list:
            refuse(encode(replace(data, path, list(reversed(field)))), label)
            refuse(encode(replace(data, path, [field[0]] * len(field))), label)
        else:
            if type(field) is bool:
                changed = [int(field), not field, str(field)]
            elif type(field) is int:
                changed = [float(field), field + 1, bool(field)]
            elif type(field) is str and len(field) == 64:
                changed = ["A" * 64, "0" * 64, "a" * 63, True]
                if "binaries" not in path and path[-1] not in ("checkerSha256", "publicIntentSha256"):
                    changed.append("f" * 64)
            else:
                changed = ["crossed", False]
            for alt in changed:
                reason = label
                if type(alt) is float:
                    reason = "noninteger number"
                elif type(path[-1]) is int:
                    reason = "report.stateReplay.negativeCases"
                refuse(encode(replace(data, path, alt)), reason)
    hosts = data["hosts"]
    if "android" in hosts:
        refuse(raw, "Android mode" if options.get("android_aar_sha256") else
               "C++ mode" if options.get("cpp_library_sha256") else "report.hosts fields", mode="swift")
        refuse(raw, "Android AAR pin", android_aar_sha256="9" * 64)
        refuse(raw, "report.hosts.android.aarSource", android_aar_sha256=None if options.get("android_aar_sha256") else AAR)
    if len(hosts) > 1:
        x, y = list(hosts)[:2]
        refuse(encode(replace(data, ("hosts", x, "publicIntentSha256"), hosts[y]["publicIntentSha256"])), "reused intent")
        refuse(encode(replace(data, ("hosts", x), hosts[y])), f"report.hosts.{x}.binaries fields")
    refuse(raw, "C++ library pin" if "cpp" in hosts else "C++ mode", cpp_library_sha256="d" * 64)
    for name, host in hosts.items():
        x, y = host["binaries"].keys()
        refuse(encode(replace(data, ("hosts", name, "binaries", x), host["binaries"][y])), "reused binary")
    test_host, row = next(iter(hosts.items()))
    test_binary = next(iter(row["binaries"]))
    # Retained byte checking must catch well-formed substitutions of otherwise fresh values.
    for path in (("hosts", test_host, "publicIntentSha256"), ("hosts", test_host, "binaries", test_binary),
                 ("stateReplay", "checkerSha256")):
        changed = encode(replace(data, path, "f" * 64))
        refuse(changed, "report pin", report_sha256=pin)
    refuse(raw + b"\n", "report pin", report_sha256=pin)
    refuse(raw, "report pin", report_sha256="1" * 64)
    for broken, reason in ((b"", "JSON"), (b"null", "report type"), (b"NaN", "noninteger number"),
                           (b"Infinity", "noninteger number"), (b"[]", "report type"), (raw + b"{}", "JSON"),
                           (b"\xff", "UTF-8"), (b"[" * 2048, "JSON")):
        refuse(broken, reason)
    return count


class PrivateClaimReaderTests(unittest.TestCase):
    def test_retained_report_of_all_hosts(self):
        """test_all_hosts_and_scopes covers the other modes with made-up reports."""
        pin = "1acb184d2a938ee383b9c5a7829dd00248c3e7932ccf5567bf4af4cdbb3da895"
        raw = (HERE.parent / "docs/development/private-claim-hosts-all-2026-12-26.json").read_bytes()
        options = dict(
            mode="all",
            android_aar_sha256="e720e76c29650821ccd8d7c669edcd95aefda6f52ed6bd34450b060daf0018e5",
            cpp_library_sha256="d2edd21b90236f30ed8ea42d5f2aab086c75cb82341f578822e45fa6069f93ce")
        self.assertEqual(CHECK(raw, report_sha256=pin, **options), pin)
        self.assertGreater(controls(raw, **options), 300)

    def reviewed(self):
        """Let the reader use a reviewed record that names a compiler."""
        folder = Path(self.enterContext(tempfile.TemporaryDirectory()))
        record = json.loads((HERE / "private-claim-current.json").read_bytes())
        record["specification"]["compilerDigest"] = "c" * 64
        (folder / "private-claim-current.json").write_bytes(encode(record))
        self.enterContext(patch.dict(CHECK.__globals__, HERE=folder,
                                     RECORD=sha256(encode(record)).hexdigest()))
        return encode(record)

    def test_all_hosts_and_scopes(self):
        record = self.reviewed()
        for mode, selected in (("swift", ("swift",)), ("both", ("swift", "android")),
                               ("rust-cpp", ("cpp", "rust")), ("all", ("cpp", "rust", "swift", "android"))):
            report = synthetic(record)
            hosts = report["hosts"] = {name: report["hosts"][name] for name in selected}
            options = {"mode": mode}
            if "cpp" in hosts:
                options["cpp_library_sha256"] = hosts["cpp"]["binaries"]["cppRuntime"]
            with self.subTest(mode=mode):
                if "android" in hosts:
                    self.assertGreater(controls(encode(report), **options, android_aar_sha256=AAR), 0)
                    hosts["android"]["aarSource"] = "built from checkout"
                self.assertGreater(controls(encode(report), **options), 0)

    def test_cli_omits_rejected_payload(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "evidence.json"
            path.write_bytes(encode(synthetic(self.reviewed()) | {"private": "private-sentinel"}))
            result = subprocess.run([sys.executable, "-B", SCRIPT, path, "--mode", "all",
                                     "--android-aar-sha256", AAR], capture_output=True, cwd=work)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(result.stderr, b"Invalid offline PrivateClaim public host report\n")


if __name__ == "__main__":
    unittest.main()
