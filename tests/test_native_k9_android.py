"""Offline controls for the PrivateClaim APK and public proof projection."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("android", ROOT / "scripts/proofs/native_k9_android.py")
ANDROID = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ANDROID)
MANIFEST = "2ee04b05fec96356c88c14837854afce33f54e6205d58b4a83cae1df2b2c3523"
ENV = dict(ADB="adb", ANDROID_EMULATOR="emulator", ANDROID_SDK_ROOT="/sdk")
PUBLIC = dict(status="proved", proofVerified=True, operation="PrivateClaim.claim",
              profile="midnight-ledger-9-zkir-3.2.1", k=9, manifestSha256=MANIFEST,
              proofParametersSha256="b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
              wrongSecretRejected=True, funded=False, submitted=False,
              publicIntentSha256=sha256(b"test").hexdigest())
ROW = dict(PUBLIC, publicIntentHex="74657374", wrongVerifierRejected=True, wrongPlanRejected=True,
           verifierSha256="bc1e417d74922fee9a97778a0a00e7f9910e38f356cba94aa2dee0788b3fa536",
           planSha256="24dfcc5374cbe947f5418c5f1afb3dbb9a14c7c4a8cdf43b19114c306e8fee1c",
           syntheticInputsSha256="b88e5f53c9f28e734661ea4aa91a3029aefb55d37e59e2e5279d8c503ca6de20")
EXPECTED = dict(PUBLIC, transactionSubmitted=False, alteredVerifierRefused=True, alteredPlanRefused=True)


def stream(row=ROW):
    return "\r\n".join(["INSTRUMENTATION_RESULT: stream=Noctium Android witness passed",
                        "NOCTIUM_ANDROID_K9_CLAIM_PASS " + MANIFEST, json.dumps(row), "",
                        "INSTRUMENTATION_CODE: -1"])


class AndroidK9(unittest.TestCase):
    def refuse(self, output):
        with self.assertRaises(ValueError) as err:
            ANDROID.instrumentation(output)
        self.assertNotIn("private-sentinel", str(err.exception))

    def test_one_ordered_instrumentation_success(self):
        self.assertEqual(ANDROID.instrumentation(stream()), EXPECTED)
        lines = [line for line in stream().splitlines() if line]
        for i in range(len(lines)):
            self.refuse("\n".join(lines[:i] + lines[i + 1:]))
            self.refuse("\n".join(lines[:i + 1] + lines[i:]))
            for j in range(i):
                swapped = lines.copy()
                swapped[i], swapped[j] = swapped[j], swapped[i]
                self.refuse("\n".join(swapped))
        for bad in ("0", "-10", "1", "-1 extra"):
            self.refuse(stream().replace("CODE: -1", "CODE: " + bad))
        for output in (stream().replace("passed", "failed"), stream().replace(MANIFEST, "0" * 64, 1),
                       stream() + "\nINSTRUMENTATION_CODE: 0", stream() + "\nprivate-sentinel",
                       stream().replace('"k": 9', '"k": 7, "k": 9'), stream([]), stream(None)):
            self.refuse(output)

    def test_exact_identity_controls_and_public_intent(self):
        for name, value in ROW.items():
            self.refuse(stream({k: v for k, v in ROW.items() if k != name}))
            if type(value) is bool:
                for bad in (not value, int(value), str(value).lower()):
                    self.refuse(stream(dict(ROW, **{name: bad})))
            else:
                self.refuse(stream(dict(ROW, **{name: "1" * 64})))
        self.refuse(stream(dict(ROW, privateJournal="private-sentinel")))
        self.refuse(stream(dict(ROW, k=9.0)))
        for raw in ("", "f", "gg", "74 65 73 74", "FF", "74657375", True, 1, None):
            self.refuse(stream(dict(ROW, publicIntentHex=raw)))
        # Two different public projections are valid when each carries its own digest.
        other = sha256(b"other").hexdigest()
        second = dict(ROW, publicIntentHex=b"other".hex(), publicIntentSha256=other)
        self.assertEqual(ANDROID.instrumentation(stream(second)), dict(EXPECTED, publicIntentSha256=other))

    def test_no_network_permission_or_crossed_assets(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(ANDROID, "command") as command, \
                patch.dict(ANDROID.PROOF, packages=lambda *args, **kwargs: None):
            apk = Path(directory) / "test.apk"
            expected = {"assets/proof/srs": b"parameters"}
            manifest = 'E: instrumentation (line=5)\n A: android:name=".PrivateClaimSmoke"'
            package = "package: org.noctium.sdk.tests"

            def check(files, permissions=package, xml=manifest):
                command.side_effect = ["", permissions, xml]
                with zipfile.ZipFile(apk, "w") as archive:
                    for name, data in files.items():
                        archive.writestr(name, data)
                ANDROID.check_packages(None, apk, expected, ENV)

            check(expected)
            for files in ({}, {"assets/proof/srs": b"changed"}, dict(expected, **{"assets/extra": b"other"})):
                with self.assertRaises(ValueError):
                    check(files)
            with self.assertRaises(ValueError):
                check(expected, permissions=package + "\nuses-permission: android.permission.INTERNET")
            with self.assertRaises(ValueError):
                check(expected, xml=manifest.replace("PrivateClaimSmoke", "DevelopmentSmoke"))

    def test_reuse_requires_a_pin_and_changed_packages_stop_replay(self):
        with tempfile.TemporaryDirectory() as directory, patch.dict(ANDROID.K7, environment=lambda work: ENV), \
                patch.object(ANDROID, "assets", return_value={}), patch.object(ANDROID, "command") as command, \
                patch.object(ANDROID, "private_environment", return_value=ENV), \
                patch.object(ANDROID, "check_packages") as check, patch.object(ANDROID, "run_emulator") as run:
            work = Path(directory)
            aar, apk = work / "cached.aar", work / "private-claim.apk"
            aar.write_bytes(b"aar")
            pin = sha256(b"aar").hexdigest()
            for args in (dict(aar=aar), dict(aar_sha256=pin), dict(aar=aar, aar_sha256="1" * 64)):
                with self.assertRaises(ValueError):
                    ANDROID.replay(work, None, **args)
            command.assert_not_called()
            for path in (aar, apk):
                aar.write_bytes(b"aar")
                apk.write_bytes(b"apk")
                check.side_effect = lambda *args: path.write_bytes(b"changed")
                with self.assertRaises(ValueError):
                    ANDROID.replay(work, None, aar=aar, aar_sha256=pin)
            run.assert_not_called()
            check.side_effect = None
            run.side_effect = lambda *args: apk.write_bytes(b"changed again")
            with self.assertRaises(ValueError):
                ANDROID.replay(work, None, aar=aar, aar_sha256=pin)
            run.assert_called_once()

    def test_only_a_fresh_disposable_emulator_and_cleanup(self):
        for failure in (None, "occupied", "wrongAVD", "existing", "instrument", "invalidReport"):
            actions = []
            server = ["adb", "-P", str(ANDROID.ADB_PORT)]

            def command(args, env, timeout):
                self.assertGreater(timeout, 0)
                if args[0] == "bash":
                    self.assertEqual(args[1:], [ANDROID.SDK / "tests/check-smoke-emulator.sh", ANDROID.SERIAL])
                    actions.append("identity")
                    return ""
                self.assertEqual(args[:3], server)
                if len(args) == 4:
                    actions.append(args[-1])
                    return "List of devices attached\n" + (ANDROID.SERIAL + "\tdevice" if failure == "occupied" else "")
                self.assertEqual(args[3:5], ["-s", ANDROID.SERIAL])
                action = {
                    ("shell", "getprop", "sys.boot_completed"): "boot",
                    ("shell", "getprop", "ro.boot.qemu.avd_name"): "avd",
                    ("shell", "pm", "list", "packages", ANDROID.PACKAGE): "existing",
                    ("install", "proof.apk"): "install",
                    ("shell", "am", "instrument", "-w", "-r", ANDROID.PACKAGE + "/.PrivateClaimSmoke"): "instrument",
                    ("uninstall", ANDROID.PACKAGE): "uninstall",
                }[tuple(args[5:])]
                actions.append(action)
                if failure == action == "instrument":
                    raise subprocess.TimeoutExpired(args, timeout)
                return {"boot": "1", "avd": "other" if failure == "wrongAVD" else ANDROID.AVD,
                        "existing": "package" if failure == "existing" else "", "install": "Success",
                        "instrument": "bad" if failure == "invalidReport" else stream(), "uninstall": "Success"}[action]

            with self.subTest(failure=failure), patch.object(ANDROID, "command", command), \
                    patch.object(ANDROID.socket, "socket"), patch.object(subprocess, "Popen") as launch:
                child = launch.return_value
                child.poll.return_value = None
                if failure is None:
                    self.assertEqual(ANDROID.run_emulator(ENV, "proof.apk"), EXPECTED)
                else:
                    with self.assertRaises((ValueError, subprocess.TimeoutExpired)):
                        ANDROID.run_emulator(ENV, "proof.apk")
                self.assertEqual(actions[-1], "kill-server")
                if failure == "occupied":
                    launch.assert_not_called()
                    continue
                args = launch.call_args.args[0]
                self.assertIn("-read-only", args)
                self.assertIn("-no-snapshot", args)
                self.assertIn("-net-socket", args)
                child.terminate.assert_called_once()
                child.wait.assert_called_once()
                if failure in ("wrongAVD", "existing"):
                    self.assertNotIn("install", actions)
                else:
                    self.assertEqual(actions[-4:], ["install", "instrument", "uninstall", "kill-server"])


if __name__ == "__main__":
    unittest.main()
