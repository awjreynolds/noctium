"""Offline controls for the development-only PrivateClaim host replay."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parents[1] / "scripts/proofs"
HOST = runpy.run_path(str(HERE / "replay-private-claim-hosts.py"))
SWIFT = runpy.run_path(str(HERE / "native_k9_swift.py"))
RUST = runpy.run_path(str(HERE / "native_k9_rust.py"))
RECORD = HOST["read"](HOST["AUDIT"]["CURRENT"], HOST["RECORD"])
MATERIAL = RECORD["material"]
RECORD["specification"]["compilerDigest"] = COMPILER = "c" * 64


def report(host):
    return dict(status="proved", proofVerified=True, operation="PrivateClaim.claim",
                profile="midnight-ledger-10-zkir-4.0.0-rc.2", k=9, manifestSha256=MATERIAL["manifestSha256"],
                proofParametersSha256=MATERIAL["srsSha256"], wrongSecretRejected=True,
                alteredPlanRefused=True, alteredVerifierRefused=True,
                funded=False, submitted=False, transactionSubmitted=False,
                publicIntentSha256=dict(swift="d", android="e", cpp="f", rust="1")[host] * 64,
                binaries={name: value * 64 for name, value in zip(sorted(HOST["BINARIES"][host]), "ab")})


def completed(status=0, stdout=b"", stderr=b""):
    return subprocess.CompletedProcess([], status, stdout, stderr)


def host_error(reason):
    return f"^PrivateClaim host check failed: {reason}$"


class PrivateClaimHostTests(unittest.TestCase):
    def test_closed_proof_report(self):
        for host in HOST["HOSTS"]:
            good = report(host)
            check = lambda row: HOST["host_report"](host, row, MATERIAL)
            self.assertEqual(check(good)["deployment"], "fresh local SDK deployment")
            for key in good:
                self.assertRaisesRegex(
                    ValueError,
                    host_error("report fields"),
                    check,
                    {k: v for k, v in good.items() if k != key},
                )
            for key, value in dict(status="accepted", proofVerified=1, operation="Other.claim", profile="3.2.0",
                                   k=9.0, wrongSecretRejected=False, alteredPlanRefused=False,
                                   alteredVerifierRefused=False, funded=0, submitted=True,
                                   transactionSubmitted=True, publicIntentHex="PRIVATE", manifestSha256="1" * 64,
                                   proofParametersSha256="2" * 64, publicIntentSha256="A" * 64,
                                   binaries=dict.fromkeys(good["binaries"], "a" * 64)).items():
                with self.subTest(host=host, key=key):
                    self.assertRaisesRegex(
                        ValueError, host_error({"publicIntentHex": "report fields", "publicIntentSha256": "intent digest", "binaries": "duplicate binaries"}.get(key, f"report {key}")), check, good | {key: value}
                    )
            self.assertRaisesRegex(
                ValueError,
                host_error("binary roles"),
                check,
                report("android" if host == "swift" else "swift"),
            )

    def test_only_the_locked_published_ledger_package_is_staged(self):
        ledger, zkir = "@midnightntwrk/ledger-v10", "@midnightntwrk/zkir-v4"
        locked = (HERE.parent / "zkir/package-lock.json").read_text()
        kept = HOST["keep_ledger_package"](json.loads(locked)["packages"])
        self.assertEqual(set(kept), {"", "node_modules/" + ledger})
        for change, reason in zip((
            lambda packages: packages[""]["dependencies"].update({ledger: "1.0.2"}),
            lambda packages: packages[""]["dependencies"].update({"other": "1.0.0"}),
            lambda packages: packages["node_modules/" + ledger].update(version="1.0.2"),
            lambda packages: packages["node_modules/" + ledger].update(integrity="sha512-other"),
        ), ("ledger dependencies", "ledger dependencies", "ledger package", "ledger package"), strict=True):
            packages = json.loads(locked)["packages"]
            self.assertIn(zkir, packages[""]["dependencies"])
            change(packages)
            self.assertRaisesRegex(ValueError, host_error(reason),
                                   HOST["keep_ledger_package"], packages)

    def test_swift_selector_parser(self):
        case, marker = SWIFT["CASE"], SWIFT["MARKER"]
        start, passed, failed = case + " started.", case + " passed (8 seconds).", case + " failed (1 second)."
        row = marker + '{"proofVerified":true}'

        def parse(lines, code=0, altered=False):
            return SWIFT["decode"](completed(code, "\n".join(lines).encode()), altered=altered)

        self.assertEqual(parse([start, row, passed]), {"proofVerified": True})
        self.assertIsNone(parse([start, "nativeStatus(1)", failed], 1, True))
        for invalid, reason in zip(([start, passed], [start, row, row, passed],
                        [start, marker + '{"x":0,"x":1}', passed],
                        [start, marker + '{"alteredPlanRefused":true}', passed],
                        [start, marker + '{"binaries":{}}', passed],
                        [start, row, failed], [start, row, passed, passed],
                        [start.replace("K9", "K7"), row, passed]),
                                   ("proof count", "proof count", "duplicate field", "reserved fields",
                                    "reserved fields", "proof case", "case count", "case start"), strict=True):
            self.assertRaisesRegex(ValueError, f"^Swift PrivateClaim check failed: {reason}$", parse, invalid)
        for invalid, reason in zip(([start, "nativeStatus(2)", failed], [start, failed],
                        [start, row, "nativeStatus(1)", failed],
                        [start, "nativeStatus(1)", "nativeStatus(1)", failed],
                        [start, "nativeStatus(1)", passed]),
                                   ("negative status", "negative status", "unexpected proof",
                                    "negative status", "negative case"), strict=True):
            self.assertRaisesRegex(
                ValueError, f"^Swift PrivateClaim check failed: {reason}$", parse, invalid, 1, True
            )
        self.assertRaisesRegex(
            ValueError, "^Swift PrivateClaim check failed: proof exit$", parse, [start, row, passed], 1
        )

    def test_rust_build_selects_locked_example_and_library(self):
        with tempfile.TemporaryDirectory() as directory:
            cargo = Path(directory).resolve()
            target = cargo / RUST["TARGET"]
            target.mkdir()
            binary, archive = target / "example", target / "runtime.rlib"
            for file in (binary, archive):
                file.touch()
            common = dict(reason="compiler-artifact", manifest_path=str(RUST["MANIFEST"]), features=[])
            example = dict(common, target=dict(name=RUST["EXAMPLE"], kind=["example"]),
                           executable=str(binary), filenames=[str(binary)])
            runtime = dict(common, target=dict(name="noctium_runtime", kind=["rlib"]),
                           filenames=[str(archive)])

            def rows(*artifacts):
                return completed(stdout="\n".join(json.dumps(row) for row in artifacts).encode())

            with patch.object(RUST["sys"], "platform", "darwin"), \
                    patch.object(RUST["platform"], "machine", return_value="arm64"), \
                    patch.object(subprocess, "run", return_value=rows(example, runtime)) as command:
                self.assertEqual(RUST["build"](cargo), dict(rustTests=binary, rustRuntime=archive))
                args, env = command.call_args.args[0], command.call_args.kwargs["env"]
                for flag in ("--locked", "--offline"):
                    self.assertIn(flag, args)
                self.assertEqual(args[args.index("--example") + 1], RUST["EXAMPLE"])
                self.assertNotIn("--features", args)
                self.assertEqual(env["CARGO_TARGET_DIR"], str(cargo))
                other = cargo / "outside-target"
                other.touch()
                for invalid, text in (
                    (rows(example), "rustRuntime artifact count$"),
                    (
                        rows(example, example, runtime),
                        "rustTests artifact count$",
                    ),
                    (
                        rows(dict(example, executable=str(other)), runtime),
                        "artifact location$",
                    ),
                    (
                        rows(example, dict(runtime, features=["localnet"])),
                        "runtime features$",
                    ),
                    (
                        rows(example, dict(runtime, manifest_path=str(other))),
                        "rustRuntime artifact count$",
                    ),
                ):
                    command.return_value = invalid
                    self.assertRaisesRegex(ValueError, text, RUST["build"], cargo)

    def test_fixture_inventory_and_target(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            file = root / "target.json"
            file.write_bytes(HOST["target_bytes"](MATERIAL))
            pins = {file.name: HOST["digest"](file)}
            verify = HOST["verify_fixture"]
            verify(root, pins)
            extra = root / "extra"
            extra.write_text("extra")
            self.assertRaisesRegex(ValueError, host_error("fixture files"), verify, root, pins)
            extra.unlink()
            extra.symlink_to(file)
            self.assertRaisesRegex(ValueError, host_error("fixture link"), verify, root, pins)
            extra.unlink()
            file.write_text("{}")
            self.assertRaisesRegex(ValueError, host_error("fixture files"), verify, root, pins)
            file.unlink()
            self.assertRaisesRegex(ValueError, host_error("fixture files"), verify, root, pins)

    def test_the_specification_names_the_compiler_of_the_bundle(self):
        bundle = Path(self.enterContext(tempfile.TemporaryDirectory()))
        check = HOST["bundle_compiler"]

        def record(compiler, specification):
            (bundle / "bundle").mkdir(exist_ok=True)
            manifest = bundle / "bundle/manifest.json"
            manifest.write_text(json.dumps({"compiler": {"sourceDigest": compiler}}))
            return dict(specification=specification,
                        material=dict(manifestSha256=HOST["digest"](manifest)))

        named = dict(compilerDigest=COMPILER)
        self.assertEqual(check(bundle, record(COMPILER, named)), COMPILER)
        for compiler, specification, text in (
            (None, named, "native-bundle names no compiler digest"),
            ("6" * 64, named, "the record names another compiler digest than its bundles"),
            (COMPILER, {}, "the record names no compiler digest"),
        ):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, text):
                check(bundle, record(compiler, specification))

    def test_offline_host_orchestration(self):
        replay = HOST["replay"]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            aar = root / "supplied.aar"
            aar.write_bytes(b"test archive")
            pin = HOST["digest"](aar)
            dylib = root / "supplied.dylib"
            dylib.write_bytes(b"test dylib")
            library = dict(cpp_library=dylib, cpp_library_sha256=HOST["digest"](dylib))
            alias = root / "alias.dylib"
            alias.symlink_to(dylib)
            for invalid, reason in zip((dict(aar=aar), dict(aar_sha256=pin), dict(aar=aar, aar_sha256="a" * 64),
                            dict(aar=aar, aar_sha256=pin, swift_only=True), library,
                            dict(mode="rust-cpp"), dict(mode="all", cpp_library=dylib),
                            dict(mode="all", cpp_library_sha256=library["cpp_library_sha256"]),
                            dict(mode="all", **(library | {"cpp_library": alias})),
                            dict(mode="all", **(library | {"cpp_library_sha256": "a" * 64})),
                            dict(mode="rust-cpp", aar=aar, aar_sha256=pin, **library)),
                                       ("AAR arguments", "AAR arguments", "AAR bytes", "AAR selection",
                                        "unused library", "missing library", "library pin", "missing library",
                                        "library link", "library bytes", "AAR selection"), strict=True):
                with patch.dict(replay.__globals__, dict(audit=lambda _: self.fail("audited before input validation"))):
                    self.assertRaisesRegex(
                        ValueError, host_error(reason), replay, root, root, **invalid
                    )

            def runner(path):
                host = Path(path).stem.removeprefix("native_k9_")

                def invoke(stage, fixture, **options):
                    row = report(host)
                    if host == "android" and "aar" in options:
                        row["binaries"]["androidAar"] = HOST["digest"](options["aar"])
                    if host == "cpp":
                        self.assertEqual(options, dict(library=dylib, library_sha256=library["cpp_library_sha256"]))
                        row["binaries"]["cppRuntime"] = options["library_sha256"]
                    if host in ("swift", "rust"):
                        self.assertEqual(options, dict(cargo=stage.parent / "cargo"))
                    return row

                return dict(replay=invoke)

            stubs = dict(audit=lambda _: RECORD, bundle_compiler=lambda *args: COMPILER, prepare_fixture=lambda *args: (root, {}),
                         stage_states=lambda *args: root, verify_fixture=lambda *args: None,
                         build_checker=lambda _: root, replay_states=lambda *args: {})
            cases = (dict(mode="rust"), dict(aar=aar, aar_sha256=pin), {}, dict(swift_only=True), dict(mode="swift"),
                     dict(mode="rust-cpp", **library), dict(mode="all", aar=aar, aar_sha256=pin, **library))
            with patch.dict(replay.__globals__, stubs), patch.object(runpy, "run_path", side_effect=runner):
                for i, args in enumerate(cases):
                    work = root / str(i)
                    work.mkdir()
                    result = replay(work, root, **args)
                    self.assertEqual(result["compilerDigest"], COMPILER)
                    for flag in ("independentProofRevalidation", "statementEquivalenceChecked",
                                 "releaseApproved", "newFinalityVerified"):
                        self.assertIs(result[flag], False)
                    mode = "swift" if args.get("swift_only") else args.get("mode", "both")
                    self.assertEqual(tuple(result["hosts"]), HOST["MODES"][mode])
                    if mode == "rust":
                        self.assertEqual(tuple(result["hosts"]), ("rust",))
                    if "android" in result["hosts"]:
                        self.assertEqual(result["hosts"]["android"]["aarSource"],
                                         "caller-supplied with SHA-256" if "aar" in args else "built from checkout")
                    if "cpp" in result["hosts"]:
                        self.assertEqual(result["hosts"]["cpp"]["binaries"]["cppRuntime"],
                                         library["cpp_library_sha256"])

    def test_cli_redacts_subprocess_failures(self):
        main = HOST["main"]
        out, err = io.StringIO(), io.StringIO()

        def refuse(*args, **kwargs):
            raise subprocess.CalledProcessError(1, ["PRIVATE"], output=b"PRIVATE", stderr=b"PRIVATE")

        with tempfile.TemporaryDirectory() as directory, patch.dict(main.__globals__, dict(replay=refuse,
                ROOT=Path(directory))), patch.object(sys, "argv", ["replay", "--raw", directory]), \
                patch.dict(HOST["os"].environ), patch.object(HOST["os"], "umask"), \
                redirect_stdout(out), redirect_stderr(err), self.assertRaises(SystemExit) as exc:
            main()
        self.assertEqual(str(exc.exception), "Offline PrivateClaim host replay failed")
        self.assertEqual(out.getvalue() + err.getvalue(), "")


class StateReplayTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.state = Path(directory.name)
        self.checker = self.state / "checker"
        self.checker.write_bytes(b"checker")
        (self.state / "initial-state.bin").write_bytes(b"initial")
        final = self.state / "predicted-state.bin"
        final.write_bytes(b"consumed")
        digest = HOST["digest"](final)
        self.good = dict(runtime="native Rust", nodeInvoked=False, ledgerRevision=MATERIAL["ledgerRevision"],
                         zkirRevision=MATERIAL["nativeSourceRevision"], zkirRelease="4.0.0-rc.2",
                         runtimeProfile="midnight-ledger-10-zkir-4.0.0-rc.2", initialStateMatches=True,
                         scope="plan evaluation, native state/transcripts, budgeting, checker preimage, "
                               "official circuit checking; no proof or transaction submission",
                         activityGroups=21, guaranteedOperations=21, fallibleOperations=0, operations=21,
                         privateInputCount=5, publicTranscriptInputCount=75, publicTranscriptOutputCount=6,
                         negativeChecks=[dict(name=name, rejected=True, reason="native circuit assertion or preimage check failed")
                                         for name in ("secret", "path", "direction", "root", "nullifier")],
                         predictedStateMatches=True, predictedStateSha256=digest,
                         validCheck=True, deploymentFilesChecked=False, replayRejected=True, replayReason="native state transcript rejected (spent nullifier or state mismatch)", stateUnchangedOnRejection=True)
        self.before = completed(1, stderr=b"noctium-runtime: execution accepted supplied state")
        self.after = dict(runtime="native Rust", nodeInvoked=False, rejected=True, reason="native state transcript rejected (spent nullifier or state mismatch)", stateSha256=digest,
                          scope="execution and official circuit checking against supplied state",
                          stateUnchangedOnRejection=True)
        self.malformed = completed(1, stderr=b"noctium-runtime: invalid supplied contract state: bytes remaining")

    def run_checks(self, **changes):
        replies = [completed(stdout=json.dumps(self.good | changes).encode()), self.before,
                   completed(stdout=json.dumps(self.after).encode()), self.malformed]
        with patch.object(subprocess, "run", side_effect=replies) as commands:
            result = HOST["replay_states"](self.checker, self.state, MATERIAL)
        for call, name in zip(commands.call_args_list[1:], ("initial-state.bin", "predicted-state.bin",
                                                           "trailing.bin"), strict=True):
            self.assertEqual(call.args[0][2:], ["--check-state", self.state / name, "--expect-rejection"])
        return result

    def test_positive_and_controls(self):
        self.assertTrue(self.run_checks()["replayRejected"])
        negatives = self.good["negativeChecks"]
        for invalid in (negatives[:-1], negatives[::-1], [negatives[0]] * 5, [dict(name="secret", rejected=1)]
                        + negatives[1:]):
            self.assertRaisesRegex(
                ValueError,
                host_error("positive negativeChecks"),
                self.run_checks,
                negativeChecks=invalid,
            )
        for field in HOST["COUNTS"]:
            self.assertRaisesRegex(
                ValueError,
                host_error(f"positive {field}"),
                self.run_checks,
                **{field: self.good[field] + 1},
            )
        for key, value in dict(nodeInvoked=0, predictedStateSha256="a" * 64, validCheck=1,
                               runtimeProfile="different", ledgerRevision="", zkirRevision="",
                               zkirRelease="3.2.0", privateInputs="PRIVATE").items():
            self.assertRaisesRegex(
                ValueError, host_error("positive fields" if key == "privateInputs" else f"positive {key}"), self.run_checks, **{key: value}
            )

    def test_state_replay_requires_explicit_absence_of_deployment_check(self):
        for value in (True, 0, None):
            with self.subTest(value=value):
                self.assertRaisesRegex(ValueError, "PrivateClaim host check failed", self.run_checks,
                                       deploymentFilesChecked=value)
        del self.good["deploymentFilesChecked"]
        self.assertRaisesRegex(ValueError, "PrivateClaim host check failed", self.run_checks)

    def test_corrupt_or_wrong_rejection(self):
        for altered, reason in zip((completed(1, stderr=b"other failure"), completed(0, stderr=self.before.stderr),
                        completed(1, stdout=b"unrelated", stderr=self.before.stderr)),
                                   ("initial diagnostic", "initial exit", "initial stdout"), strict=True):
            with patch.object(self, "before", altered):
                self.assertRaisesRegex(
                    ValueError, host_error(reason), self.run_checks
                )
        for altered in (dict(stateSha256="a" * 64), dict(stateUnchangedOnRejection=1), dict(rejected=False)):
            with patch.dict(self.after, altered):
                self.assertRaisesRegex(
                    ValueError, host_error("consumed report"), self.run_checks
                )
        with patch.object(self, "malformed", self.before):
            self.assertRaisesRegex(ValueError, host_error("malformed diagnostic"), self.run_checks)


if __name__ == "__main__":
    unittest.main()
