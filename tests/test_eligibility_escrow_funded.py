"""Offline checks for the funded eligibility and escrow replay lifecycle."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import signal
import subprocess
import tempfile
import unittest
from unittest import mock


ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / "scripts/proofs/replay-eligibility-escrow-funded.py"))
GLOBALS = REPLAY["main"].__globals__
COMPILER_IDENTITY = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))
FUNDED = ["funded", "audit", "relay", "node", "network"]


class ParameterTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.verified = self.root / "build/verified-params"
        self.dust = "dust/11/spend.prover"
        self.srs = "bls_midnight_2p10"
        self.verified.joinpath(self.dust).parent.mkdir(parents=True)
        self.verified.joinpath(self.dust).write_bytes(b"dust")
        self.verified.joinpath(self.srs).write_bytes(b"srs")
        pins = mock.patch.dict(GLOBALS, SRS={10: hashlib.sha256(b"srs").hexdigest()},
                               DUST={self.dust: hashlib.sha256(b"dust").hexdigest()})
        # The cache is a default argument, so a patch of the CACHE global does not reach it.
        cache = mock.patch.dict(REPLAY["prepare_parameters"].__kwdefaults__, cache=self.root)
        for patch in (pins, cache):
            patch.start()
            self.addCleanup(patch.stop)

    def test_complete_cache_reuses_original_files(self):
        with tempfile.TemporaryDirectory(dir=self.root) as work:
            REPLAY["prepare_parameters"](Path(work))
            for name in (self.srs, self.dust):
                self.assertTrue((Path(work) / "params" / name).samefile(self.verified / name))
        self.assertEqual((self.verified / self.srs).read_bytes(), b"srs")
        self.assertEqual((self.verified / self.dust).read_bytes(), b"dust")

    def test_wrong_or_absent_material_fails_before_any_build(self):
        srs, dust = self.verified / self.srs, self.verified / self.dust
        # A missing file gives the same error as a corrupt one, so check which files were hashed.
        digest = mock.Mock(side_effect=GLOBALS["digest"])
        build = mock.Mock(side_effect=AssertionError("build"))
        with mock.patch.dict(GLOBALS, run=build, digest=digest):
            for stage, name, contents, hashed in (
                    ("corrupt", self.srs, {srs: b"wrong"}, [srs]),
                    ("missing", self.srs, {srs: None}, []),
                    ("corrupt dust", self.dust, {srs: b"srs", dust: b"wrong"}, [srs, dust])):
                for path, data in contents.items():
                    path.unlink() if data is None else path.write_bytes(data)
                digest.reset_mock()
                with self.subTest(stage=stage), tempfile.TemporaryDirectory(dir=self.root) as work:
                    with self.assertRaisesRegex(RuntimeError, f"pinned parameter: {name}$"):
                        REPLAY["prepare"]({}, Path(work))
                    self.assertEqual(digest.call_args_list, [mock.call(path) for path in hashed])

    def test_reads_the_given_cache_and_no_other(self):
        with self.assertRaisesRegex(RuntimeError, "pinned parameter"):
            REPLAY["prepare_parameters"](self.root, cache=self.root / "empty")


class PortTests(unittest.TestCase):
    def test_the_run_and_the_local_stack_publish_different_ports(self):
        published = []

        def docker(*args):
            published.extend(args[i + 1] for i, word in enumerate(args) if word == "-p")
            return "id"

        with mock.patch.dict(GLOBALS, docker=docker, rpc=mock.Mock(side_effect=RuntimeError("node started"))), \
                self.assertRaisesRegex(RuntimeError, "node started"):
            REPLAY["funded"]({})
        [address] = published
        self.assertEqual("http://" + address.removesuffix(":9944"), REPLAY["URL"])
        test = (ROOT / "runtime/tests/eligibility_escrow_funded.rs").read_text()
        self.assertIn(f'const NODE: &str = "{REPLAY["URL"]}";', test)
        stack = (ROOT / "scripts/localnet10/stack.mjs").read_text()
        used = set(re.findall(r"127\.0\.0\.1:(\d+)|turnPort = (\d+)", stack))
        ports = {port for pair in used for port in pair if port}
        self.assertLessEqual({"29944", "29945"}, ports)
        self.assertNotIn(REPLAY["URL"].rpartition(":")[2], ports)


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        self.out = root / "out"
        self.out.mkdir()
        self.receipt = self.out / "receipt.json"
        self.receipt.write_bytes(b"prior success")
        fixture = ROOT / "docs/development/eligibility-escrow-funded-receipt.json"
        self.report = json.loads(fixture.read_text())
        revision = COMPILER_IDENTITY["git"](ROOT, "rev-parse", "HEAD").decode().strip()
        compiler = COMPILER_IDENTITY["compiler_digest"](ROOT, revision)
        bundle_root = root / "bundles"
        self.bundles = {}
        for role, pins in self.report["bundles"].items():
            pins.update(compilerRevision=revision, compilerDigest=compiler)
            bundle = bundle_root / role
            bundle.mkdir(parents=True)
            (bundle / "manifest.json").write_text(json.dumps({
                "compiler": {"sourceDigest": pins["compilerDigest"]}}))
            self.bundles[role] = bundle
        self.statements = {"registry": list(range(40)), "vault": list(range(87))}
        self.report["leanVerifiedStatements"] = {
            role: {"fields": len(fields), "sha256": hashlib.sha256(
                b"".join(field.to_bytes(32, "little") for field in fields)).hexdigest()}
            for role, fields in self.statements.items()}
        self.events = []
        self.fault = ""

    def test_verified_statements_require_the_proof_digest(self):
        tool = self.out / "build/zkir/bin/zkir"
        tool.parent.mkdir(parents=True)
        tool.touch(mode=0o700)
        identify = mock.Mock(side_effect=ValueError("stop before assembly"))
        with mock.patch.dict(GLOBALS, CACHE=self.out, prepare_parameters=mock.Mock(),
                             run=mock.Mock(return_value=mock.Mock(stdout="lake-imports")),
                             committed_compiler=identify), self.assertRaisesRegex(ValueError, "stop before assembly"):
            REPLAY["prepare"]({"CARGO_TARGET_DIR": str(self.out)}, self.out)
        identify.assert_called_once_with(ROOT, REPLAY["SOURCE"].relative_to(ROOT), mock.ANY, proof=True)

    def prepare(self, env, work):
        (work / "scratch.prover").write_bytes(b"generated")
        if self.fault == "prepare":
            raise RuntimeError("preparation failed")
        env["NOCTIUM_ELIGIBILITY_BUNDLES"] = str(work)
        for role, pins in self.report["bundles"].items():
            prefix = "NOCTIUM_ELIGIBILITY_" + role.upper()
            env[prefix + "_SHA256"] = pins["manifestSha256"]
            env[prefix + "_VERIFIER_SHA256"] = pins["verifierKeySha256"]
            env["NOCTIUM_ELIGIBILITY_COMPILER_REVISION"] = pins["compilerRevision"]
        manifests = {role: json.loads((path / "manifest.json").read_bytes()) for role, path in self.bundles.items()}
        digest = COMPILER_IDENTITY["manifest_compiler"](manifests)
        COMPILER_IDENTITY["check_compiler"]({"compilerDigest": digest}, COMPILER_IDENTITY["compiler_digest"](ROOT, "HEAD"))
        env["NOCTIUM_ELIGIBILITY_COMPILER_DIGEST"] = digest
        return env

    def docker(self, *args):
        if args[0] == "run":
            return "relay" if "--read-only" in args else "node"
        if args[:2] == ("network", "create"):
            return "network"
        if args[0] == "stop" or args[:2] == ("network", "rm"):
            self.events.append(args[-1])
            if self.fault == "cleanup" and args[-1] == "relay":
                raise RuntimeError("relay stop failed")
        return ""

    def rpc(self, method, params=None):
        if method == "chain_getHeader":
            return {"number": "0x03"}
        if params == [0]:
            return "0x" + REPLAY["GENESIS"]
        return "0x" + ("bad" if self.fault == "block" else self.report["inclusionHash"])

    def cargo(self, args, *, env, **kwargs):
        name = args[args.index("--") - 1]
        if self.fault == ("wrong audit" if name.startswith("independently") else "wrong funded"):
            name += "_extra"
        passed = f"\ntest {name} ... ok\n"
        public = Path(env["NOCTIUM_ELIGIBILITY_PUBLIC_PATH"])
        self.assertEqual(public.parent.parent, self.out)
        if "independently_audit_funded_public_run" in args:
            self.events.append("audit")
            self.assertEqual(public.read_text(), "large public bundle")
            expected = json.loads(Path(env["NOCTIUM_ELIGIBILITY_EXPECTED_PATH"]).read_text())
            self.assertEqual(expected["bundles"], self.report["bundles"])
            for role, fields in self.statements.items():
                kept = {f"short {role}": fields[:-1], f"long {role}": [*fields, 0]}.get(
                    self.fault, fields)
                Path(env[f"NOCTIUM_{role.upper()}_FIELDS"]).write_text(
                    json.dumps({"statement": list(map(str, kept))}))
            if self.fault == "terminate":
                REPLAY["terminate"](signal.SIGTERM, None)
            marker = "NOCTIUM_ESCROW_PUBLIC_AUDIT=passed"
            if self.fault == "marker":
                marker += "-unexpected"
            return subprocess.CompletedProcess(args, int(self.fault == "audit"), marker + passed, "raw log")
        self.events.append("funded")
        public.write_text("large public bundle")
        report = dict(self.report)
        del report["bundles"], report["leanVerifiedStatements"]
        marker = "NOCTIUM_ESCROW_FUNDED=" + json.dumps(report) + "\n"
        if self.fault == "duplicate":
            marker *= 2
        return subprocess.CompletedProcess(args, int(self.fault == "funded"), marker + passed, "raw log")

    def lean(self, *args, env, capture):
        self.assertEqual(args[-4:], (
            "scripts/proofs/EligibilityRegistryFields.lean", env["NOCTIUM_REGISTRY_FIELDS"],
            env["NOCTIUM_VAULT_FIELDS"], env["NOCTIUM_ELIGIBILITY_EXPECTED_PATH"]))
        self.events.append("lean")
        marker = ("Verified both escrow statements against Lean "
                  "(40 registry fields, 87 vault fields)")
        return subprocess.CompletedProcess(args, 0, "" if self.fault == "lean" else marker)

    def replay(self):
        replace = os.replace
        run = subprocess.run

        def command(args, **kwargs):
            if isinstance(args, (list, tuple)) and args and args[0] == "cargo":
                return self.cargo(args, **kwargs)
            return run(args, **kwargs)

        def publish(source, destination):
            self.assertEqual(self.events, [*FUNDED, "lean"])
            self.assertEqual(self.receipt.read_bytes(), b"prior success")
            self.assertEqual(set(self.out.iterdir()), {self.receipt, Path(source)})
            self.assertEqual(json.loads(Path(source).read_text()), self.report)
            if self.fault == "publish":
                raise OSError("replace failed")
            replace(source, destination)

        with mock.patch.dict(GLOBALS, OUT=self.out, prepare=self.prepare,
                             docker=self.docker, rpc=self.rpc, run=self.lean), \
                mock.patch("time.sleep"), mock.patch.object(subprocess, "run", command), \
                mock.patch.object(os, "replace", publish), mock.patch("builtins.print"):
            REPLAY["main"]()

    def test_refuses_a_different_funded_or_audit_test(self):
        self.report["chain"].update(genesis=REPLAY["GENESIS"], specVersion=REPLAY["CHAIN"]["SPEC_VERSION"],
                                    profile="midnight-ledger-10-zkir-4.0.0-rc.2")
        for role, relation in REPLAY["RELATIONS"].items():
            self.report["bundles"][role].update(circuitSha256=relation[2], impactSha256=relation[3],
                                                srsSha256=REPLAY["SRS"][relation[1]])
        for stage, message in (("wrong funded", "funded Rust test"), ("wrong audit", "audit failed")):
            self.fault = stage
            self.events.clear()
            with self.subTest(stage=stage), self.assertRaisesRegex(RuntimeError, message):
                self.replay()

    def test_publishes_only_the_receipt_after_audit_and_cleanup(self):
        self.replay()
        self.assertEqual(json.loads(self.receipt.read_text()), self.report)
        self.assertEqual(list(self.out.iterdir()), [self.receipt])

    def test_termination_unwinds_audit_and_scratch(self):
        self.fault = "terminate"
        with self.assertRaises(SystemExit) as raised:
            self.replay()
        self.assertEqual(raised.exception.code, 128 + signal.SIGTERM)
        self.assertEqual(self.events, FUNDED)
        self.assertEqual(self.receipt.read_bytes(), b"prior success")
        self.assertEqual(list(self.out.iterdir()), [self.receipt])

    def test_failures_preserve_previous_success_and_remove_scratch(self):
        for stage, message in (("prepare", "preparation"), ("funded", "funded Rust test"),
                               ("duplicate", "exactly one"), ("block", "inclusion block"),
                               ("audit", "audit failed"), ("marker", "audit failed"),
                               ("cleanup", "Docker cleanup"),
                               ("lean", "Lean statement comparison"),
                               ("short registry", "registry statement length"),
                               ("long registry", "registry statement length"),
                               ("short vault", "vault statement length"),
                               ("long vault", "vault statement length"),
                               ("publish", "replace failed")):
            self.fault = stage
            self.events.clear()
            with self.subTest(stage=stage):
                with self.assertRaisesRegex((RuntimeError, OSError), message):
                    self.replay()
                if stage != "prepare":
                    ended = [event for event in self.events if event != "lean"]
                    self.assertEqual(ended[-3:], ["relay", "node", "network"])
                self.assertEqual(self.receipt.read_bytes(), b"prior success")
                self.assertEqual(list(self.out.iterdir()), [self.receipt])

    def test_refuses_a_wrong_bundle_compiler_digest_before_funding(self):
        for bundle in self.bundles.values():
            manifest = json.loads((bundle / "manifest.json").read_text())
            manifest["compiler"]["sourceDigest"] = "c" * 64
            (bundle / "manifest.json").write_text(json.dumps(manifest))
        funded = mock.Mock(side_effect=AssertionError("funded must not start"))
        with mock.patch.dict(GLOBALS, funded=funded):
            with self.assertRaisesRegex(ValueError, "another compiler digest than its bundles"):
                self.replay()
        funded.assert_not_called()
        self.assertEqual(self.events, [])
        self.assertEqual(self.receipt.read_bytes(), b"prior success")
        self.assertEqual(list(self.out.iterdir()), [self.receipt])


if __name__ == "__main__":
    unittest.main()
