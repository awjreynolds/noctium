"""Offline checks for the funded eligibility and escrow replay lifecycle."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import tempfile
import unittest
from unittest import mock


ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / "scripts/proofs/replay-eligibility-escrow-funded.py"))
GLOBALS = REPLAY["main"].__globals__


class ParameterTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.verified = self.root / "build/verified-params/ledger-9-zkir-321"
        self.fallback = self.root / "build/experiments/mint-whole/funded/params"
        self.dust = "dust/10/spend.prover"
        self.srs = "bls_midnight_2p10"
        self.verified.joinpath(self.dust).parent.mkdir(parents=True)
        self.fallback.mkdir(parents=True)
        self.verified.joinpath(self.dust).write_bytes(b"dust")
        self.verified.joinpath(self.srs).write_bytes(b"srs")
        pins = mock.patch.dict(GLOBALS, CACHE=self.root,
                               SRS={10: hashlib.sha256(b"srs").hexdigest()},
                               DUST={self.dust: hashlib.sha256(b"dust").hexdigest()})
        pins.start()
        self.addCleanup(pins.stop)

    def test_complete_cache_and_missing_degree_reuse_original_files(self):
        for source in (self.verified, self.fallback):
            if source == self.fallback:
                (self.verified / self.srs).rename(self.fallback / self.srs)
            with self.subTest(source=source), tempfile.TemporaryDirectory(dir=self.root) as work:
                REPLAY["prepare_parameters"](Path(work))
                params = Path(work) / "params"
                self.assertTrue((params / self.srs).samefile(source / self.srs))
                self.assertTrue((params / self.dust).samefile(self.verified / self.dust))
            self.assertEqual((source / self.srs).read_bytes(), b"srs")
            self.assertEqual((self.verified / self.dust).read_bytes(), b"dust")
        self.assertFalse((self.verified / self.srs).exists())

    def test_wrong_or_absent_material_fails_before_any_build(self):
        srs = self.verified / self.srs
        fallback = self.fallback / self.srs
        fallback.write_bytes(b"srs")
        srs.write_bytes(b"wrong")
        with mock.patch.dict(GLOBALS, run=mock.Mock(side_effect=AssertionError("build"))):
            for stage in ("corrupt primary", "missing", "corrupt fallback", "corrupt dust"):
                if stage == "missing":
                    srs.unlink()
                    fallback.unlink()
                elif stage == "corrupt fallback":
                    fallback.write_bytes(b"wrong")
                elif stage == "corrupt dust":
                    fallback.write_bytes(b"srs")
                    (self.verified / self.dust).write_bytes(b"wrong")
                with self.subTest(stage=stage), tempfile.TemporaryDirectory(dir=self.root) as work:
                    with self.assertRaisesRegex(RuntimeError, "pinned parameter"):
                        REPLAY["prepare"]({}, Path(work))


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.out = Path(temporary.name)
        self.receipt = self.out / "receipt.json"
        self.receipt.write_bytes(b"prior success")
        fixture = ROOT / "docs/development/eligibility-escrow-funded-receipt.json"
        self.report = json.loads(fixture.read_text())
        self.events = []
        self.fail = ""

    def prepare(self, env, work):
        (work / "scratch.prover").write_bytes(b"generated")
        if self.fail == "prepare":
            raise RuntimeError("preparation failed")
        env["NOCTIUM_ELIGIBILITY_BUNDLES"] = str(work)
        for role, pins in self.report["bundles"].items():
            prefix = "NOCTIUM_ELIGIBILITY_" + role.upper()
            env[prefix + "_SHA256"] = pins["manifestSha256"]
            env[prefix + "_VERIFIER_SHA256"] = pins["verifierKeySha256"]
            env["NOCTIUM_ELIGIBILITY_COMPILER_REVISION"] = pins["compilerRevision"]
        return env

    def docker(self, *args):
        if args[0] == "run":
            return "relay" if "--read-only" in args else "node"
        if args[:2] == ("network", "create"):
            return "network"
        if args[0] == "stop" or args[:2] == ("network", "rm"):
            self.events.append(args[-1])
            if self.fail == "cleanup" and args[-1] == "relay":
                raise RuntimeError("relay stop failed")
        return ""

    def rpc(self, method, params=None):
        if method == "chain_getHeader":
            return {"number": "0x03"}
        if params == [0]:
            return "0x" + REPLAY["GENESIS"]
        return "0x" + ("bad" if self.fail == "block" else self.report["inclusionHash"])

    def cargo(self, args, *, env, **kwargs):
        public = Path(env["NOCTIUM_ELIGIBILITY_PUBLIC_PATH"])
        self.assertEqual(public.parent.parent, self.out)
        if "independently_audit_funded_public_run" in args:
            self.events.append("audit")
            self.assertEqual(public.read_text(), "large public bundle")
            expected = json.loads(Path(env["NOCTIUM_ELIGIBILITY_EXPECTED_PATH"]).read_text())
            self.assertEqual(expected["bundles"], self.report["bundles"])
            if self.fail == "terminate":
                REPLAY["terminate"](signal.SIGTERM, None)
            marker = "NOCTIUM_ESCROW_PUBLIC_AUDIT=passed"
            if self.fail == "marker":
                marker += "-unexpected"
            return subprocess.CompletedProcess(args, int(self.fail == "audit"), marker, "raw log")
        self.events.append("funded")
        public.write_text("large public bundle")
        report = dict(self.report)
        del report["bundles"]
        marker = "NOCTIUM_ESCROW_FUNDED=" + json.dumps(report) + "\n"
        if self.fail == "duplicate":
            marker *= 2
        return subprocess.CompletedProcess(args, int(self.fail == "funded"), marker, "raw log")

    def replay(self):
        replace = os.replace

        def publish(source, destination):
            self.assertEqual(self.events, ["funded", "audit", "relay", "node", "network"])
            self.assertEqual(self.receipt.read_bytes(), b"prior success")
            self.assertEqual(set(self.out.iterdir()), {self.receipt, Path(source)})
            self.assertEqual(json.loads(Path(source).read_text()), self.report)
            if self.fail == "publish":
                raise OSError("replace failed")
            replace(source, destination)

        with mock.patch.dict(GLOBALS, OUT=self.out, prepare=self.prepare,
                             docker=self.docker, rpc=self.rpc), \
                mock.patch("time.sleep"), mock.patch.object(subprocess, "run", self.cargo), \
                mock.patch.object(os, "replace", publish), mock.patch("builtins.print"):
            REPLAY["main"]()

    def test_publishes_only_the_receipt_after_audit_and_cleanup(self):
        self.replay()
        self.assertEqual(json.loads(self.receipt.read_text()), self.report)
        self.assertEqual(list(self.out.iterdir()), [self.receipt])

    def test_termination_unwinds_audit_and_scratch(self):
        self.fail = "terminate"
        with self.assertRaises(SystemExit) as raised:
            self.replay()
        self.assertEqual(raised.exception.code, 128 + signal.SIGTERM)
        self.assertEqual(self.events, ["funded", "audit", "relay", "node", "network"])
        self.assertEqual(self.receipt.read_bytes(), b"prior success")
        self.assertEqual(list(self.out.iterdir()), [self.receipt])

    def test_failures_preserve_previous_success_and_remove_scratch(self):
        for stage, message in (("prepare", "preparation"), ("funded", "funded Rust test"),
                               ("duplicate", "exactly one"), ("block", "inclusion block"),
                               ("audit", "audit failed"), ("marker", "audit failed"),
                               ("cleanup", "Docker cleanup"), ("publish", "replace failed")):
            self.fail = stage
            self.events.clear()
            with self.subTest(stage=stage):
                with self.assertRaisesRegex((RuntimeError, OSError), message):
                    self.replay()
                if stage != "prepare":
                    self.assertEqual(self.events[-3:], ["relay", "node", "network"])
                self.assertEqual(self.receipt.read_bytes(), b"prior success")
                self.assertEqual(list(self.out.iterdir()), [self.receipt])


if __name__ == "__main__":
    unittest.main()
