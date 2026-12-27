"""Offline native K7 report and orchestration tests. No ledger or proof verification."""
from contextlib import contextmanager
import copy
import io
import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/replay-native-k7-audit.py"))
FINALITY = CHECK["FINALITY"]
SYNTHETIC = runpy.run_path(str(ROOT / "tests/synthetic_scalar_runs.py"))
with patch.object(sys, "path", [str(ROOT / "sdk/typescript/test"), *sys.path]):
    import scalar_review
    import synthetic_run


class Refusals(unittest.TestCase):
    def refused(self, reason, call, *args, **options):
        """The call stops with exactly this reason."""
        with self.assertRaises(ValueError) as caught:
            call(*args, **options)
        self.assertEqual(str(caught.exception), "unexpected scalar witness " + reason)


class NativeK7AuditTests(Refusals):
    def setUp(self):
        self.reports = {
            "rust": SYNTHETIC["rust_report"]("rust") | CHECK["COMMON"] | {
                "genesis": FINALITY["GENESIS"], "impactSha256": CHECK["IMPACT"],
                "witnessControlSha256": CHECK["CONTROL"], "approvalDenied": True,
                "maxDust": "10000000000000000000000"},
            "cpp": SYNTHETIC["cpp_report"]("cpp") | CHECK["COMMON"],
        }

    def test_build_requires_one_matching_executable(self):
        with tempfile.TemporaryDirectory() as directory, patch("subprocess.run") as command:
            target = Path(directory).resolve()
            path = target / "audit"
            path.touch()
            row = json.dumps({"executable": str(path), "target": {"name": "audit", "kind": ["example"]}})
            args = (target, "build", "example", "audit")
            command.return_value.stdout = row
            self.assertEqual(CHECK["build"](*args), path)
            for output in ("", row + "\n" + row):
                command.return_value.stdout = output
                self.refused("executable count", CHECK["build"], *args)

    def test_the_bundle_pins_are_checked_before_a_build(self):
        for role in ("circuit", "plan", "witnessControl"):
            with self.subTest(role=role), tempfile.TemporaryDirectory() as directory:
                pins = dict(circuit=CHECK["CIRCUIT"], plan=CHECK["IMPACT"], witnessControl=CHECK["CONTROL"])
                manifest = Path(directory) / "manifest.json"

                def write():
                    entries = [dict(role=name, path=name, sha256=pin) for name, pin in pins.items()]
                    manifest.write_text(json.dumps(dict(entries=entries)))

                def digest(path):
                    return CHECK["MANIFEST"] if path.name == "manifest.json" else pins[path.name]

                with patch.dict("os.environ", NOCTIUM_TYPED_WITNESS_BUNDLE=directory), patch.dict(
                        CHECK["verified_bundle"].__globals__, digest=digest):
                    write()
                    self.assertEqual(CHECK["verified_bundle"](), Path(directory).resolve())
                    pins[role] = "0" * 64
                    write()
                    with self.assertRaisesRegex(ValueError, role + " pin"):
                        CHECK["verified_bundle"]()

    def test_raw_projection_for_all_native_receipt_shapes(self):
        for report in (self.reports["cpp"], SYNTHETIC["raw_pair"]("android")):
            pair = CHECK["project"](report)
            self.assertEqual(set(pair), {"deployment", "call"})
            for role, row in pair.items():
                self.assertEqual(set(row), FINALITY["FIELDS"])
                self.assertEqual(row, {k: report[role][k] for k in FINALITY["FIELDS"]})

    def test_receipt_mutations(self):
        for host, source in self.reports.items():
            CHECK["host_pair"](host, source)
            call = "receipt" if host == "rust" else "call"
            for key, value in (
                ("event", "Deploy"), ("height", "08"), ("extrinsicIndex", True),
                ("contractStateBytes", float(CHECK["STATE_BYTES"])),
                ("contractStateBytes", CHECK["STATE_BYTES"] - 1), ("contractStateSha256", "0" * 64),
                ("intentId", source["deployment"]["intentId"]), ("intentId", "a"),
                ("transactionId", source["deployment"]["transactionId"]),
                ("outcome", "partial"), ("privateJournal", "sentinel"),
            ):
                bad = copy.deepcopy(source)
                bad[call][key] = value
                reason = {
                    "event": "invalid ScalarWitness finality evidence: receipt event",
                    "height": "invalid ScalarWitness finality evidence: height",
                    "extrinsicIndex": "invalid ScalarWitness finality evidence: extrinsic index",
                    "contractStateSha256": "invalid ScalarWitness finality evidence: state digest",
                    "transactionId": "invalid ScalarWitness finality evidence: reused transaction",
                    "contractStateBytes": "unexpected scalar witness canonical state size",
                    "intentId": "unexpected scalar witness intent identity",
                    "outcome": "unexpected scalar witness native receipt fields",
                    "privateJournal": "unexpected scalar witness native receipt fields",
                }[key]
                with self.subTest(host=host, field=key), self.assertRaisesRegex(ValueError, f"^{reason}$"):
                    CHECK["host_pair"](host, bad)

    def test_host_evidence_is_required(self):
        for host, source in self.reports.items():
            CHECK["host_pair"](host, source)
            fields = dict(manifestSha256="1" * 64, circuitSha256="0" * 64, k=9.0)
            if host == "rust":
                fields.update(privateCommitAfterFinality=1, privateCommits=True, privateRevision="r1",
                              providerCalls=source["providerCalls"][:-1], witnessControlSha256="0" * 64,
                              exactState={"bytes": CHECK["STATE_BYTES"] - 1, "sha256": FINALITY["STATES"]["Call"]})
                for key, value in (("journalReloaded", 1), ("broadcasts", True), ("boundary", "ordinary"),
                                   ("recoveredSha256", "1" * 64), ("submittedSha256", "2" * 64)):
                    bad = copy.deepcopy(source)
                    bad["recovery"][key] = value
                    with self.subTest(host=host, field=key), self.assertRaisesRegex(ValueError, "^unexpected scalar witness Rust recovery$"):
                        CHECK["host_pair"](host, bad)
            else:
                fields.update(recoveredAfterLostAck=1, sameTransactionBytes=False, providerCallCount=5.0,
                              recoveredTransactionId="0" * 64, sourcePrivateValueMatched=None)
            for key, value in fields.items():
                if key in ("manifestSha256", "circuitSha256", "k"):
                    reason = "operation"
                elif host == "cpp":
                    reason = r"C\+\+ recovery"
                elif key in ("providerCalls", "witnessControlSha256"):
                    reason = "Rust corpus"
                else:
                    reason = "Rust effects"
                with self.subTest(host=host, field=key), self.assertRaisesRegex(ValueError, f"^unexpected scalar witness {reason}$"):
                    CHECK["host_pair"](host, {**source, key: value})

    def test_the_rust_report_shows_a_refused_signature_the_fee_limit_and_one_commit(self):
        source = self.reports["rust"]
        CHECK["host_pair"]("rust", source)
        for key, values in dict(approvalDenied=(False, 1, "true", None),
                                maxDust=(10**22, "10000000000000000000001", "1e22", None),
                                privateCommits=(0, 2, 1.0, "1")).items():
            for value in values:
                with self.subTest(field=key, value=value), self.assertRaisesRegex(ValueError, "Rust"):
                    CHECK["host_pair"]("rust", {**source, key: value})
        for key in ("approvalDenied", "maxDust"):
            with self.subTest(missing=key), self.assertRaisesRegex(ValueError, "Rust"):
                CHECK["host_pair"]("rust", {name: item for name, item in source.items() if name != key})

    def test_each_changed_field_is_refused_by_its_own_check(self):
        other, call = "1" * 64, self.reports["rust"]["recovery"]
        changes = {
            ("rust", "Rust corpus"): [dict(impactSha256=other), dict(genesis=other)],
            ("rust", "Rust recovery"): [dict(recovery=call | {"broadcasts": count}) for count in (0, 2)],
            ("rust", "Rust effects"): [dict(privateValue="15"), dict(sourceResult="15"),
                                       dict(privateValue="15", sourceResult="15"), dict(privateValue=14)],
            ("cpp", "C++ recovery"): [dict(contractAddress=other), dict(providerCallCount=4),
                                      dict(providerCallCount=6)],
        }
        for host, source in self.reports.items():
            CHECK["host_pair"](host, source)
        for (host, reason), rows in changes.items():
            for change in rows:
                with self.subTest(host=host, change=change):
                    self.refused(reason, CHECK["host_pair"], host, self.reports[host] | change)

    def test_cross_host_reuse(self):
        pairs = {k: CHECK["host_pair"](k, v) for k, v in self.reports.items()}
        CHECK["distinct"](pairs)
        for field in ("contractAddress", "transactionId", "extrinsicHash"):
            reason = "independent contracts" if field == "contractAddress" else "independent transactions"
            crossed = copy.deepcopy(pairs)
            crossed["cpp"]["call"][field] = pairs["rust"]["call"][field]
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, f"^unexpected scalar witness {reason}$"):
                CHECK["distinct"](crossed)
        with self.assertRaisesRegex(ValueError, "^unexpected scalar witness host coverage$"):
            CHECK["distinct"]({"rust": pairs["rust"]})

    @patch("sys.stderr", new=io.StringIO())
    def test_optional_receipts_are_closed_and_keep_the_submission_boundary(self):
        for host in ("swift", "android"):
            pair = SYNTHETIC["raw_pair"](host)
            CHECK["host_pair"](host, pair)
            self.reports[host] = pair
            with self.assertRaisesRegex(ValueError, "^unexpected scalar witness mobile receipts$"):
                CHECK["host_pair"](host, dict(pair, extra="sentinel"))
        seen = []

        @contextmanager
        def ledger(prefix):
            seen.append(prefix)
            yield prefix

        def verify(_endpoint, pair, *_args, **_kwargs):
            return pair

        with patch.dict(CHECK["CHAIN"], disposable_node=ledger), patch.dict(
                FINALITY, capture_start=lambda _: {}, verify=verify):
            for extras in [[], ["swift"], ["android"], ["swift", "android"]]:
                with self.subTest(extras=extras):
                    seen.clear()
                    hosts = ["rust", "cpp", *extras]
                    runners = {name: (lambda _, h=name: self.reports[h]) for name in hosts}
                    result = CHECK["audit"](runners, "auditor", "srs")
                    self.assertEqual(seen, ["noctium-k7-" + host + "-" for host in hosts])
                    self.assertEqual(set(result["receipts"]), set(hosts))
                    if not extras:
                        self.assertNotIn("recovery", result)
                        self.assertIs(result["recoveredSameTransactionAfterLostAcknowledgement"], True)
                        continue
                    self.assertNotIn("recoveredSameTransactionAfterLostAcknowledgement", result)
                    for host in hosts:
                        evidence = result["recovery"][host]
                        if host in extras:
                            self.assertEqual(evidence["boundary"], "acknowledgedSubmit")
                            self.assertIs(evidence["seedless"], True)
                            self.assertNotIn("callbacks", evidence)
                        else:
                            self.assertEqual(evidence["boundary"], "lostSubmitAcknowledgement")
                            self.assertEqual(evidence["callbacks"], 5)
            with self.assertRaisesRegex(ValueError, "^unexpected scalar witness runner selection$"):
                CHECK["audit"]({"rust": None, "cpp": None, "unknown": None}, None, None)

    @patch("sys.stderr", new=io.StringIO())
    def test_package_loss_requires_one_discarded_dispatch_on_each_host(self):
        for host in ("swift", "android"):
            pair = SYNTHETIC["raw_pair"](host)
            dropped = dict(pair, submitReplyDiscarded=True, callSubmitDispatches=1)
            CHECK["host_pair"](host, pair)
            CHECK["host_pair"](host, dropped, drop_package_submit=True)
            self.reports[host] = dropped
            with self.assertRaisesRegex(ValueError, "^unexpected scalar witness mobile receipts$"):
                CHECK["host_pair"](host, dropped)
            for bad in [pair, dict(dropped, extra=True), dict(dropped, submitReplyDiscarded=1),
                        dict(dropped, submitReplyDiscarded=False), dict(dropped, callSubmitDispatches=True),
                        dict(dropped, callSubmitDispatches=0), dict(dropped, callSubmitDispatches=2)]:
                reason = "mobile receipts" if "extra" in bad else "package submit loss"
                with self.subTest(host=host, keys=bad.keys()), self.assertRaisesRegex(ValueError, f"^unexpected scalar witness {reason}$"):
                    CHECK["host_pair"](host, bad, drop_package_submit=True)

        @contextmanager
        def ledger(prefix):
            yield prefix

        with patch.dict(CHECK["CHAIN"], disposable_node=ledger), patch.dict(
                FINALITY, capture_start=lambda _: {}, verify=lambda _, pair, *a, **kw: pair):
            runners = {key: (lambda _, h=key: self.reports[h]) for key in self.reports}
            result = CHECK["audit"](runners, "auditor", "srs", drop_package_submit=True)
            for host, platform in CHECK["OPTIONAL"].items():
                self.assertEqual(result["recovery"][host],
                                 dict(boundary="lostSubmitAcknowledgement", callSubmitDispatches=1,
                                      seedless=True, platform=platform))
                with self.assertRaisesRegex(ValueError, "^unexpected scalar witness audit package recovery selection$"):
                    CHECK["audit"]({k: r for k, r in runners.items() if k != host},
                                   "auditor", "srs", drop_package_submit=True)

    def test_package_recovery_preconditions(self):
        self.refused("audit package recovery flag", CHECK["audit"], {}, None, None, drop_package_submit=1)
        self.refused("replay package recovery flag", CHECK["replay"], None, None, drop_package_submit=0)
        self.refused("replay package recovery selection", CHECK["replay"], None, None, drop_package_submit=True)

    def test_exact_single_rust_selector_without_skips_or_duplicate_report(self):
        success = ("test " + CHECK["SELECTOR"] + " ... ok\n").encode()
        row = json.dumps(self.reports["rust"]).encode() + b"\n"
        self.assertEqual(CHECK["rust_report"](row + success), self.reports["rust"])
        for output, reason in (
            (row, "unexpected scalar witness Rust selector"),
            (success, "unexpected scalar witness Rust report count"),
            (row + row + success, "unexpected scalar witness Rust report count"),
            (row + success * 2, "unexpected scalar witness Rust selector"),
            (b'{"k":7,"k":8}\n' + success, "invalid ScalarWitness finality evidence: duplicate field"),
        ):
            with self.assertRaisesRegex(ValueError, f"^{reason}$"):
                CHECK["rust_report"](output)

    @patch("sys.stderr", new=io.StringIO())
    def test_order_redaction_and_propagation(self):
        log = []
        start = {"height": "0", "blockHash": FINALITY["GENESIS"]}

        @contextmanager
        def ledger(prefix):
            log.append("open")
            try:
                yield prefix
            finally:
                log.append("close")

        def capture(endpoint):
            log.append("capture")
            return start

        def verify(endpoint, pair, auditor, srs, **kwargs):
            log.append("verify")
            self.assertIs(kwargs["start"], start)
            self.assertEqual((auditor, srs), ("auditor", "srs"))
            return pair

        def runner(host):
            def run(endpoint):
                self.assertIn(host, endpoint)
                log.append(host)
                return dict(self.reports[host], debugPayload="private-sentinel")
            return run

        runners = {key: runner(key) for key in self.reports}
        with patch.dict(CHECK["CHAIN"], disposable_node=ledger), patch.dict(
                FINALITY, capture_start=capture, verify=verify):
            result = CHECK["audit"](runners, "auditor", "srs")
            self.assertEqual(log, ["open", "capture", "rust", "verify", "close",
                                   "open", "capture", "cpp", "verify", "close"])
            public = json.dumps(result)
            for field in ("private-sentinel", '"privateValue"', "sourceResult", "intentId"):
                self.assertNotIn(field, public)
            log.clear()
            with patch.dict(FINALITY, verify=lambda *_args, **_opts: self.fail("rejected")):
                with self.assertRaisesRegex(AssertionError, "rejected"):
                    CHECK["audit"](runners, "auditor", "srs")
            self.assertEqual(log, ["open", "capture", "rust", "close"])


class Inputs(Refusals):
    """The digests of real files are compared, before and after they are copied."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.source, self.bundle = self.root / "parameters", self.root / "bundle"
        for folder in (self.source / "dust", self.bundle):
            folder.mkdir(parents=True)
        names = ("srs", "dust/key")
        for name in names:
            (self.source / name).write_text(name)
        roles = dict(circuit="CIRCUIT", plan="IMPACT", witnessControl="CONTROL")
        for role in roles:
            (self.bundle / role).write_text(role)
        entries = [dict(role=role, path=role, sha256=CHECK["digest"](self.bundle / role)) for role in roles]
        self.manifest = self.bundle / "manifest.json"
        self.manifest.write_text(json.dumps(dict(entries=entries)))
        self.pins = {name: CHECK["digest"](self.source / name) for name in names}
        self.enterContext(patch.dict(CHECK["verified_bundle"].__globals__, {
            "MANIFEST": CHECK["digest"](self.manifest), "PARAMETERS": self.pins,
            **{pin: CHECK["digest"](self.bundle / role) for role, pin in roles.items()}}))
        self.enterContext(patch.dict("os.environ", NOCTIUM_TYPED_WITNESS_BUNDLE=str(self.bundle),
                                     NOCTIUM_REPLAY_PARAMETERS=str(self.source)))

    def test_a_changed_manifest_is_refused(self):
        self.assertEqual(CHECK["verified_bundle"](), self.bundle)
        self.manifest.write_text(self.manifest.read_text() + " ")
        self.refused("manifest", CHECK["verified_bundle"])

    def test_each_changed_bundle_file_is_refused(self):
        self.assertEqual(CHECK["verified_bundle"](), self.bundle)
        for role in ("circuit", "plan", "witnessControl"):
            with self.subTest(role):
                (self.bundle / role).write_text("changed")
                self.refused("bundle payload", CHECK["verified_bundle"])
                (self.bundle / role).write_text(role)

    def test_each_changed_or_missing_parameter_is_named(self):
        self.assertEqual(CHECK["parameters"](), (self.source, self.pins))
        for name, pin in self.pins.items():
            with self.subTest(name):
                stop = f"parameters in {self.source}: {name} (SHA-256 {pin}) is "
                (self.source / name).write_text("changed")
                self.refused(stop + "different", CHECK["parameters"])
                (self.source / name).unlink()
                self.refused(stop + "missing", CHECK["parameters"])
                (self.source / name).write_text(name)

    def test_a_parameter_that_changes_after_its_check_is_not_copied(self):
        def changed_afterwards(names=None):
            checked = CHECK["parameters"](names)
            (self.source / "dust/key").write_text("changed")
            return checked

        bundle, copies = CHECK["prepare_inputs"](self.root / "good")
        self.assertEqual((bundle, {name: CHECK["digest"](copies / name) for name in self.pins}),
                         (self.bundle, self.pins))
        with patch.dict(CHECK["prepare_inputs"].__globals__, parameters=changed_afterwards):
            self.refused("proof parameters", CHECK["prepare_inputs"], self.root / "bad")
        self.assertFalse((self.root / "bad/params/dust/key").exists())


class Start(Refusals):
    def setUp(self):
        folder = self.enterContext(tempfile.TemporaryDirectory())
        self.work, self.ledgers = Path(folder), []
        cpp = dict(CHECK["CPP"], prepare=lambda *_args, **_opts: None)
        self.enterContext(patch.dict(CHECK["replay"].__globals__, {
            "prepare_inputs": lambda work: (work, work), "build": lambda *_args: self.work / "program",
            "digest": lambda path: path.name, "CPP": cpp, "audit": self.audit}))
        self.enterContext(patch("sys.stderr", new=io.StringIO()))

    def replay(self, preflight):
        return CHECK["replay"](Path(tempfile.mkdtemp(dir=self.work)), preflight)

    def audit(self, runners, *_args, **_opts):
        self.ledgers.extend(runners)
        return {}

    def test_no_ledger_starts_without_the_signed_source_part(self):
        with synthetic_run.signed_parts():
            self.assertEqual(self.replay(False)["sourceReviewSha256"], synthetic_run.SOURCE_REVIEW)
        self.assertEqual(self.ledgers, ["rust", "cpp"])
        self.ledgers.clear()
        with synthetic_run.signed_parts(synthetic_run.UNSIGNED):
            with self.assertRaisesRegex(scalar_review.NotSigned, "^the source part of the ScalarWitness review is not signed$"):
                self.replay(False)
            self.assertNotIn("sourceReviewSha256", self.replay(True))
        with synthetic_run.signed_parts(synthetic_run.OLDER_SOURCE_PART), \
                self.assertRaisesRegex(ValueError, "SDKScalarPolicy.lean changed after"):
            self.replay(False)
        self.assertEqual(self.ledgers, [])

    def test_the_record_names_the_review_that_allowed_it(self):
        with synthetic_run.signed_parts():
            self.assertEqual(self.replay(False)["sourceReviewSha256"], synthetic_run.SOURCE_REVIEW)
        self.assertEqual(self.ledgers, ["rust", "cpp"])

    def test_a_program_that_changes_during_the_run_is_refused(self):
        def prepare(folder, **_opts):
            library = folder / "runtime" / CHECK["CPP"]["LIBRARY"]
            library.parent.mkdir()
            library.write_text("runtime")
            (folder / "host").write_text("cpp")

        def build(target, _command, _kind, name):
            target.mkdir(exist_ok=True)
            (target / name).write_text(name)
            return target / name

        programs = {"rust": "cargo/typed_witness_localnet", "auditor": "cargo/sdk_scalar_receipt_audit",
                    "cpp": "cpp/host", "runtime": "cpp/runtime/" + CHECK["CPP"]["LIBRARY"]}
        for changed in (None, *programs.values()):
            def audit(*_args, **_opts):
                if changed:
                    (work / changed).write_text("changed")
                return {}

            work = Path(tempfile.mkdtemp(dir=self.work))
            with self.subTest(changed), synthetic_run.signed_parts(), patch.dict(
                    CHECK["replay"].__globals__, build=build, digest=CHECK["digest"], audit=audit,
                    CPP=dict(CHECK["CPP"], prepare=prepare)):
                if changed:
                    self.refused("build stability", CHECK["replay"], work, False)
                else:
                    self.assertEqual(set(CHECK["replay"](work, False)["binaries"]), set(programs))

    def test_the_command_names_the_missing_signature_before_a_build(self):
        checks = {"parameters": lambda: None, "verified_bundle": lambda: None,
                  "replay": lambda *_args, **_opts: self.fail("built")}
        with patch.dict(CHECK["main"].__globals__, checks), patch("sys.argv", ["audit"]), \
                synthetic_run.signed_parts(synthetic_run.UNSIGNED), \
                self.assertRaisesRegex(SystemExit, "source part of the ScalarWitness review is not signed"):
            CHECK["main"]()


if __name__ == "__main__":
    unittest.main()
