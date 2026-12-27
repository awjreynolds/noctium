"""A composed call has two state witnesses for one inclusion."""
from contextlib import contextmanager, nullcontext
import copy
import json
from pathlib import Path
import stat
import subprocess
import tempfile
import traceback
import unittest
from unittest.mock import Mock, patch

from tests.test_sdk_pair_finality import CHECK, FIXTURE, ROOT, digest, sample, synthetic_config


class RetainedRecovery(unittest.TestCase):
    def test_retained_recovery_binds_the_call_the_separate_reader_and_the_recovery(self):
        docs = ROOT / "docs/development"
        reports = {name: CHECK["load"](docs / f"sdk-pair-callee-{name}.json")
                   for name in ("recovery", "interruption")}
        runs = []
        for name, report in reports.items():
            first = report["deployments"][0]
            source = {
                "sourceSha256": first["sourceSha256"], "manifestSha256": first["compilerManifestSha256"],
                "files": {item["operation"] + suffix: item[key] for item in report["deployments"]
                          for suffix, key in ((".impact.json", "planSha256"), (".zkir", "circuitSha256"))}}
            runs.append(CHECK["validate_recovered"](report, source, interrupted=name == "interruption"))
            self.assertEqual(report["call"]["event"], "Call", name)
            self.assertEqual(report["result"]["total"], "14", name)
            self.assertEqual(report["inclusionAudit"]["case"], CHECK["COLD_AUDIT"], name)
            self.assertEqual(report["recovery"]["privateCommits"], 1, name)
            self.assertEqual(report["recovery"]["terminalExchanges"], 0, name)
        for key in ("transactionId", "intentId", "contractAddress", "extrinsicHash"):
            self.assertTrue({row[key] for row in runs[0]}.isdisjoint(row[key] for row in runs[1]), key)


class ComposedReceipt(unittest.TestCase):
    def setUp(self):
        self.enterContext(FIXTURE["inventory"](CHECK["IDENTITY"]))
        self.report, self.source = sample()
        entries = self.report["deployments"]
        entries.pop(0)
        arguments, caller = (item["receipt"] for item in entries)
        self.report.update(
            call={**caller, "event": "Call", "transactionId": digest(201), "intentId": digest(202),
                  "blockHash": digest(203), "finalizedHash": digest(204), "height": "9",
                  "finalizedHeight": "10", "extrinsicHash": digest(205)},
            callee={"contractAddress": arguments["contractAddress"], "contractStateBytes": 1482,
                    "contractStateSha256": digest(206)},
            result={"total": "14", "route": arguments["contractAddress"]},
        )
        self.validate(self.report)

    def validate(self, report):
        return CHECK["validate"](report, self.source, composed=True)

    def recovered(self, *, interrupted=False):
        summary = CHECK["INTERRUPTED" if interrupted else "RECOVERY"]
        audit = CHECK["inclusion_audit"](CHECK["SDK"]["encoded"](self.report))
        return {**self.report, "inclusionAudit": audit, "recovery": dict(summary)}

    def test_record_refuses_a_changed_call_reader_or_recovery(self):
        validate, record = CHECK["validate_recovered"], self.recovered()
        self.assertEqual(validate(record, self.source), self.validate(self.report))
        reader = "the separate reader did not confirm this composed call"
        audit = record["inclusionAudit"]
        for name, changed, text in (
            ("call", {**record, "call": {**record["call"], "transactionId": digest(999)}}, reader),
            ("callee", {**record, "callee": {**record["callee"], "contractStateSha256": digest(999)}}, reader),
            ("result", {**record, "result": {**record["result"], "total": "15"}},
             "unexpected composed call successor"),
            ("reader missing", {k: v for k, v in record.items() if k != "inclusionAudit"}, reader),
            ("reader case", {**record, "inclusionAudit": {**audit, "case": CHECK["COMPOSE"]}}, reader),
            ("reader input", {**record, "inclusionAudit": {**audit, "inclusionSha256": digest(999)}}, reader),
            ("recovery missing", {k: v for k, v in record.items() if k != "recovery"},
             "wrong pair recovery summary"),
            ("recovery commits", {**record, "recovery": {**record["recovery"], "privateCommits": 2}},
             "wrong pair recovery summary"),
            ("old network", {**record, "profile": "midnight-ledger-9-zkir-3.2.1"},
             "wrong pair deployment network or profile"),
        ):
            with self.subTest(changed=name), self.assertRaisesRegex(ValueError, text):
                validate(changed, self.source)

    def test_one_inclusion_two_addresses(self):
        first, second, primary, secondary = self.validate(self.report)
        self.assertEqual(primary, self.report["call"])
        self.assertEqual(secondary, {**primary, **self.report["callee"]})
        self.assertEqual((primary["contractAddress"], secondary["contractAddress"]),
                         (second["contractAddress"], first["contractAddress"]))
        with self.assertRaisesRegex(ValueError, "wrong pair deployment network or profile"):
            CHECK["validate"](self.report, self.source)

    def test_cold_audit_uses_validated_snapshot_and_propagates_failure(self):
        with tempfile.TemporaryDirectory() as work:
            env = {"NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE": "submitter.json"}
            def observe(case, settings):
                self.assertEqual(case, "localnet::tests::sdk_pair_deployment::sdk_pair_state_audit")
                path = Path(settings["NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE"])
                self.assertEqual(path.parent, Path(work))
                self.assertEqual(json.loads(path.read_bytes()), self.report)
                raise ValueError("cold observation differs")
            with patch.dict(CHECK["cold_audit"].__globals__, run_case=observe):
                with self.assertRaisesRegex(ValueError, "cold observation differs"):
                    CHECK["cold_audit"](Path(work), env, self.report)
            self.assertEqual(env["NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE"], "submitter.json")

    @contextmanager
    def live_run(self, run_case, *, composed=True, interrupted=False, **overrides):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            registry = work / "registry.json"
            registry.write_text(json.dumps({"sources": [self.source]}))
            pin = CHECK["digest"](registry.read_bytes())
            k7 = work / "build/verified-params/bls_midnight_2p9"
            k7.parent.mkdir(parents=True)
            k7.write_bytes(b"test")
            (work / "params").mkdir()
            evidence = self.report if composed else sample()[0]
            payload = {k: v for k, v in evidence.items() if k not in ("start", "compilerDigest", "registrySha256")}
            (work / "deployments.json").write_text(json.dumps(payload))
            _, settings, _ = synthetic_config(work)
            chain = Mock()
            counter = CHECK["COUNTER"]
            with (
                patch.dict(CHECK["run"].__globals__, check_config=lambda path: settings, run_case=run_case,
                           **overrides),
                patch.dict(CHECK["SDK"], registry_pin=pin),
                patch.dict(CHECK["AUDIT"], capture_start=lambda url: self.report["start"],
                           SRS=counter["FUNDS"]["digest"](k7)),
                patch.dict(counter, check_chain=chain),
                patch.dict(counter["CHAIN"], disposable_node=lambda *a, **kw: nullcontext("local")),
                patch.dict(counter["FUNDS"], prepare_parameters=Mock()),
            ):
                env = {"NOCTIUM_CHECKOUT": str(work), CHECK["JOURNAL_ENV"]: "external-private",
                       CHECK["RESTART_ENV"]: "terminal"}
                yield lambda preflight=False: CHECK["run"](
                    work, None, registry, env, preflight, composed=composed, interrupted=interrupted), chain, pin, work

    def test_live_run_requires_cold_observer_before_publication(self):
        observer = Mock(side_effect=ValueError("cold observation differs"))
        runner = Mock()
        with self.live_run(runner, cold_audit=observer) as (run, chain, pin, _):
            with self.assertRaisesRegex(ValueError, "cold observation differs"):
                run()
            chain.assert_called_once_with(self.validate({**self.report, "registrySha256": pin}),
                                          self.report["start"])
        observer.assert_called_once()
        self.assertEqual(observer.call_args.args[2], {**self.report, "registrySha256": pin})
        self.assertEqual(runner.call_args.args[0], CHECK["COMPOSE"])

    def test_live_run_orders_restart_processes_and_keeps_journal_private(self):
        runner = Mock()
        with self.live_run(runner) as (run, _, pin, work):
            result = run()
            calls = runner.call_args_list
            self.assertEqual(len(calls), 7)
            (compose, submit), (cold, observe), *restarts = [call.args for call in calls[2:]]
            self.assertEqual(compose, CHECK["COMPOSE"])
            self.assertTrue(cold.endswith("::sdk_pair_state_audit"))
            journal = Path(submit[CHECK["JOURNAL_ENV"]])
            self.assertEqual(journal.parent, work.resolve())
            self.assertTrue(journal.is_dir())
            self.assertEqual(stat.S_IMODE(journal.stat().st_mode), 0o700)
            self.assertNotIn(CHECK["RESTART_ENV"], submit)
            self.assertNotIn(CHECK["JOURNAL_ENV"], observe)
            path = observe[CHECK["EVIDENCE_ENV"]]
            self.assertNotEqual(path, submit[CHECK["EVIDENCE_ENV"]])
            verified = {**self.report, "registrySha256": pin}
            observed = Path(path)
            self.assertEqual(json.loads(observed.read_bytes()), verified)
            self.assertEqual(restarts, [(CHECK["RESUME"], {
                **observe, CHECK["JOURNAL_ENV"]: str(journal), CHECK["RESTART_ENV"]: stage,
            }) for stage in ("drop-cas", "commit", "terminal")])
            summary = {"boundary": "calleeAccepted", "lostCasReply": True,
                       "privateCommits": 1, "terminalExchanges": 0}
            audit = {"case": CHECK["COLD_AUDIT"], "inclusionSha256": CHECK["digest"](observed.read_bytes())}
            self.assertEqual(result, {**verified, "inclusionAudit": audit, "recovery": summary})
            self.assertEqual(CHECK["validate_recovered"](result, self.source), self.validate(verified))

    def test_interruption_requires_real_writer_before_recovery(self):
        binary = Path("/runtime-test")
        stages = []

        def collect(case, env):
            stages.append(env.get(CHECK["RESTART_ENV"], case.rsplit("::", 1)[-1]))

        def stop(executable, env):
            self.assertEqual(executable, binary)
            self.assertIn(CHECK["JOURNAL_ENV"], env)
            self.assertTrue(env[CHECK["EVIDENCE_ENV"]].endswith("public-inclusion.json"))
            stages.append(env[CHECK["RESTART_ENV"]])

        with self.live_run(collect, interrupted=True, restart_binary=lambda env: binary,
                           interrupt_writer=stop) as (run, _, _, _):
            result = run()
        self.assertEqual(stages[3:], ["sdk_pair_state_audit", "kill-cas", "commit", "terminal"])
        self.assertEqual(result["recovery"], {**CHECK["RECOVERY"], "writerExit": "SIGKILL",
                                              "checkpoint": "afterCasSyncBeforeReply"})
        with self.assertRaisesRegex(ValueError, "wrong pair recovery summary"):
            CHECK["validate_recovered"](result, self.source)
        with self.assertRaisesRegex(ValueError, "wrong pair recovery summary"):
            CHECK["validate_recovered"]({**self.report, "recovery": CHECK["RECOVERY"]},
                                        self.source, interrupted=True)
        stages.clear()
        with self.live_run(collect, interrupted=True, restart_binary=lambda env: binary,
                           interrupt_writer=Mock(side_effect=ValueError("missing checkpoint"))) as (run, _, _, _):
            with self.assertRaisesRegex(ValueError, "missing checkpoint"):
                run()
        self.assertEqual(stages[-1], "sdk_pair_state_audit")
        with self.live_run(collect, composed=False, interrupted=True) as (run, _, _, _):
            with self.assertRaisesRegex(ValueError, "requires a composed call"):
                run()

    def test_restart_binary_selects_only_one_runtime_test(self):
        with tempfile.TemporaryDirectory() as tmp:
            binary = Path(tmp).resolve() / "writer"
            binary.touch(mode=0o700)
            row = {"reason": "compiler-artifact", "executable": str(binary), "profile": {"test": True},
                   "target": {"name": "noctium_runtime"}, "manifest_path": str(ROOT / "runtime/Cargo.toml")}
            def select(*rows):
                with patch.object(subprocess, "run", return_value=Mock(
                        stdout="".join(json.dumps(item) + "\n" for item in rows))):
                    return CHECK["restart_binary"]({})
            self.assertEqual(select(row), binary)
            count = "expected one runtime test binary"
            for changed, text in (
                ({"profile": {"test": False}}, count),
                ({"target": {"name": "other"}}, count),
                ({"manifest_path": "other/Cargo.toml"}, count),
                ({"reason": "other"}, count),
                ({"executable": str(binary.parent / "missing")}, "missing runtime test executable"),
            ):
                with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, text):
                    select({**row, **changed})
            with self.assertRaisesRegex(ValueError, "expected one runtime test binary"):
                select(row, row)
            binary.chmod(0o600)
            with self.assertRaisesRegex(ValueError, "missing runtime test executable"):
                select(row)

    def test_restart_stops_on_failure(self):
        for failed_stage in ("drop-cas", "commit", "terminal"):
            stages = []

            def invoke(case, env):
                if case == CHECK["RESUME"]:
                    stage = env[CHECK["RESTART_ENV"]]
                    stages.append(stage)
                    if stage == failed_stage:
                        raise ValueError("restart failed")

            with self.subTest(stage=failed_stage), self.live_run(invoke) as (run, _, _, _):
                with self.assertRaisesRegex(ValueError, "restart failed"):
                    run()
                self.assertEqual(stages[-1], failed_stage)

    def test_restart_rejects_changed_evidence_at_every_boundary(self):
        phases = ("cold", "drop-cas", "commit", "terminal")
        for replace_after in phases:
            seen = []

            def invoke(case, env):
                if case.endswith("::sdk_pair_state_audit"):
                    phase = "cold"
                elif case == CHECK["RESUME"]:
                    phase = env[CHECK["RESTART_ENV"]]
                else:
                    return
                seen.append(phase)
                if phase == replace_after:
                    Path(env[CHECK["EVIDENCE_ENV"]]).write_bytes(b"{}")

            with self.subTest(phase=replace_after), self.live_run(invoke) as (run, _, _, _):
                with self.assertRaisesRegex(ValueError, "changed cold-audited pair evidence"):
                    run()
                self.assertEqual(seen, list(phases[:phases.index(replace_after) + 1]))

    def test_preflight_and_deploy_only_skip_restarts(self):
        for composed, preflight in ((True, True), (False, False)):
            runner = Mock()
            with self.subTest(composed=composed), self.live_run(runner, composed=composed) as (run, _, _, work):
                result = run(preflight)
                self.assertEqual(len(runner.call_args_list), 2)
                for invocation in runner.call_args_list:
                    case, env = invocation.args
                    self.assertNotEqual(case, CHECK["RESUME"])
                    self.assertNotIn(CHECK["JOURNAL_ENV"], env)
                    self.assertNotIn(CHECK["RESTART_ENV"], env)
                self.assertEqual(list(work.glob("callee-journal.*")), [])
                if preflight:
                    self.assertIsNone(result)
                else:
                    self.assertNotIn("recovery", result)

    def test_private_process_failure_scrubs_diagnostics(self):
        runner = CHECK["run_case"]
        for case in (CHECK["COMPOSE"], CHECK["RESUME"]):
            failure = subprocess.CalledProcessError(1, ["private journal path"],
                                                    output="private seed", stderr="private state")
            with self.subTest(case=case), patch.object(subprocess, "run", side_effect=failure) as process:
                try:
                    runner(case, {})
                except ValueError as error:
                    self.assertEqual(str(error), f"{case.rsplit('::', 1)[-1]} failed")
                    display = "".join(traceback.format_exception(error))
                    for secret in ("private journal path", "private seed", "private state"):
                        self.assertNotIn(secret, display)
                else:
                    self.fail("accepted failed Rust test")
                self.assertEqual(process.call_args.kwargs["stderr"], subprocess.DEVNULL)

    def test_recovered_summary_is_exact_and_typed(self):
        validate_recovered = CHECK["validate_recovered"]
        with self.assertRaisesRegex(ValueError, "wrong pair recovery summary"):
            validate_recovered(self.report, self.source)
        valid = {"boundary": "calleeAccepted", "lostCasReply": True, "privateCommits": 1, "terminalExchanges": 0}
        for key, value in (("boundary", "published"), ("lostCasReply", 1), ("privateCommits", True),
                           ("terminalExchanges", False), ("journal", "/private")):
            with (
                self.subTest(key=key),
                self.assertRaisesRegex(ValueError, "wrong pair recovery summary"),
            ):
                validate_recovered({**self.report, "recovery": {**valid, key: value}}, self.source)
        with self.assertRaisesRegex(ValueError, "wrong pair deployment network or profile"):
            self.validate({**self.report, "recovery": valid})
        with self.assertRaisesRegex(ValueError, "unexpected composed call successor"):
            validate_recovered({**self.report, "result": {}, "recovery": valid}, self.source)

    def test_crossed_calls(self):
        arguments, caller = (entry["receipt"] for entry in self.report["deployments"])
        primary = "unexpected primary call receipt"
        shared = "invalid ScalarWitness finality evidence"
        successor = "unexpected composed call successor"
        for field, changes in (
            (
                "call",
                {
                    "contractAddress": (arguments["contractAddress"], primary),
                    "contractStateBytes": (1, primary),
                    "contractStateSha256": (digest(500), shared + ": state digest$"),
                    "event": ("Deploy", shared + ": receipt event$"),
                    "height": ("8", "unexpected composition height"),
                    "transactionId": (arguments["transactionId"], shared + ": reused transaction$"),
                    "intentId": (caller["intentId"], "reused deployment intent"),
                    "extrinsicHash": (caller["extrinsicHash"], shared + ": reused extrinsic$"),
                    "blockHash": (caller["finalizedHash"], shared + ": reused block$"),
                },
            ),
            (
                "callee",
                {
                    "contractAddress": (caller["contractAddress"], successor),
                    "contractStateBytes": (True, successor),
                    "contractStateSha256": (arguments["contractStateSha256"], successor),
                    "transactionId": (digest(207), successor),
                },
            ),
            (
                "result",
                {"route": (caller["contractAddress"], successor), "total": ("0", successor)},
            ),
        ):
            for key, (value, text) in changes.items():
                with self.subTest(field=field, key=key), self.assertRaisesRegex(ValueError, text):
                    changed = copy.deepcopy(self.report)
                    changed[field][key] = value
                    self.validate(changed)

    def test_incomplete_composition(self):
        for key in ("result", "call", "callee"):
            with (
                self.subTest(key=key),
                self.assertRaisesRegex(ValueError, "wrong pair deployment network or profile"),
            ):
                self.validate({k: v for k, v in self.report.items() if k != key})
        self.report["deployments"].reverse()
        with self.assertRaisesRegex(
            ValueError,
            r"wrong deployed operation, state or key for TypedWitness\.PairCallArguments\.claim",
        ):
            self.validate(self.report)


if __name__ == "__main__":
    unittest.main()
