"""Verify PairWitness funded replay inputs, observation joins and orchestration offline."""
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import runpy
import stat
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
DRIVER = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-pair-witness-call.py"))
RUN = DRIVER["run"]
AUDIT = DRIVER["AUDIT"]
INPUTS = {key: "a" * 64 for key in ("compilerDigest", "metadata", "source", "circuit", "plan",
                                   "witnessBinding", "witnessControl", "profile", "verifierKey")}
START = {"height": "1", "blockHash": "1" * 64}


def sample_report():
    deploy = dict(event="Deploy", transactionId="2" * 64, contractAddress="3" * 64, height="2",
                  finalizedHeight="2", blockHash="4" * 64, finalizedHash="4" * 64, extrinsicHash="5" * 64,
                  extrinsicIndex=1, contractStateSha256="6" * 64, contractStateBytes=1500, intentId="7" * 64)
    call = dict(deploy, event="Call", transactionId="8" * 64, height="3", finalizedHeight="3",
                blockHash="9" * 64, finalizedHash="9" * 64, extrinsicHash="b" * 64,
                contractStateSha256="c" * 64, contractStateBytes=1501, intentId="d" * 64)
    return {**DRIVER["expected_report"](INPUTS), "deployment": deploy, "receipt": call,
            "exactState": {"bytes": call["contractStateBytes"], "sha256": call["contractStateSha256"]},
            "recovery": {"boundary": "clientDroppedBeforeSubmitAck", "broadcasts": 1, "journalReloaded": True,
                         "recoveredSha256": call["transactionId"], "submittedSha256": call["transactionId"]}}


class RetainedWitnessCall(unittest.TestCase):
    def test_retained_claim(self):
        path = Path(DRIVER["RETAINED"])
        data = (ROOT / path).read_bytes()
        report = json.loads(data)
        op = DRIVER["OPERATION"]
        source = {"sourceSha256": report["sourceSha256"], "manifestSha256": report["compilerManifestSha256"],
                  "files": {op + suffix: report[key] for suffix, key in (
                      (".impact.json", "impactSha256"), (".zkir", "circuitSha256"),
                      (".witness.json", "witnessBindingSha256"), (".witness.control.json", "witnessControlSha256"))}}
        checked = DRIVER["check_retained"](source)
        self.assertEqual(checked["receipt"]["height"], "8")
        for field in ("privateValue", "privateRevision"):
            self.assertNotIn(field, checked)
        for key in source["files"]:
            with self.subTest(key=key), self.assertRaisesRegex(
                ValueError, "unexpected PairWitness identity, provider or private commit evidence"
            ):
                DRIVER["check_retained"]({**source, "files": {**source["files"], key: "0" * 64}})
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / path).parent.mkdir(parents=True)
            (root / path).write_bytes(data + b" ")
            with self.assertRaisesRegex(ValueError, "unexpected funded"):
                DRIVER["check_retained"](source, root=root)


class PairWitnessCallTest(unittest.TestCase):
    def test_rejects_crossed_private_effects_and_artifacts(self):
        report = sample_report()
        DRIVER["validate_report"](report, INPUTS)
        for change in ({"privateCommitAfterFinality": False}, {"privateCommits": True}, {"total": "0"},
                       {"privateRevision": "r3"}, {"privateValue": {}}, {"privateValueMatchesTotal": False}, {"providerCalls": []}, {"witnessControlSha256": "f" * 64}):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "private commit evidence"):
                DRIVER["validate_report"]({**report, **change}, INPUTS)

    def test_rejects_crossed_finality_links_and_unchanged_state(self):
        self.assertEqual(DRIVER["validate_receipts"](sample_report(), START),
                         [sample_report()["deployment"], sample_report()["receipt"]])
        crossed = "crossed PairWitness deployment and call"
        shared = "invalid ScalarWitness finality evidence"
        for changes, text in (({"contractAddress": "e" * 64}, crossed), ({"height": "2"}, shared + ": finalized block hash$"),
                              ({"contractStateSha256": "6" * 64}, "unchanged PairWitness state"),
                              ({"intentId": "7" * 64}, crossed), ({"event": "Deploy"}, shared + ": receipt event$"),
                              ({"contractStateBytes": True}, "unexpected PairWitness receipt")):
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, text):
                report = sample_report()
                report["receipt"].update(changes)
                report["exactState"] = {"bytes": report["receipt"]["contractStateBytes"],
                                        "sha256": report["receipt"]["contractStateSha256"]}
                DRIVER["validate_receipts"](report, START)
        for field, value, text in (
            ("recovery", {}, "wrong PairWitness recovery"),
            ("exactState", {"bytes": 1500, "sha256": "c" * 64}, "wrong PairWitness exact state"),
            ("exactState", {"bytes": 1501, "sha256": "6" * 64}, "wrong PairWitness exact state"),
        ):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, text):
                DRIVER["validate_receipts"]({**sample_report(), field: value}, START)

    def test_stage_parameters_and_owner_only_journal(self):
        with TemporaryDirectory() as temporary:
            work = Path(temporary)
            cache = work / "cache"
            env = {"NOCTIUM_CHECKOUT": str(cache), "NOCTIUM_TYPED_WITNESS_NODE": "stale endpoint"}
            stage = Mock()
            with patch.dict(DRIVER["FUNDS"], prepare_parameters=stage):
                DRIVER["prepare"](work, work / "bundle", env)
            stage.assert_called_once_with(work, cache=cache)
            self.assertEqual(stat.S_IMODE((work / "journal").stat().st_mode), 0o700)
            self.assertNotIn("NOCTIUM_TYPED_WITNESS_NODE", env)
            self.assertEqual(env["NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256"], DRIVER["MANIFEST"])

    def test_subprocess_requires_exact_test_and_single_marker(self):
        case, marker = DRIVER["CASE"], DRIVER["MARKER"]
        payload = marker + json.dumps(sample_report())
        ok = f"test {case} ... ok"
        for lines, text in (((ok,), "unexpected PairWitness report production"),
                            ((ok, payload, payload), "unexpected PairWitness report production"),
                            (("wrong selector", payload), "wrong PairWitness Rust test selection")):
            mocked = subprocess.CompletedProcess([], 0, stdout="\n".join(lines).encode())
            with self.subTest(case=lines[0]), patch.object(subprocess, "run", return_value=mocked), \
                    self.assertRaisesRegex(ValueError, text):
                DRIVER["run_case"](case, {})
        mocked = subprocess.CompletedProcess([], 0, stdout=f"{payload}\n{ok}".encode())
        with patch.object(subprocess, "run", return_value=mocked):
            self.assertEqual(DRIVER["run_case"](case, {}), sample_report())

    def run_mock_replay(self, *, preflight=False, bad_endpoint=False, drift=False):
        events = []
        env = {}
        data = sample_report()

        def bundle_inputs(*_):
            events.append("inputs")
            return {**INPUTS, "source": "f" * 64} if drift and events.count("inputs") == 2 else INPUTS

        def prepare(*_):
            events.append("prepare")

        def run_case(case, settings):
            events.append(case)
            if case == DRIVER["CASE"]:
                self.assertEqual(settings["NOCTIUM_TYPED_WITNESS_NODE"], AUDIT["ENDPOINT"])
                return deepcopy(data)

        @contextmanager
        def node(prefix, *, separate_relay_bridge):
            self.assertTrue(separate_relay_bridge)
            events.append("open")
            try:
                yield "http://127.0.0.1:49944" if bad_endpoint else AUDIT["ENDPOINT"]
            finally:
                events.append("close")

        def start(endpoint):
            self.assertEqual(endpoint, AUDIT["ENDPOINT"])
            events.append("start")
            return START

        def verify_chain(rows, tip):
            self.assertEqual(rows, [data["deployment"], data["receipt"]])
            self.assertEqual(tip, START)
            events.append("canonical receipt and state verification")

        with patch.dict(RUN.__globals__, {"bundle_inputs": bundle_inputs, "prepare": prepare, "run_case": run_case}), \
                patch.dict(DRIVER["COUNTER"]["CHAIN"], {"disposable_node": node}), \
                patch.dict(DRIVER["COUNTER"], {"check_chain": verify_chain}), \
                patch.dict(AUDIT, {"capture_start": start}):
            if bad_endpoint or drift:
                reason = "endpoint" if bad_endpoint else "replay inputs"
                with self.assertRaisesRegex(ValueError, reason):
                    RUN(ROOT, ROOT, ROOT, env, preflight=preflight)
            else:
                outcome = RUN(ROOT, ROOT, ROOT, env, preflight=preflight)
                if preflight:
                    self.assertIsNone(outcome)
                else:
                    self.assertIs(outcome["releaseCredit"], False)
                    self.assertEqual(outcome["start"], START)
        return events

    def test_replay_verifies_chain_and_rechecks_inputs_before_output(self):
        expected = ["inputs", "prepare", DRIVER["PREFLIGHT"], "open", "start", DRIVER["CASE"],
                    "canonical receipt and state verification", "inputs", "close"]
        self.assertEqual(self.run_mock_replay(), expected)
        self.assertEqual(self.run_mock_replay(drift=True), expected)

    def test_wrong_endpoint_stops_before_rust_and_preflight_never_starts_node(self):
        prefix = ["inputs", "prepare", DRIVER["PREFLIGHT"]]
        self.assertEqual(self.run_mock_replay(preflight=True), prefix)
        self.assertEqual(self.run_mock_replay(bad_endpoint=True), [*prefix, "open", "close"])


if __name__ == "__main__":
    unittest.main()
