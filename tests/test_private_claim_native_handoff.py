"""Exercise the K9 host launcher with synthetic artifacts and a mocked subprocess."""
from copy import deepcopy
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts/proofs"))
import private_claim_native_handoff as native

handoff = native.handoff


class NativeHandoffTest(unittest.TestCase):
    def setUp(self):
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory(dir=scratch)))
        self.proof = self.root / "proof"
        self.funding = self.root / "funding"
        self.write(self.proof / "bundle/manifest.json", b'{"entries":[]}')
        self.write(self.proof / "srs", b"synthetic K9 parameters")
        self.write(self.proof / "synthetic-claim.json", b"synthetic claim")
        record = {
            "material": {
                "manifestSha256": handoff.file_pin(self.proof / "bundle/manifest.json"),
                "srsSha256": handoff.file_pin(self.proof / "srs"),
            },
            "specification": {"policy": {
                "networkId": "undeployed", "genesis": handoff.K7["GENESIS"],
                "specVersion": 3000000, "transactionVersion": 4,
                "profile": handoff.K9["PROFILE"], "maxDust": 10**22,
            }},
        }
        self.write(self.proof / "target.json", handoff.K9["target_bytes"](record["material"]))
        self.enterContext(patch.object(handoff, "reviewed_record", return_value=record))
        self.enterContext(patch.dict(handoff.K9["fixture_pins"].__globals__, {
            "SYNTHETIC": handoff.file_pin(self.proof / "synthetic-claim.json"),
        }))
        funding_pins = {}
        for name in ("bls_midnight_2p12", *handoff.FUNDING["DUST"]):
            self.write(self.funding / name, name.encode())
            funding_pins[name] = handoff.file_pin(self.funding / name)
        dust_srs = funding_pins.pop("bls_midnight_2p12")
        self.enterContext(patch.dict(handoff.FUNDING, {"SRS": {12: dust_srs}, "DUST": funding_pins}))
        self.start = {"height": "1", "blockHash": "1" * 64}
        self.pair = {"deployment": self.row("Deploy", 2), "call": self.row("Call", 5)}

    def write(self, path, raw):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def row(self, event, height):
        size, state = handoff.STATE[event]
        block = f"{height:064x}"
        return dict(event=event, height=str(height), finalizedHeight=str(height),
                    blockHash=block, finalizedHash=block, extrinsicIndex=4,
                    extrinsicHash=f"{height + 10:064x}", transactionId=f"{height + 20:064x}",
                    intentId=f"{height + 30:064x}", contractAddress="a" * 64,
                    contractStateBytes=size, contractStateSha256=state)

    def prepare(self, host, *, drop_call_submit=False):
        work = self.root / host
        work.mkdir()
        fixture = native.stage(host, work, self.proof, self.funding)
        binary = work / "host-input"
        self.write(binary, host.encode())
        binary.chmod(0o500)
        options = {"drop_call_submit": drop_call_submit}
        if host == "cpp":
            runtime = work / "runtime-input"
            self.write(runtime, b"synthetic runtime")
            options.update(runtime=runtime, runtime_sha256=handoff.file_pin(runtime))
        run, pins = native.runner(host, work, fixture, binary, handoff.file_pin(binary), **options)
        return work, fixture, run, pins

    def result(self, stdout=None, returncode=0):
        return subprocess.CompletedProcess([], returncode,
                                           stdout=handoff.encode(self.pair) if stdout is None else stdout)

    def test_each_host_stages_and_launches_with_the_public_receipt_contract(self):
        for host, exe, pin_keys in (
            ("rust", "sdk_private_claim_localnet", {"rustTests"}),
            ("cpp", "native_client_cpp_smoke", {"cppTests", "cppRuntime"}),
        ):
            with self.subTest(host=host):
                work, fixture, run, pins = self.prepare(host)
                settings = json.loads((fixture / "localnet.json").read_bytes())
                self.assertEqual(settings["endpoint"], handoff.K7["ENDPOINT"])
                self.assertEqual(settings["parameterCache"], str(fixture / "params"))
                self.assertEqual(settings["journalDirectory"], str(fixture / "journal"))
                self.assertFalse((fixture / "journal").exists())
                self.assertEqual(pins.keys(), pin_keys)
                expected = [work / "native-host-bin" / exe]
                if host == "cpp":
                    expected.append("private-claim")
                expected.append(fixture)
                with patch.object(native.subprocess, "run", return_value=self.result()) as invoke:
                    self.assertEqual(run(self.start), self.pair)
                    invoke.assert_called_once_with(expected, cwd=work, env={}, stdout=subprocess.PIPE,
                                                   stderr=subprocess.DEVNULL, timeout=600)

    def test_lost_submit_requires_the_correlated_rust_result(self):
        work, fixture, run, _ = self.prepare("rust", drop_call_submit=True)
        raw = handoff.encode(dict(self.pair, recovery=handoff.CALL_RECOVERY))
        with patch.object(native.subprocess, "run", return_value=self.result(raw)) as invoke:
            self.assertEqual(run(self.start), (self.pair, handoff.CALL_RECOVERY))
            self.assertEqual(invoke.call_args.args[0], [
                work / "native-host-bin/sdk_private_claim_localnet", "--drop-call-submit", fixture])
        with self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: receipt pair fields$"):
            native.receipts(raw, 0, self.start)
        work, fixture, run, _ = self.prepare("cpp", drop_call_submit=True)
        with patch.object(native.subprocess, "run", return_value=self.result(raw)) as invoke:
            self.assertEqual(run(self.start), (self.pair, handoff.CALL_RECOVERY))
            self.assertEqual(invoke.call_args.args[0], [
                work / "native-host-bin/native_client_cpp_smoke", "private-claim", "--drop-call-submit", fixture])
        for recovery in (None, {}, *(
            dict(handoff.CALL_RECOVERY, **{key: value}) for key, value in (
                ("seedless", 1), ("callSubmitDispatches", True), ("callSubmitDispatches", 2),
                ("recoveredSameTransaction", False), ("boundary", "beforeDispatch"), ("extra", 1))
        )):
            record = self.pair if recovery is None else dict(self.pair, recovery=recovery)
            with (
                self.subTest(recovery=recovery),
                self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: recovery payload$"),
            ):
                native.receipts(handoff.encode(record), 0, self.start, drop_call_submit=True)

    def test_changed_binary_cannot_launch_or_supply_a_receipt(self):
        for host, before_launch, name in (
            ("rust", True, "sdk_private_claim_localnet"),
            ("cpp", False, "native_client_cpp_smoke"),
        ):
            with self.subTest(host=host, before_launch=before_launch):
                work, _, run, _ = self.prepare(host)
                executable = work / "native-host-bin" / name

                def change():
                    executable.chmod(0o700)
                    executable.write_bytes(b"changed host")

                def invoke(*args, **kwargs):
                    change()
                    return self.result()

                if before_launch:
                    change()
                with patch.object(native.subprocess, "run", side_effect=invoke) as launch:
                    with self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: staged binary pins$"):
                        run(self.start)
                    self.assertEqual(launch.call_count, 0 if before_launch else 1)

    def test_malformed_outputs_and_reused_submission_identity_fail(self):
        raw = handoff.encode(self.pair)
        for output, code, text in (
            (
                b"{",
                0,
                "^invalid native receipt JSON$",
            ),
            (raw + b"\nextra output", 0, "^K9 development handoff rejected: native line count$"),
            (raw, 1, "^K9 development handoff rejected: native exit code$"),
            (b'{"deployment": null,' + raw[1:], 0, "^invalid ScalarWitness finality evidence: duplicate field$"),
        ):
            with self.subTest(output=output, code=code), self.assertRaisesRegex(ValueError, text):
                native.receipts(output, code, self.start)
        for field in ("transactionId", "intentId", "extrinsicHash"):
            altered = deepcopy(self.pair)
            altered["call"][field] = altered["deployment"][field]
            with (
                self.subTest(reused=field),
                self.assertRaisesRegex(ValueError, f"^K9 development handoff rejected: reused {field}$"),
            ):
                native.receipts(handoff.encode(altered), 0, self.start)

    def test_unparseable_result_does_not_authorize_a_second_submission(self):
        _, _, run, _ = self.prepare("rust")
        with patch.object(native.subprocess, "run", return_value=self.result(stdout=b"invalid")) as invoke:
            with self.assertRaisesRegex(ValueError, "^invalid native receipt JSON$"):
                run(self.start)
            invoke.return_value = self.result()
            with self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: runner already invoked$"):
                run(self.start)
            invoke.assert_called_once()


    def test_interrupted_native_launch_cannot_retry_or_restart_same_handoff(self):
        for host, interruption in (
            ("rust", subprocess.TimeoutExpired("native claim", 600)),
            ("cpp", KeyboardInterrupt("synthetic interruption")),
        ):
            with self.subTest(host=host):
                work, fixture, run, _ = self.prepare(host)
                with patch.object(native.subprocess, "run", side_effect=interruption) as invoke:
                    with self.assertRaisesRegex(type(interruption), re.escape(str(interruption))):
                        run(self.start)
                    invoke.side_effect = None
                    invoke.return_value = self.result()
                    with self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: runner already invoked$"):
                        run(self.start)
                    if host == "rust":
                        # The staged executable reserves this handoff before
                        # the interrupted process creates a journal.
                        self.assertFalse((fixture / "journal").exists())
                        binary = work / "host-input"
                        with self.assertRaisesRegex(FileExistsError, "native-host-bin"):
                            native.runner(host, work, fixture, binary, handoff.file_pin(binary))
                    invoke.assert_called_once()

    def test_existing_journal_refuses_launch(self):
        for host in ("rust", "cpp"):
            with self.subTest(host=host):
                _, fixture, run, _ = self.prepare(host)
                journal = fixture / "journal"
                journal.mkdir()
                with patch.object(native.subprocess, "run", return_value=self.result()) as invoke:
                    with self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: existing journal$"):
                        run(self.start)
                    invoke.assert_not_called()
                self.assertTrue(journal.is_dir())

    def test_stale_receipt_refusal_does_not_rearm_the_handoff(self):
        _, _, run, _ = self.prepare("cpp")
        later_start = {"height": self.pair["deployment"]["height"], "blockHash": "f" * 64}
        with patch.object(native.subprocess, "run", return_value=self.result()) as invoke:
            with self.assertRaisesRegex(ValueError, "^invalid ScalarWitness finality evidence: deployment before or at start$"):
                run(later_start)
            with self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: runner already invoked$"):
                run(self.start)
            invoke.assert_called_once()


if __name__ == "__main__":
    unittest.main()
