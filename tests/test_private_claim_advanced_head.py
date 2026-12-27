"""Exercise K9 SDK framing and the audit-driver contract with fake RPC and auditor I/O."""

from copy import deepcopy
from hashlib import sha256
import importlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


EXPERIMENTS = Path(__file__).resolve().parents[1] / "build/experiments"
sys.path.insert(0, str(EXPERIMENTS.parents[1] / "scripts/proofs"))
replay = importlib.import_module("replay-private-claim-receipts")
handoff = replay.handoff


def block(height):
    return sha256(f"synthetic block {height}".encode()).hexdigest()


def row(event, inclusion, finalized, state, address):
    label = f"synthetic {event}"
    digest = lambda key: sha256((label + key).encode()).hexdigest()
    return dict(event=event, transactionId=digest("tx"), intentId=digest("intent"),
                contractAddress=address, height=str(inclusion), blockHash=block(inclusion),
                finalizedHeight=str(finalized), finalizedHash=block(finalized),
                extrinsicIndex=3, extrinsicHash=digest("extrinsic"),
                contractStateBytes=len(state), contractStateSha256=sha256(state).hexdigest())


class HeadAdvanceTest(unittest.TestCase):
    def test_driver_preserves_the_sdk_recorded_head(self):
        deployment_state = b"synthetic deployment state"
        claim_state = b"synthetic claim state"
        address = "a" * 64
        start = dict(height="1", blockHash=block(1))
        for host in ("swift", "android"):
            for recorded_head in (8, 9):
                # Record at inclusion or one block later. The auditor sees a tip of 10.
                with self.subTest(host=host, recorded_head=recorded_head):
                    self.check_head(host, start, deployment_state, claim_state, address, recorded_head)

    def check_head(self, host, start, deployment_state, claim_state, address, recorded_head):
        pair = dict(deployment=row("Deploy", 3, 4, deployment_state, address),
                    call=row("Call", 8, recorded_head, claim_state, address))
        states = {row["event"]: (row["contractStateBytes"], row["contractStateSha256"])
                  for row in pair.values()}
        later = deepcopy(pair)
        later["call"].update(finalizedHeight="10", finalizedHash=block(10))
        altered = deepcopy(pair)
        altered["call"]["extrinsicIndex"] += 1

        EXPERIMENTS.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=EXPERIMENTS, prefix="synthetic-head.") as directory:
            work = Path(directory)
            auditor = work / "auditor"
            srs = work / "srs"
            auditor.write_bytes(b"synthetic auditor")
            srs.write_bytes(b"synthetic parameters")
            endpoint = handoff.K7["ENDPOINT"]
            reference = {"material": {"srsSha256": handoff.file_pin(srs)}}
            pins = {"swift_fixture": None}
            if host == "swift":
                name = "swift-claim-0123456789abcdef.state"
                (work / name).write_bytes(claim_state)
                pins["swift_fixture"] = work
                stream = b"\n".join([
                    (handoff.SWIFT_CASE + " started.").encode(),
                    handoff.SWIFT_MARKER.encode() + handoff.encode(dict(pair, stateFile=name)),
                    (handoff.SWIFT_CASE + " passed (1 second).").encode(),
                ])
            else:
                stream = b"\n".join([
                    b"INSTRUMENTATION_RESULT: stream=Noctium Android witness passed",
                    handoff.ANDROID_MARKER.encode(), handoff.encode(pair),
                    handoff.ANDROID_STATE.encode() + claim_state.hex().encode(),
                    b"INSTRUMENTATION_CODE: -1",
                ])
            with (
                patch.object(handoff, "STATE", states),
                patch.object(handoff, "reviewed_record", return_value=reference),
                patch.dict(handoff.K7, {"rpc": lambda method, args: "0x" + block(args[0])}),
            ):
                parsed = handoff.receipts(host, stream, 0, start, **pins)
                self.assertEqual(parsed, pair)

                def audit_result(output):
                    def run(command, *, input, check, **unused):
                        self.assertEqual(command, [auditor, endpoint, srs])
                        self.assertTrue(check)
                        self.assertEqual(json.loads(input), pair)
                        return subprocess.CompletedProcess(command, 0, handoff.encode(output))
                    return run

                args = (endpoint, parsed, start, auditor, handoff.file_pin(auditor), srs)
                with patch.object(replay.subprocess, "run", side_effect=audit_result(pair)):
                    replay.audit(*args)
                for output in (later, altered):
                    with (
                        patch.object(replay.subprocess, "run", side_effect=audit_result(output)),
                        self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: audited receipts$"),
                    ):
                        replay.audit(*args)
                failure = subprocess.CalledProcessError(1, [auditor], stderr=b"synthetic rejected status")
                with (
                    patch.object(replay.subprocess, "run", side_effect=failure),
                    self.assertRaisesRegex(SystemExit, "^PrivateClaim K9 replay failed during audit$"),
                    replay.phase("audit"),
                ):
                    replay.audit(*args)


if __name__ == "__main__":
    unittest.main()
