"""Offline regression checks for private counter receipt and recovery evidence."""
from contextlib import nullcontext, redirect_stdout
import copy
import hashlib
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
import unittest
from unittest.mock import Mock, patch


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = runpy.run_path(str(ROOT / "tests/compiler_fixture.py"))
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/replay-private-counter-finality.py"))
COMPILER = FIXTURE["digest"](CHECK["IDENTITY"], ROOT)
REPORT_PATH = ROOT / "docs/development/private-counter-finality.json"


def digest(n):
    return f"{n:064x}"


def receipt(event, n, contract=digest(90)):
    state = CHECK["STATES"][0 if event == "Deploy" else 1]
    return {
        "event": event,
        "transactionId": digest(n),
        "contractAddress": contract,
        "height": str(n + 1),
        "blockHash": digest(n + 100),
        "finalizedHeight": str(n + 2),
        "finalizedHash": digest(n + 101),
        "extrinsicIndex": 0,
        "extrinsicHash": digest(n + 200),
        "contractStateSha256": state,
        "intentId": digest(n + 300),
        "contractStateBytes": 1488,
    }


def sample():
    deployment = receipt("Deploy", 1)
    first = receipt("Call", 4)
    second = receipt("Call", 7)
    second["contractStateSha256"] = CHECK["STATES"][2]
    rows = [deployment, first, second]
    calls = []
    for row, expected, revision in zip(rows[1:], ("1", "2"), ("r2", "r3"), strict=True):
        calls.append({
            "expected": expected,
            "privateRevision": revision,
            "receipt": row,
            "recovery": {
                "boundary": "clientDroppedBeforeSubmitAck",
                "submittedSha256": row["transactionId"],
                "recoveredSha256": row["transactionId"],
                "journalReloaded": True,
                "broadcasts": 1,
            },
        })
    return {**CHECK["PINS"], "compilerDigest": COMPILER, "manifestSha256": digest(999),
            "deployment": deployment, "calls": calls}


class PrivateCounterFinalityTest(unittest.TestCase):
    def setUp(self):
        self.report = sample()
        self.manifest = self.report["manifestSha256"]

    def reject(self, mutate, text):
        CHECK["validate"](self.report, self.manifest)
        bad = copy.deepcopy(self.report)
        mutate(bad)
        with self.assertRaisesRegex(ValueError, text):
            CHECK["validate"](bad, self.manifest)

    def test_accepts_two_ordered_calls(self):
        self.assertEqual(CHECK["validate"](self.report, self.manifest),
                         [self.report["deployment"], *(c["receipt"] for c in self.report["calls"])])

    def test_retained_run(self):
        raw = REPORT_PATH.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(),
                         runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("counters")["private-counter-finality"])
        retained = json.loads(raw, object_pairs_hook=CHECK["AUDIT"]["unique"])
        manifest = "91909db66170fff53d23bfa1ec76124f20011a634f1f0bc28088407da13c10a6"
        self.assertEqual(CHECK["validate"](retained, manifest),
                         [retained["deployment"], *(c["receipt"] for c in retained["calls"])])

    def test_rejects_a_record_without_a_compiler(self):
        for change in (lambda bad: bad.pop("compilerDigest"),
                       lambda bad: bad.update(compilerDigest="A" * 64)):
            self.reject(change, "the record names no compiler digest")

    def run_with_bundle_of(self, compiler, *, result_lines=1):
        """Run the program with a bundle of this compiler and return what it prints."""
        self.enterContext(FIXTURE["inventory"](CHECK["IDENTITY"]))
        external, check = subprocess.run, Mock()

        def program(command, **options):
            if command[0] == "git":
                return external(command, **options)
            output = ""
            if command[0] == "bash":
                bundle = Path(command[2])
                bundle.mkdir()
                (bundle / "manifest.json").write_text(
                    json.dumps({"entries": [{"role": "source", "name": "examples/PrivateStateCounter.lean"}],
                                "compiler": {"sourceDigest": compiler}}))
            elif "--exact" in command:
                report = {key: value for key, value in self.report.items()
                          if key != "compilerDigest"}
                report["manifestSha256"] = options["env"]["NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256"]
                selected = command[command.index("--") - 1]
                output = CHECK["MARKER"] + json.dumps(report) + "\n"
                output += f"test {selected} ... ok\n" * result_lines
            return subprocess.CompletedProcess(command, 0, output)

        printed = io.StringIO()
        with (
            patch.dict(CHECK["FUNDS"], prepare_parameters=Mock()),
            patch.dict(CHECK["CHAIN"], disposable_node=lambda _: nullcontext("local")),
            patch.dict(CHECK["AUDIT"], capture_start=Mock()),
            patch.dict(CHECK["main"].__globals__, check_chain=check),
            patch.object(subprocess, "run", side_effect=program),
            patch.object(sys, "argv", ["replay"]),
            redirect_stdout(printed),
        ):
            CHECK["main"]()
        check.assert_called_once()
        return json.loads(printed.getvalue())

    def test_requires_exactly_one_success_for_the_selected_counter(self):
        for count in (0, 2):
            with self.subTest(count=count), self.assertRaisesRegex(ValueError, "counter test selection"):
                self.run_with_bundle_of(COMPILER, result_lines=count)

    def test_a_run_takes_the_compiler_from_its_bundle(self):
        self.assertEqual(self.run_with_bundle_of(COMPILER)["compilerDigest"], COMPILER)
        with self.assertRaisesRegex(ValueError, "the bundles name compiler 6+, but commit "):
            self.run_with_bundle_of("6" * 64)

    def test_rejects_changed_effects_and_wrong_manifest(self):
        for field, value in (("expected", "2"), ("privateRevision", "r4")):
            self.reject(
                lambda bad, field=field, value=value: bad["calls"][0].__setitem__(field, value),
                "unexpected counter effects",
            )
        with self.assertRaisesRegex(ValueError, "unexpected counter bundle"):
            CHECK["validate"](self.report, digest(998))

    def test_rejects_alias_identity_and_repeated_transaction(self):
        self.reject(
            lambda bad: bad["calls"][1]["receipt"].__setitem__(
                "intentId", bad["calls"][0]["receipt"]["intentId"]
            ),
            "unexpected counter repeated intent",
        )
        self.reject(
            lambda bad: bad["calls"][1]["receipt"].__setitem__(
                "transactionId", bad["calls"][0]["receipt"]["transactionId"]
            ),
            "unexpected counter recovery",
        )

    def test_rejects_tampered_recovery_and_boolean_broadcast_count(self):
        self.reject(
            lambda bad: bad["calls"][0]["recovery"].__setitem__("recoveredSha256", digest(808)),
            "unexpected counter recovery",
        )
        self.reject(
            lambda bad: bad["calls"][1]["recovery"].__setitem__("broadcasts", True),
            "unexpected counter recovery",
        )

    def test_rejects_premature_heights_crossed_address_and_call_order(self):
        self.reject(
            lambda bad: bad["calls"][0]["receipt"].__setitem__("height", "2"),
            "unexpected counter call order",
        )
        self.reject(
            lambda bad: bad["calls"][1]["receipt"].__setitem__("contractAddress", digest(91)),
            "unexpected counter call order",
        )
        self.reject(
            lambda bad: bad["calls"][1]["receipt"].__setitem__("height", "5"),
            "unexpected counter call order",
        )

    def test_rejects_reused_block_at_different_heights(self):
        self.reject(
            lambda bad: bad["calls"][1]["receipt"].update(
                blockHash=bad["deployment"]["finalizedHash"]
            ),
            "invalid ScalarWitness finality evidence: reused block$",
        )

    def test_rejects_changed_public_state(self):
        self.reject(
            lambda bad: bad["calls"][1]["receipt"].update(contractStateBytes=1483),
            "unexpected counter receipt",
        )
        self.reject(
            lambda bad: bad["calls"][0]["receipt"].update(contractStateSha256=digest(123)),
            "invalid ScalarWitness finality evidence: state digest$",
        )
        self.reject(
            lambda bad: bad["calls"][0]["recovery"].update(journalReloaded=1),
            "unexpected counter recovery",
        )

    def test_rejects_repeated_transaction_even_with_matching_recovery(self):
        def replay(bad):
            transaction = bad["calls"][0]["receipt"]["transactionId"]
            last = bad["calls"][1]
            last["receipt"]["transactionId"] = transaction
            last["recovery"].update(submittedSha256=transaction, recoveredSha256=transaction)
        self.reject(replay, "invalid ScalarWitness finality evidence: reused transaction$")

    def test_checks_node_state_and_extrinsic_at_the_claimed_position(self):
        rows = CHECK["validate"](self.report, self.manifest)
        start = {"height": "1", "blockHash": digest(100)}
        hashes = {1: "0x" + start["blockHash"]}
        states, blocks = {}, {}
        for index, row in enumerate(rows):
            data = bytes([index]) * 1488
            row["contractStateSha256"] = hashlib.sha256(data).hexdigest()
            extrinsic = bytes([index + 1])
            row["extrinsicHash"] = hashlib.blake2b(extrinsic, digest_size=32).hexdigest()
            for height, field in (("height", "blockHash"), ("finalizedHeight", "finalizedHash")):
                block = "0x" + row[field]
                hashes[int(row[height])] = block
                states[(row["contractAddress"], block)] = "0x" + data.hex()
            blocks["0x" + row["blockHash"]] = {"block": {
                "header": {"number": hex(int(row["height"]))},
                "extrinsics": ["0x" + extrinsic.hex()]}}

        def rpc(method, args):
            if method == "chain_getBlockHash":
                return hashes[args[0]]
            if method == "midnight_contractState":
                return states[tuple(args)]
            self.assertEqual(method, "chain_getBlock")
            return blocks[args[0]]

        with patch.dict(CHECK["AUDIT"], rpc=rpc, finalized_tip=lambda: (10, digest(10))):
            audit = CHECK["check_chain"]
            audit(rows, start)
            for field, value, text in (("extrinsicIndex", 1, "extrinsic inclusion"),
                                       ("extrinsicHash", digest(444), "extrinsic inclusion"),
                                       ("contractStateSha256", digest(445), "ledger state"),
                                       ("contractStateBytes", 1485, "ledger state"),
                                       ("finalizedHash", digest(446), "canonical block")):
                with self.subTest(field=field), patch.dict(rows[1], {field: value}), \
                        self.assertRaisesRegex(ValueError, "unexpected counter " + text):
                    audit(rows, start)
            with (
                patch.dict(CHECK["AUDIT"], finalized_tip=lambda: (8, digest(8))),
                self.assertRaisesRegex(ValueError, "unexpected counter future receipt"),
            ):
                audit(rows, start)
            with self.assertRaisesRegex(ValueError, "unexpected counter starting head"):
                audit(rows, {"height": rows[0]["height"], "blockHash": rows[0]["blockHash"]})
            with self.assertRaisesRegex(ValueError, "unexpected counter starting head"):
                audit(rows, dict(start, blockHash=digest(123)))
            with patch.dict(states, {(rows[2]["contractAddress"], "0x" + rows[2]["finalizedHash"]): "0x00"}):
                with self.assertRaisesRegex(ValueError, "unexpected counter ledger state"):
                    audit(rows, start)
            audit(rows, start)

    def test_rejects_sensitive_extras_and_altered_operation_digests(self):
        self.reject(lambda bad: bad.update(privateJournal="extra"), "unexpected counter operation")
        self.reject(lambda bad: bad["calls"][1].update(callbacks=[]), "unexpected counter effects")
        self.reject(
            lambda bad: bad["calls"][0]["recovery"].update(attemptId="extra"),
            "unexpected counter recovery",
        )
        self.reject(
            lambda bad: bad["calls"][0]["receipt"].update(witness="extra"),
            "unexpected counter receipt",
        )
        for field in ("entrypoint", "genesis", "parametersSha256", "circuitSha256",
                      "impactSha256", "witnessControlSha256"):
            self.reject(
                lambda bad, field=field: bad.__setitem__(field, "changed"),
                "unexpected counter operation",
            )


if __name__ == "__main__":
    unittest.main()
