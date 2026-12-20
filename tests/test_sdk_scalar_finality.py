"""Offline checks for the fresh SDK receipt controller. No wallet or node required."""
import copy
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-finality.py"))
VERIFY = CHECK["verify"]
ENDPOINT = CHECK["ENDPOINT"]
SENTINEL = "PRIVATE-FINALITY-SENTINEL"


def digest(n):
    return f"{n:064x}"


def extrinsic(n):
    return bytes([n]) * 100


def receipt(event, n):
    return {"event": event, "transactionId": digest(n + 32), "contractAddress": digest(67),
            "height": str(n), "blockHash": digest(n), "finalizedHeight": str(n + 1),
            "finalizedHash": digest(n + 1), "extrinsicIndex": 1,
            "extrinsicHash": hashlib.blake2b(extrinsic(n), digest_size=32).hexdigest(),
            "contractStateSha256": CHECK["STATES"][event]}


def sample():
    return {"deployment": receipt("Deploy", 5), "call": receipt("Call", 8)}


def continuation():
    second = receipt("Call", 11)
    second["contractStateSha256"] = CHECK["SECOND_CALL_STATE"]
    return {**sample(), "secondCall": second}


class HistoricalBinding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sdk = ROOT / "sdk/typescript/test"
        with mock.patch.object(sys, "path", [str(sdk), *sys.path]):
            cls.profile = runpy.run_path(str(sdk / "check-scalar-profile.py"))

    def setUp(self):
        self.heads, self.pairs = {}, {}
        n = 4
        for scenario in ("normal", "dropped"):
            self.heads[scenario], self.pairs[scenario] = {}, {}
            for host in ("node", "browser"):
                pair = {"deployment": receipt("Deploy", n), "call": receipt("Call", n + 3)}
                for row in pair.values():
                    row["contractAddress"] = digest(500 + n)
                self.pairs[scenario][host] = pair
                self.heads[scenario][host] = [str(n + 3), None if scenario == "dropped" else str(n + 3), str(n + 4)]
                n += 6
        CHECK["validate_corpus"](self.pairs, self.heads)
        self.profile["replay_rows"](self.heads)

    def test_transaction_and_extrinsic_ids_are_unique_across_all_eight_receipts(self):
        slots = [(scenario, host, role) for scenario, hosts in self.pairs.items()
                 for host, pair in hosts.items() for role in pair]
        for key in ("transactionId", "extrinsicHash"):
            for i, (scenario, host, role) in enumerate(slots):
                for other, worker, event in slots[:i]:
                    bad = copy.deepcopy(self.pairs)
                    bad[scenario][host][role][key] = bad[other][worker][event][key]
                    with self.subTest(field=key, first=slots[i], second=(other, worker, event)):
                        with self.assertRaises(ValueError):
                            CHECK["validate_corpus"](bad, self.heads)

    def test_host_and_scenario_membership_and_public_fields(self):
        for path in [(), ("normal",), ("dropped",), ("normal", "node"), ("dropped", "browser")]:
            for action in ("remove", "extra"):
                bad = copy.deepcopy(self.pairs)
                obj = bad
                for key in path:
                    obj = obj[key]
                if action == "remove":
                    obj.pop(next(iter(obj)))
                else:
                    obj["wallet"] = SENTINEL
                with self.subTest(path=path, action=action), self.assertRaises(ValueError):
                    CHECK["validate_corpus"](bad, self.heads)
        for scenario, hosts in self.pairs.items():
            for host, pair in hosts.items():
                for role, opposite in (("deployment", "call"), ("call", "deployment")):
                    changes = {"event": pair[opposite]["event"],
                               "contractStateSha256": pair[opposite]["contractStateSha256"],
                               "contractAddress": digest(3000), "outcome": "partialSuccess"}
                    changes.update(dict.fromkeys(("attemptId", "journal", "intentId", "contractState",
                                                  "proof", "transaction", "seed", "signature"), SENTINEL))
                    for key, value in changes.items():
                        bad = copy.deepcopy(self.pairs)
                        bad[scenario][host][role][key] = value
                        with self.subTest(slot=(scenario, host, role), field=key), self.assertRaises(ValueError):
                            CHECK["validate_corpus"](bad, self.heads)

    def test_inclusion_and_observed_heights_bind_each_worker(self):
        for scenario, hosts in self.heads.items():
            for host, heights in hosts.items():
                for index in (0, 2):
                    for value in (int(heights[index]), "0" + heights[index], True, None, "42"):
                        bad = copy.deepcopy(self.heads)
                        bad[scenario][host][index] = value
                        with self.subTest(slot=(scenario, host, index), value=value), self.assertRaises(ValueError):
                            CHECK["validate_corpus"](self.pairs, bad)
                # The historical replay separately checks acknowledgement policy.
                for value in (False, "0", heights[2], None if scenario == "normal" else heights[0]):
                    bad = copy.deepcopy(self.heads)
                    bad[scenario][host][1] = value
                    with self.assertRaises(ValueError):
                        self.profile["replay_rows"](bad)
            swapped = copy.deepcopy(self.pairs)
            swapped[scenario] = {"node": swapped[scenario]["browser"], "browser": swapped[scenario]["node"]}
            with self.assertRaises(ValueError):
                CHECK["validate_corpus"](swapped, self.heads)

    def test_equal_height_swaps_need_the_historical_record_pin(self):
        # Both ledgers can independently finalize at the same heights. Metadata
        # alone cannot identify which worker produced a valid pair in that case.
        hosts = self.pairs["normal"]
        self.heads["normal"]["browser"] = list(self.heads["normal"]["node"])
        for role in ("deployment", "call"):
            for field in ("height", "finalizedHeight"):
                hosts["browser"][role][field] = hosts["node"][role][field]
        CHECK["validate_corpus"](self.pairs, self.heads)
        def record():
            return json.dumps({"publicReceipts": self.pairs, "finalizedHeads": self.heads},
                              sort_keys=True).encode()
        original = self.profile["sha"](record())
        hosts["node"], hosts["browser"] = hosts["browser"], hosts["node"]
        CHECK["validate_corpus"](self.pairs, self.heads)
        self.profile["replay_rows"](self.heads)
        with mock.patch.dict(self.profile["HEAD_REPORTS"], {"sample": original}):
            with self.assertRaisesRegex(ValueError, "unreviewed SDK qualification"):
                self.profile["check_qualification"](None, record(), "sample")

    def test_fresh_corpus_requires_four_strict_pre_deployment_pins(self):
        fresh = CHECK["validate_fresh_corpus"]
        starts = {scenario: {host: {"height": str(int(pair["deployment"]["height"]) - 1),
                                    "blockHash": digest(100 + int(pair["deployment"]["height"]))}
                             for host, pair in hosts.items()}
                  for scenario, hosts in self.pairs.items()}
        fresh(self.pairs, self.heads, starts)
        genesis = {"height": "0", "blockHash": CHECK["GENESIS"]}
        # Independent ledgers may share genesis and even the first observed height.
        fresh(self.pairs, self.heads, {mode: dict.fromkeys(hosts, genesis) for mode, hosts in starts.items()})
        for scenario, hosts in starts.items():
            for host, start in hosts.items():
                pair = self.pairs[scenario][host]
                for change in [{"height": v} for v in [None, False, 0, "0", "01", "+1", "1.0", str(2**64),
                                                       pair["deployment"]["height"], pair["call"]["height"]]] + [
                    {"blockHash": v} for v in [None, CHECK["GENESIS"], "a" * 63, "A" * 64,
                                                pair["deployment"]["blockHash"], pair["call"]["finalizedHash"]]
                ] + [{"wallet": SENTINEL}]:
                    bad = copy.deepcopy(starts)
                    bad[scenario][host] = start | change
                    with self.subTest(scenario=scenario, host=host, change=change), self.assertRaises(ValueError):
                        fresh(self.pairs, self.heads, bad)
        for path in [(), ("normal",), ("dropped", "browser")]:
            for remove in (True, False):
                bad = copy.deepcopy(starts)
                obj = bad
                for key in path:
                    obj = obj[key]
                if remove:
                    obj.pop(next(iter(obj)))
                else:
                    obj["unexpected"] = SENTINEL
                with self.assertRaises(ValueError):
                    fresh(self.pairs, self.heads, bad)
        swapped = copy.deepcopy(starts)
        swapped["normal"]["node"] = starts["dropped"]["browser"]
        with self.assertRaises(ValueError):
            fresh(self.pairs, self.heads, swapped)
        for scenario, ack in [("normal", None), ("normal", "8"), ("dropped", "19")]:
            bad = copy.deepcopy(self.heads)
            bad[scenario]["node"][1] = ack
            with self.assertRaises(ValueError):
                fresh(self.pairs, bad, starts)


class PublicShape(unittest.TestCase):

    def test_only_projected_receipts(self):
        pair = sample()
        self.assertEqual(CHECK["validate"](pair), pair)
        for field, bad in [
            ("height", True), ("height", 8), ("height", "08"), ("height", "0"),
            ("finalizedHeight", str(2**64)), ("finalizedHeight", "7"),
            ("finalizedHash", digest(8)), ("blockHash", digest(5)), ("event", "Deploy"),
            ("transactionId", digest(37)), ("transactionId", "A"*64),
            ("contractAddress", digest(0)), ("contractStateSha256", digest(0)),
            ("extrinsicIndex", False), ("extrinsicIndex", -1), ("extrinsicIndex", 2**32),
            ("extrinsicHash", pair["deployment"]["extrinsicHash"]),
            ("outcome", "partialSuccess"), ("attemptId", SENTINEL), ("journal", SENTINEL),
            ("contractState", [1, 2]), ("intentId", digest(1))
        ]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                CHECK["validate"]({**pair, "call": {**pair["call"], field: bad}})
        for bad in ({"call": pair["call"]}, {**pair, "private": SENTINEL},
                    {**pair, "deployment": {**pair["deployment"], "finalizedHeight": "8",
                                           "finalizedHash": digest(8)}}):
            with self.assertRaises(ValueError):
                CHECK["validate"](bad)

    def test_duplicate_keys_and_sizes(self):
        wire = json.dumps(sample()).encode()
        for bad in (wire.replace(b'"height":', b'"height":"1","height":', 1),
                    wire + b" " * CHECK["MAX_REPORT"], b"\xff"):
            with self.assertRaises(ValueError):
                CHECK["parse"](bad)

    def test_continuation_requires_all_three_public_receipts(self):
        report = continuation()
        validate = CHECK["validate_continuation"]
        self.assertEqual(validate(report), report)
        with self.assertRaises(ValueError):
            CHECK["validate"](report)
        for bad in (sample(), {**report, "wallet": SENTINEL}, {**report, "secondCall": None}):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                validate(bad)
        for role in report:
            bad = copy.deepcopy(report)
            bad[role]["contractState"] = SENTINEL
            with self.subTest(role=role), self.assertRaises(ValueError):
                validate(bad)
        for role, state in (("call", CHECK["SECOND_CALL_STATE"]), ("secondCall", CHECK["STATES"]["Call"])):
            bad = copy.deepcopy(report)
            bad[role]["contractStateSha256"] = state
            with self.subTest(role=role), self.assertRaises(ValueError):
                validate(bad)

    def test_continuation_rejects_crossed_or_unordered_second_receipts(self):
        report = continuation()
        fields = ("transactionId", "extrinsicHash", "blockHash", "finalizedHash")
        changes = [(field, report[role][field]) for field in fields for role in ("deployment", "call")]
        changes += [
            ("contractAddress", digest(99)), ("event", "Deploy"),
            ("height", report["call"]["finalizedHeight"]), ("finalizedHeight", "10"),
            ("height", "011"), ("extrinsicIndex", False), ("proof", SENTINEL),
        ]
        for field, value in changes:
            bad = {**report, "secondCall": {**report["secondCall"], field: value}}
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                CHECK["validate_continuation"](bad)

    def test_rpc_requires_matching_response_and_no_redirect(self):
        with mock.patch("http.client.HTTPConnection") as http:
            reply = http.return_value.getresponse.return_value
            reply.status = 200
            envelope = {"jsonrpc": "2.0", "id": 1, "result": "ok"}
            reply.read.return_value = json.dumps(envelope).encode()
            self.assertEqual(CHECK["rpc"]("chain_getFinalizedHead", []), "ok")
            http.assert_called_once_with("127.0.0.1", 39944, timeout=10)
            for changed in ({"id": True}, {"id": 2}, {"jsonrpc": "1.0"}, {"error": SENTINEL}):
                reply.read.return_value = json.dumps({**envelope, **changed}).encode()
                with self.assertRaises(ValueError):
                    CHECK["rpc"]("chain_getFinalizedHead", [])
            reply.status = 307
            reply.read.return_value = json.dumps(envelope).encode()
            with self.assertRaises(ValueError):
                CHECK["rpc"]("chain_getFinalizedHead", [])


class LiveBoundary(unittest.TestCase):
    def setUp(self):
        states = ROOT / "tests/witness62-public/states"
        self.states = {event: (states / f"321-{event.lower()}.bin").read_bytes()
                       for event in ("Deploy", "Call")}
        self.pair = sample()
        self.answers = {
            ("chain_getFinalizedHead", ()): "0x" + digest(10),
            ("chain_getHeader", ("0x" + digest(10),)): {"number": "0xa"},
            ("chain_getBlockHash", (0,)): "0x" + CHECK["GENESIS"],
            ("chain_getBlockHash", (10,)): "0x" + digest(10),
        }
        for row in self.pair.values():
            self.bind_receipt(row, self.states[row["event"]])
        self.rpc = mock.Mock(side_effect=lambda method, params: self.answers[method, tuple(params)])
        self.run = self.enterContext(mock.patch.object(subprocess, "run"))
        self.run.return_value.stdout = json.dumps(self.pair).encode()
        self.enterContext(mock.patch.dict(VERIFY.__globals__, {
            "rpc": self.rpc, "SRS": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        }))

    def verify(self):
        return VERIFY(ENDPOINT, self.pair, Path(__file__), Path(__file__))

    def bind_receipt(self, row, state):
        n = int(row["height"])
        for i in (n, int(row["finalizedHeight"])):
            block = "0x" + digest(i)
            self.answers["chain_getBlockHash", (i,)] = block
            self.answers["midnight_contractState", (row["contractAddress"], block)] = state.hex()
        self.answers["chain_getBlock", ("0x" + digest(n),)] = {
            "block": {
                "header": {"number": hex(n), "parentHash": "0x" + digest(n - 1)},
                "extrinsics": ["0x1234", "0x" + extrinsic(n).hex()],
            },
        }

    def prepare_continuation(self):
        self.report = continuation()
        second = self.report["secondCall"]
        state = bytearray(self.states["Call"])
        # The retained Ledger 9 fixture encodes the total in two places.
        state[31] = state[76] = 18
        self.bind_receipt(second, state)
        head = "0x" + digest(13)
        self.answers.update({
            ("chain_getFinalizedHead", ()): head,
            ("chain_getHeader", (head,)): {"number": "0xd"},
            ("chain_getBlockHash", (13,)): head,
            ("chain_getBlockHash", (4,)): "0x" + digest(4),
            ("midnight_contractState", (second["contractAddress"], "0x" + digest(10))): self.states["Call"].hex(),
        })
        self.start = {"height": "4", "blockHash": digest(4)}
        self.run.return_value.stdout = json.dumps(self.report).encode()

    def verify_continuation(self):
        return CHECK["verify_continuation"](
            ENDPOINT, self.report, Path(__file__), Path(__file__), start=self.start)

    def test_capture_genesis_and_later_tip_then_recheck_before_auditor(self):
        capture = CHECK["capture_start"]
        for n, digest_at in [(0, CHECK["GENESIS"]), (4, digest(4))]:
            head = "0x" + digest_at
            self.answers["chain_getBlockHash", (n,)] = head
            self.answers["chain_getHeader", (head,)] = {"number": hex(n)}
            with mock.patch.dict(self.answers, {("chain_getFinalizedHead", ()): head}):
                start = capture(ENDPOINT)
            self.assertEqual(start, {"height": str(n), "blockHash": digest_at})
            args = (ENDPOINT, self.pair, Path(__file__), Path(__file__))
            self.assertEqual(VERIFY(*args, start=start), self.pair)
            self.assertEqual(json.loads(self.run.call_args.kwargs["input"]), self.pair)
            self.run.reset_mock()
            with mock.patch.dict(self.answers, {("chain_getBlockHash", (n,)): "0x" + digest(777)}):
                with self.assertRaisesRegex(RuntimeError, "node check failed"):
                    VERIFY(*args, start=start)
            self.run.assert_not_called()

    def test_capture_rejects_wrong_ledger_or_ambiguous_tip_without_diagnostics(self):
        capture = CHECK["capture_start"]
        with self.assertRaisesRegex(RuntimeError, "start check failed"):
            capture(ENDPOINT + "/other")
        self.rpc.assert_not_called()
        for changed in [
            {("chain_getBlockHash", (0,)): "0x" + digest(1)},
            {("chain_getFinalizedHead", ()): SENTINEL},
            {("chain_getBlockHash", (10,)): "0x" + digest(9)},
            {("chain_getHeader", ("0x" + digest(10),)): {"number": "0x0"}},
            {("chain_getHeader", ("0x" + digest(10),)): {"number": False}},
            {("chain_getFinalizedHead", ()): "0x" + CHECK["GENESIS"],
             ("chain_getHeader", ("0x" + CHECK["GENESIS"],)): {"number": "0xa"},
             ("chain_getBlockHash", (10,)): "0x" + CHECK["GENESIS"]},
        ]:
            with mock.patch.dict(self.answers, changed):
                with self.assertRaisesRegex(RuntimeError, "^ScalarWitness finality start check failed$"):
                    capture(ENDPOINT)
        self.run.assert_not_called()

    def test_preexisting_deployment_rejected_before_auditor(self):
        for n in (5, 6, 10):
            with self.assertRaisesRegex(RuntimeError, "node check failed"):
                VERIFY(ENDPOINT, self.pair, Path(__file__), Path(__file__),
                       start={"height": str(n), "blockHash": digest(n)})
        self.run.assert_not_called()

    def test_success_and_public_only_stdin(self):
        self.assertEqual(self.verify(), self.pair)
        args, opts = self.run.call_args
        self.assertEqual(args[0][1], ENDPOINT)
        self.assertEqual(opts["env"], {})
        self.assertEqual(json.loads(opts["input"]), self.pair)
        self.assertEqual(opts["stderr"], subprocess.DEVNULL)
        self.assertEqual(self.rpc.call_count, len(self.answers))

    def test_inclusion_at_finalized_head(self):
        for row in self.pair.values():
            row.update(finalizedHeight=row["height"], finalizedHash=row["blockHash"])
        self.run.return_value.stdout = json.dumps(self.pair).encode()
        self.assertEqual(self.verify(), self.pair)

    def test_node_mismatches_prevent_audit(self):
        for key in self.answers:
            method, _ = key
            wrong = {"chain_getBlock": {"block": {"header": {"number": "0x9"}, "extrinsics": []}},
                     "chain_getHeader": {"number": "0x7"},
                     "midnight_contractState": "ab" * 1482}.get(method, "0x" + digest(77))
            with self.subTest(key=key), mock.patch.dict(self.answers, {key: wrong}):
                with self.assertRaisesRegex(RuntimeError, "node check failed"):
                    self.verify()
        self.run.assert_not_called()

    def test_extrinsic_must_match_once_at_exact_index(self):
        key = ("chain_getBlock", ("0x" + digest(8),))
        tx = extrinsic(8).hex()
        for values in ([tx, "1234"], [tx, tx], ["1234", "11"], ["1234", "zz"]):
            self.answers[key]["block"]["extrinsics"] = values
            with self.assertRaisesRegex(RuntimeError, "node check failed"):
                self.verify()
        self.run.assert_not_called()

    def test_reject_wrong_target_and_material(self):
        with self.assertRaisesRegex(RuntimeError, "input check failed"):
            VERIFY(ENDPOINT + "/extra", self.pair, Path(__file__), Path(__file__))
        with mock.patch.dict(VERIFY.__globals__, {"SRS": digest(0)}):
            with self.assertRaisesRegex(RuntimeError, "parameters check failed"):
                self.verify()
        self.run.assert_not_called()

    def test_auditor_mismatch_and_diagnostics(self):
        altered = copy.deepcopy(self.pair)
        altered["call"]["transactionId"] = digest(78)
        for output in [json.dumps(altered), json.dumps({**self.pair, "wallet": SENTINEL}), SENTINEL]:
            self.run.return_value.stdout = output.encode()
            with self.assertRaisesRegex(RuntimeError, "^ScalarWitness finality auditor check failed$"):
                self.verify()
        for error in (subprocess.CalledProcessError(1, [SENTINEL], stderr=SENTINEL),
                      subprocess.TimeoutExpired([SENTINEL], 1)):
            self.run.side_effect = error
            with self.assertRaisesRegex(RuntimeError, "^ScalarWitness finality auditor check failed$"):
                self.verify()

    def test_continuation_rechecks_three_receipts_before_the_audit(self):
        self.prepare_continuation()
        self.assertEqual(self.verify_continuation(), self.report)
        self.assertEqual(json.loads(self.run.call_args.kwargs["input"]), self.report)
        self.assertEqual(self.run.call_args.kwargs["env"], {})
        self.run.reset_mock()
        for role, row in self.report.items():
            n = int(row["height"])
            wrong_state = self.states["Call" if role == "deployment" else "Deploy"].hex()
            changed = {
                ("chain_getBlockHash", (n,)): None,
                ("chain_getBlockHash", (int(row["finalizedHeight"]),)): None,
                ("midnight_contractState", (row["contractAddress"], "0x" + row["blockHash"])): wrong_state,
                ("midnight_contractState", (row["contractAddress"], "0x" + row["finalizedHash"])): wrong_state,
                ("chain_getBlock", ("0x" + row["blockHash"],)): None,
            }
            for key, value in changed.items():
                with self.subTest(role=role, key=key), mock.patch.dict(self.answers, {key: value}):
                    with self.assertRaisesRegex(RuntimeError, "node check failed"):
                        self.verify_continuation()
        self.run.assert_not_called()

    def test_continuation_requires_the_canonical_parent_with_total_14(self):
        self.prepare_continuation()
        second = self.report["secondCall"]
        key = ("chain_getBlock", ("0x" + second["blockHash"],))
        block = copy.deepcopy(self.answers[key])
        block["block"]["header"]["parentHash"] = "0x" + digest(9)
        for changed in [
            {key: block},
            {("chain_getBlockHash", (10,)): "0x" + digest(9)},
            {("midnight_contractState", (second["contractAddress"], "0x" + digest(10))): self.states["Deploy"].hex()},
        ]:
            with self.subTest(changed=list(changed)), mock.patch.dict(self.answers, changed):
                with self.assertRaisesRegex(RuntimeError, "node check failed"):
                    self.verify_continuation()
        self.run.assert_not_called()

    def test_continuation_rejects_unfinalized_second_receipt_and_invalid_start(self):
        self.prepare_continuation()
        head = "0x" + digest(11)
        with mock.patch.dict(self.answers, {
            ("chain_getFinalizedHead", ()): head,
            ("chain_getHeader", (head,)): {"number": "0xb"},
        }):
            with self.assertRaisesRegex(RuntimeError, "node check failed"):
                self.verify_continuation()
        for start in (None, {"height": "4", "blockHash": digest(42)}, self.report["deployment"]):
            self.start = start
            with self.subTest(start=start), self.assertRaisesRegex(RuntimeError, "node check failed"):
                self.verify_continuation()
        self.run.assert_not_called()

    def test_continuation_requires_the_full_exact_auditor_response(self):
        self.prepare_continuation()
        altered = copy.deepcopy(self.report)
        altered["secondCall"]["transactionId"] = digest(75)
        wire = json.dumps(self.report)
        for output in (json.dumps(sample()), json.dumps(altered),
                       wire.replace('"secondCall":', '"secondCall":null,"secondCall":', 1),
                       wire + " " * CHECK["MAX_REPORT"]):
            self.run.return_value.stdout = output.encode()
            with self.assertRaisesRegex(RuntimeError, "^ScalarWitness finality auditor check failed$"):
                self.verify_continuation()


if __name__ == "__main__":
    unittest.main()
