"""Offline checks for the fresh SDK receipt controller. No wallet or node required."""
import copy
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-scalar-finality.py"))
VERIFY = CHECK["verify"]
ENDPOINT = CHECK["ENDPOINT"]
SENTINEL = "PRIVATE-FINALITY-SENTINEL"


def refusal(reason):
    return f"^invalid ScalarWitness finality evidence: {reason}$"


def digest(n):
    return f"{n:064x}"

def failure(stage, reason):
    return f"^ScalarWitness finality {stage} check failed: {reason}$"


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


class RunBinding(unittest.TestCase):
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

    def test_transaction_and_extrinsic_ids_are_unique_across_all_eight_receipts(self):
        slots = [(scenario, host, role) for scenario, hosts in self.pairs.items()
                 for host, pair in hosts.items() for role in pair]
        for key in ("transactionId", "extrinsicHash"):
            for i, (scenario, host, role) in enumerate(slots):
                for other, worker, event in slots[:i]:
                    bad = copy.deepcopy(self.pairs)
                    bad[scenario][host][role][key] = bad[other][worker][event][key]
                    with self.subTest(field=key, first=slots[i], second=(other, worker, event)):
                        if (scenario, host) == (other, worker):
                            reason = "reused transaction" if key == "transactionId" else "reused extrinsic"
                        else:
                            reason = "corpus transactions" if key == "transactionId" else "corpus extrinsics"
                        with self.assertRaisesRegex(
                            ValueError, refusal(reason)
                        ):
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
                with (
                    self.subTest(path=path, action=action),
                    self.assertRaisesRegex(ValueError, refusal(("receipt scenarios", "receipt hosts", "pair fields")[len(path)])),
                ):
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
                        reason = {"event": "receipt event", "contractStateSha256": "state digest",
                                  "contractAddress": "call address"}.get(key, "receipt fields")
                        with (
                            self.subTest(slot=(scenario, host, role), field=key),
                            self.assertRaisesRegex(
                                ValueError, refusal(reason)
                            ),
                        ):
                            CHECK["validate_corpus"](bad, self.heads)

    def test_inclusion_and_observed_heights_bind_each_worker(self):
        for scenario, hosts in self.heads.items():
            for host, heights in hosts.items():
                for index in (0, 2):
                    for value in (int(heights[index]), "0" + heights[index], True, None, "42"):
                        bad = copy.deepcopy(self.heads)
                        bad[scenario][host][index] = value
                        with (
                            self.subTest(slot=(scenario, host, index), value=value),
                            self.assertRaisesRegex(
                                ValueError, refusal("inclusion height" if index == 0 else "observed height")
                            ),
                        ):
                            CHECK["validate_corpus"](self.pairs, bad)
            swapped = copy.deepcopy(self.pairs)
            swapped[scenario] = {"node": swapped[scenario]["browser"], "browser": swapped[scenario]["node"]}
            with self.assertRaisesRegex(ValueError, refusal("inclusion height")):
                CHECK["validate_corpus"](swapped, self.heads)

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
                    field, value = next(iter(change.items()))
                    if field == "height":
                        reason = ("start genesis" if value == "0" else
                                  "deployment before or at start" if value in (pair["deployment"]["height"], pair["call"]["height"])
                                  else "height")
                    elif field == "blockHash":
                        reason = ("start genesis" if value == CHECK["GENESIS"] else
                                  "start block reused" if value in (pair["deployment"]["blockHash"], pair["call"]["finalizedHash"])
                                  else "start hash")
                    else:
                        reason = "start fields"
                    with (
                        self.subTest(scenario=scenario, host=host, change=change),
                        self.assertRaisesRegex(
                            ValueError, refusal(reason)
                        ),
                    ):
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
                with self.assertRaisesRegex(ValueError, refusal(("observation scenarios", "observation hosts", "start fields")[len(path)])):
                    fresh(self.pairs, self.heads, bad)
        swapped = copy.deepcopy(starts)
        swapped["normal"]["node"] = starts["dropped"]["browser"]
        with self.assertRaisesRegex(ValueError, refusal("deployment before or at start")):
            fresh(self.pairs, self.heads, swapped)
        for scenario, ack in [("normal", None), ("normal", "8"), ("dropped", "19")]:
            bad = copy.deepcopy(self.heads)
            bad[scenario]["node"][1] = ack
            reason = ("dropped acknowledgement" if scenario == "dropped" else
                      "height" if ack is None else "acknowledgement order")
            with self.assertRaisesRegex(ValueError, refusal(reason)):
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
            reason = {
                "height": "height", "finalizedHeight": "finalized block order" if bad == "7" else "height",
                "finalizedHash": "finalized block hash", "blockHash": "reused block", "event": "receipt event",
                "transactionId": "receipt digest encoding" if bad == "A"*64 else "reused transaction",
                "contractAddress": "call address", "contractStateSha256": "state digest",
                "extrinsicIndex": "extrinsic index", "extrinsicHash": "reused extrinsic",
            }.get(field, "receipt fields")
            with (
                self.subTest(field=field),
                self.assertRaisesRegex(ValueError, refusal(reason)),
            ):
                CHECK["validate"]({**pair, "call": {**pair["call"], field: bad}})
        for bad in ({"call": pair["call"]}, {**pair, "private": SENTINEL},
                    {**pair, "deployment": {**pair["deployment"], "finalizedHeight": "8",
                                           "finalizedHash": digest(8)}}):
            with self.assertRaisesRegex(ValueError, refusal("call order" if "deployment" in bad and "private" not in bad else "pair fields")):
                CHECK["validate"](bad)

    def test_duplicate_keys_and_sizes(self):
        wire = json.dumps(sample()).encode()
        for bad, text in (
            (
                wire.replace(b'"height":', b'"height":"1","height":', 1),
                "duplicate field",
            ),
            (wire + b" " * CHECK["MAX_REPORT"], "report size"),
            (b"\xff", "report UTF-8"),
            (b"{", "report JSON"),
        ):
            with self.assertRaisesRegex(ValueError, refusal(text)):
                CHECK["parse"](bad)

    def test_continuation_requires_all_three_public_receipts(self):
        report = continuation()
        validate = CHECK["validate_continuation"]
        self.assertEqual(validate(report), report)
        with self.assertRaisesRegex(ValueError, refusal("pair fields")):
            CHECK["validate"](report)
        for bad in (sample(), {**report, "wallet": SENTINEL}, {**report, "secondCall": None}):
            with (
                self.subTest(bad=bad),
                self.assertRaisesRegex(ValueError, refusal("receipt fields" if bad.get("secondCall", True) is None else "continuation fields")),
            ):
                validate(bad)
        for role in report:
            bad = copy.deepcopy(report)
            bad[role]["contractState"] = SENTINEL
            with (
                self.subTest(role=role),
                self.assertRaisesRegex(ValueError, refusal("receipt fields")),
            ):
                validate(bad)
        for role, state in (("call", CHECK["SECOND_CALL_STATE"]), ("secondCall", CHECK["STATES"]["Call"])):
            bad = copy.deepcopy(report)
            bad[role]["contractStateSha256"] = state
            with (
                self.subTest(role=role),
                self.assertRaisesRegex(ValueError, refusal("state digest")),
            ):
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
            reason = {"transactionId": "reused transaction", "extrinsicHash": "reused extrinsic",
                      "blockHash": "reused block", "finalizedHash": "reused block",
                      "contractAddress": "second call address", "event": "receipt event",
                      "height": "height" if value == "011" else "second call order",
                      "finalizedHeight": "finalized block order", "extrinsicIndex": "extrinsic index",
                      "proof": "receipt fields"}[field]
            with (
                self.subTest(field=field, value=value),
                self.assertRaisesRegex(ValueError, refusal(reason)),
            ):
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
                reason = ("RPC fields" if "error" in changed else "RPC version" if "jsonrpc" in changed
                          else "RPC id type" if changed["id"] is True else "RPC id")
                with self.assertRaisesRegex(ValueError, refusal(reason)):
                    CHECK["rpc"]("chain_getFinalizedHead", [])
            reply.status = 307
            reply.read.return_value = json.dumps(envelope).encode()
            with self.assertRaisesRegex(ValueError, refusal("RPC status")):
                CHECK["rpc"]("chain_getFinalizedHead", [])


class LiveBoundary(unittest.TestCase):
    def setUp(self):
        states = ROOT / "tests/fixtures/scalar-witness"
        self.states = {event: (states / name).read_bytes()
                       for event, name in (("Deploy", "deployment.bin"), ("Call", "call.bin"))}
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
        self.bind_receipt(second, (ROOT / "tests/fixtures/scalar-witness/second-call.bin").read_bytes())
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
                with self.assertRaisesRegex(RuntimeError, failure("node", "ledger genesis" if n == 0 else "canonical start")):
                    VERIFY(*args, start=start)
            self.run.assert_not_called()

    def test_capture_rejects_wrong_ledger_or_ambiguous_tip_without_diagnostics(self):
        capture = CHECK["capture_start"]
        with self.assertRaisesRegex(RuntimeError, failure("start", "start endpoint")):
            capture(ENDPOINT + "/other")
        self.rpc.assert_not_called()
        for changed, reason in zip([
            {("chain_getBlockHash", (0,)): "0x" + digest(1)},
            {("chain_getFinalizedHead", ()): SENTINEL},
            {("chain_getBlockHash", (10,)): "0x" + digest(9)},
            {("chain_getHeader", ("0x" + digest(10),)): {"number": "0x0"}},
            {("chain_getHeader", ("0x" + digest(10),)): {"number": False}},
            {("chain_getFinalizedHead", ()): "0x" + CHECK["GENESIS"],
             ("chain_getHeader", ("0x" + CHECK["GENESIS"],)): {"number": "0xa"},
             ("chain_getBlockHash", (10,)): "0x" + CHECK["GENESIS"]},
        ], ["ledger genesis", "head hash", "canonical head", "canonical head", "header height", "head genesis"], strict=True):
            with mock.patch.dict(self.answers, changed):
                with self.assertRaisesRegex(RuntimeError, failure("start", reason)):
                    capture(ENDPOINT)
        self.run.assert_not_called()

    def test_preexisting_deployment_rejected_before_auditor(self):
        for n in (5, 6, 10):
            with self.assertRaisesRegex(RuntimeError, failure("node", "deployment before or at start")):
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
                     "chain_getHeader": {"number": "0x5"}, "chain_getFinalizedHead": SENTINEL,
                     "midnight_contractState": "ab" * CHECK["STATE_BYTES"]}.get(method, "0x" + digest(77))
            with self.subTest(key=key), mock.patch.dict(self.answers, {key: wrong}):
                reason = {"chain_getBlock": "included header", "midnight_contractState": "node state digest",
                          "chain_getBlockHash": "ledger genesis" if key[1] == (0,) else
                          "canonical head" if key[1] == (10,) else "canonical receipt block",
                          "chain_getHeader": "canonical head", "chain_getFinalizedHead": "head hash"}[method]
                with self.assertRaisesRegex(RuntimeError, failure("node", reason)):
                    self.verify()
        self.run.assert_not_called()

    def test_extrinsic_must_match_once_at_exact_index(self):
        key = ("chain_getBlock", ("0x" + digest(8),))
        tx = extrinsic(8).hex()
        for values in ([tx, "1234"], [tx, tx], ["1234", "11"], ["1234", "zz"]):
            self.answers[key]["block"]["extrinsics"] = values
            with self.assertRaisesRegex(RuntimeError, failure("node", "binary encoding" if "zz" in values else "extrinsic match")):
                self.verify()
        self.run.assert_not_called()

    def test_reject_wrong_target_and_material(self):
        with self.assertRaisesRegex(RuntimeError, failure("input", "audit endpoint")):
            VERIFY(ENDPOINT + "/extra", self.pair, Path(__file__), Path(__file__))
        with mock.patch.dict(VERIFY.__globals__, {"SRS": digest(0)}):
            with self.assertRaisesRegex(RuntimeError, failure("parameters", "parameter digest")):
                self.verify()
        self.run.assert_not_called()

    def test_auditor_mismatch_and_diagnostics(self):
        altered = copy.deepcopy(self.pair)
        altered["call"]["transactionId"] = digest(78)
        for output, reason in zip([json.dumps(altered), json.dumps({**self.pair, "wallet": SENTINEL}), SENTINEL],
                                  ["auditor response", "pair fields", "report JSON"], strict=True):
            self.run.return_value.stdout = output.encode()
            with self.assertRaisesRegex(RuntimeError, failure("auditor", reason)):
                self.verify()
        for error in (subprocess.CalledProcessError(1, [SENTINEL], stderr=SENTINEL),
                      subprocess.TimeoutExpired([SENTINEL], 1)):
            self.run.side_effect = error
            with self.assertRaisesRegex(RuntimeError, failure("auditor", "timeout" if isinstance(error, subprocess.TimeoutExpired) else "exit status")):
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
                    reason = {"chain_getBlockHash": "canonical receipt block", "chain_getBlock": "block response",
                              "midnight_contractState": "node state digest"}[key[0]]
                    with self.assertRaisesRegex(RuntimeError, failure("node", reason)):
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
                with self.assertRaisesRegex(RuntimeError, failure("node", "node state digest" if next(iter(changed))[0] == "midnight_contractState" else "canonical parent")):
                    self.verify_continuation()
        self.run.assert_not_called()

    def test_continuation_rejects_unfinalized_second_receipt_and_invalid_start(self):
        self.prepare_continuation()
        head = "0x" + digest(11)
        with mock.patch.dict(self.answers, {
            ("chain_getFinalizedHead", ()): head,
            ("chain_getHeader", (head,)): {"number": "0xb"},
        }):
            with self.assertRaisesRegex(RuntimeError, failure("node", "unfinalized receipt")):
                self.verify_continuation()
        for start in (None, {"height": "4", "blockHash": digest(42)}, self.report["deployment"]):
            self.start = start
            reason = "missing start" if start is None else "canonical start" if "height" in start and "event" not in start else "start fields"
            with self.subTest(start=start), self.assertRaisesRegex(RuntimeError, failure("node", reason)):
                self.verify_continuation()
        self.run.assert_not_called()

    def test_continuation_requires_the_full_exact_auditor_response(self):
        self.prepare_continuation()
        altered = copy.deepcopy(self.report)
        altered["secondCall"]["transactionId"] = digest(75)
        wire = json.dumps(self.report)
        for output, reason in zip((json.dumps(sample()), json.dumps(altered),
                       wire.replace('"secondCall":', '"secondCall":null,"secondCall":', 1),
                       wire + " " * CHECK["MAX_REPORT"]),
                                  ["continuation fields", "auditor response", "duplicate field", "report size"], strict=True):
            self.run.return_value.stdout = output.encode()
            with self.assertRaisesRegex(RuntimeError, failure("auditor", reason)):
                self.verify_continuation()


if __name__ == "__main__":
    unittest.main()
