"""Faults in usual-network records. These examples are only inputs to the Python checks."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
TRACE = runpy.run_path(str(ROOT / "scripts/proofs/usual-trace.py"))
sha = TRACE["sha"]
START = 1_900_000_000
DEADLINE = START + 1200


def extrinsic(payload):
    return TRACE["compact"](3 + len(payload)) + bytes([4, 1, 0]) + payload


def block(height):
    root = "0x" + sha(str(height).encode())
    header = {"parentHash": root, "number": hex(height), "stateRoot": root, "extrinsicsRoot": root,
              "digest": {"logs": []}}
    time = START + 6 * (height - 2)
    return {"header": header, "time": time, "hash": TRACE["header_hash"](header),
            "millis": 1000 * time, "timestamp": extrinsic(TRACE["compact"](1000 * time)).hex()}


def capture():
    rows = []
    lanes = {}
    height = 4
    for step in TRACE["plan"](DEADLINE):
        name, lane = step["id"], step["lane"]
        identity = name.encode()
        address = sha(lane.encode())
        tx = b"midnight:transaction[v13]" + identity
        xt = extrinsic(TRACE["compact"](len(tx)) + tx)
        sealed = dict(transaction=tx.hex(), extrinsic=xt.hex(), sha256=sha(tx), address=address,
                      id=sha(tx), intent=sha(identity + b"intent"),
                      ctime=block(height)["time"], ttl=block(height)["time"] + 3600)
        balance = name == "P.balanceOf"
        host = dict(type="UInt32" if balance else "unit", alignment=["Field"] if balance else [],
                    atoms=["6b02"] if balance else [], inputWords=[], commitment="7",
                    outputWords=["619"] if balance else []) if step["entry"] else None
        state = step["state"]
        for value in state.values():
            if isinstance(value, list):
                value.sort(key=lambda pair: json.dumps(pair[0], separators=(",", ":")))
        raw = b"midnight:contract-state[v9]:" + json.dumps(state).encode()
        row = dict(id=name, state=state, stateSha256=sha(raw), proof=block(height),
                   ready=block(height+2), sealed=sealed, host=host, parameters="00")
        height += 2
        if name == "R.delay":
            height = 206
        row.update(submitted=block(height), finalized=block(height+4))
        if name in TRACE["REFUSED"]:
            error = dict(code=1010, message="Invalid Transaction", data="Custom error: 104")
            if name == "R.replay":
                row["sealed"] = deepcopy(lanes[lane]["sealed"])
                error = dict(code=1012, message="Transaction is temporarily banned")
            row["refusal"] = dict(before=block(height-2), through=block(height+2)["time"],
                                  error=error,
                                  cause="ReadMismatch" if name == "R.delay" else "ReplayProtectionViolation")
        else:
            receipt = dict(chain=TRACE["IDENTITY"], transactionId=sealed["id"], intentId=sealed["intent"],
                           contractAddress=address, blockHash=block(height+2)["hash"], height=height+2,
                           finalizedHeight=height+4, finalizedHash=block(height+4)["hash"],
                           contractState=list(raw), extrinsicHash=hashlib.blake2b(xt, digest_size=32).hexdigest(),
                           extrinsicIndex=2, event="Call" if step["entry"] else "Deploy")
            row.update(receipt=receipt, inclusion=block(height+2), event=None)
            if name == "P.pause":
                item = b"midnight:impact-versioned-log-item[v1]:fixture"
                row["event"] = dict(raw=item.hex(), sha256=sha(item), address=address, entry="pause",
                                    version=1, tag=8, payload="")
        lanes[lane] = row
        rows.append(row)
        height += 6
    return dict(start=block(2), deadline=DEADLINE, rows=rows)


class UsualTrace(unittest.TestCase):
    def setUp(self):
        self.data = capture()
        self.rows = {row["id"]: row for row in self.data["rows"]}
        TRACE["check_rows"](self.data)

    def reject(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            TRACE["check_rows"](self.data)

    def test_states_and_entries(self):
        self.assertEqual(len(self.data["rows"]), 21)
        self.assertEqual(len({(s["contract"], s["entry"]) for s in TRACE["plan"](DEADLINE)
                              if s["entry"]}), 11)
        votes = self.rows["B.tally"]["state"]["votes"]
        self.assertEqual(len(votes), 2)
        self.assertEqual([bytes(x["values"]).hex()[:8] for x, _ in votes], ["c60ee4ab", "630fde3a"])
        self.assertEqual(self.rows["M.transfer"]["state"]["supply"], "521")
        self.assertEqual(self.rows["V.withdraw"]["state"]["total"], "144")

    def client_reports(self):
        reports = {}
        for step in TRACE["plan"](DEADLINE):
            name, contract = step["id"], step["contract"]
            if contract == "Pausable" or name.startswith("R."):
                continue
            row = self.rows[name]
            receipt = row["receipt"]
            entry = step["entry"] or {"Ballot": "tally", "Escrow": "refund", "Mine": "mint",
                                      "Token": "debit", "Vault": "deposit"}[contract]
            reports[name] = dict(contract=contract, entry=step["entry"], address=receipt["contractAddress"],
                                 clientSha256=TRACE["CLIENTS"][f"{contract}.{entry}"],
                                 stateSha256=row["stateSha256"], finalizedHash=receipt["finalizedHash"],
                                 maps={k: v for k, v in row["state"].items() if isinstance(v, list)})
        self.assertEqual(len(reports), 16)
        reports["M.mint"]["owner"] = dict(balance="521", missing=True, invalid="invalid_value",
                                           refusal=dict(code="contract_refused", message="not the owner"))
        return reports

    def test_owner_example(self):
        reports = self.client_reports()
        check = TRACE["check_clients"]
        check(self.data, reports)
        owner = reports["M.mint"].pop("owner")
        with self.assertRaisesRegex(ValueError, "M.mint"):
            check(self.data, reports)
        for field, value in (("balance", "0"), ("missing", 0), ("invalid", "uncertain"),
                             ("refusal", {"code": "uncertain"}),
                             ("refusal", {"code": "contract_refused", "message": "supply overflow"})):
            with self.subTest(field=field, value=value), self.assertRaisesRegex(ValueError, "M.mint"):
                reports["M.mint"]["owner"] = owner | {field: value}
                check(self.data, reports)

    def test_client_record(self):
        reports = self.client_reports()
        self.data["clients"] = reports
        TRACE["check_rows"](self.data, client=True)
        for field, value in (("maps", {"balances": [["17", "845"]]}), ("address", "a"*64),
                             ("entry", "mint"), ("stateSha256", "b"*64), ("finalizedHash", None),
                             ("clientSha256", "c"*64)):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "T.debit"):
                changed = reports | {"T.debit": reports["T.debit"] | {field: value}}
                TRACE["check_rows"](self.data | {"clients": changed}, client=True)
        debit = self.rows["T.debit"]
        with self.assertRaisesRegex(ValueError, "invalid receipt"):
            debit["receipt"]["finalizedHeight"] = debit["receipt"]["height"] - 1
            TRACE["check_rows"](self.data, client=True)
        debit["receipt"]["finalizedHeight"] = int(debit["finalized"]["header"]["number"], 16)
        for name in ("V", "V.deposit", "V.withdraw"):
            del reports[name]
        with self.assertRaisesRegex(ValueError, "missing"):
            TRACE["check_rows"](self.data, client=True)

    def test_wrong_state(self):
        self.rows["T.debit"]["state"] = self.rows["T"]["state"]
        self.reject("T.debit state")

    def test_missing_vote(self):
        self.data["rows"].remove(self.rows["B.voteB"])
        self.reject("call count")

    def test_accepted_refusal(self):
        self.rows["R.delay"]["receipt"] = self.rows["ER.release"]["receipt"]
        self.reject("refusal accepted")

    def test_wrong_type_same_atoms(self):
        self.rows["P.balanceOf"]["host"]["type"] = "UInt64"
        self.reject("host return")

    def test_wrong_alignment_same_atoms(self):
        self.rows["P.balanceOf"]["host"]["alignment"] = ["Bytes<4>"]
        self.reject("host return")

    def test_wrong_words(self):
        self.rows["P.balanceOf"]["host"]["outputWords"] = ["618"]
        self.reject("host return")

    def test_missing_event(self):
        self.rows["P.pause"]["event"] = None
        self.reject("missing Paused")

    def test_bad_raw_event_even_rehashed(self):
        self.rows["P.pause"]["event"].update(raw="00", sha256=sha(bytes(1)))
        self.reject("wrong Paused")

    def test_transplanted_event(self):
        self.rows["P.pause"]["event"]["address"] = self.rows["B"]["sealed"]["address"]
        self.reject("wrong Paused")

    def test_replaced_transaction(self):
        self.rows["T.debit"]["sealed"]["transaction"] = self.rows["T"]["sealed"]["transaction"]
        self.reject("transaction bytes")

    def test_replaced_raw_state(self):
        self.rows["T.debit"]["receipt"]["contractState"] = self.rows["T"]["receipt"]["contractState"]
        self.reject("state bytes")

    def test_replay_after_pool_ban(self):
        refusal = self.rows["R.replay"]["refusal"]
        invalid = dict(code=1010, message="Invalid Transaction")
        existing = invalid | {"data": "Custom error: 244"}
        refusal["error"] = existing
        TRACE["check_rows"](self.data)
        banned = dict(code=1012, message="Transaction is temporarily banned")
        for error in (invalid, invalid | {"data": "Custom error: 104"},
                      banned | {"data": "Custom error: 244"}, banned | {"data": None},
                      banned | {"message": "Transaction is not banned"}, banned | {"code": 1013},
                      existing | {"code": 1011}):
            with self.subTest(error=error):
                refusal["error"] = error
                self.reject("node refusal")

    def test_timeout(self):
        self.rows["R.replay"]["refusal"]["error"]["data"] = "timeout"
        self.reject("node refusal")

    def test_unrelated_pool_error(self):
        self.rows["R.replay"]["refusal"]["error"] = dict(
            code=1010, message="Invalid Transaction", data="Custom error: 255")
        self.reject("node refusal")

    def test_replayed_other_bytes(self):
        self.rows["R.replay"]["sealed"]["intent"] = "a" * 64
        self.reject("another mint")

    def test_short_lifetime(self):
        row = self.rows["R.delay"]
        row["sealed"]["ttl"] = row["submitted"]["time"]
        self.reject("transaction lifetime")

    def test_no_time_diagnosis(self):
        self.rows["R.delay"]["refusal"]["cause"] = "104"
        self.reject("deadline refusal")

    def test_early_release_submission(self):
        self.rows["R.delay"]["refusal"]["before"] = block(200)
        self.reject("early delayed release")

    def test_rpc_timestamp(self):
        stamp = self.data["start"]
        stamp["timestamp"] = "0x" + stamp["timestamp"]
        TRACE["check_rows"](self.data)
        stamp["timestamp"] = stamp["timestamp"][:-2]
        self.reject("extrinsic bytes")

    def test_block_spacing(self):
        row = self.rows["B.voteA"]
        row["inclusion"]["time"] = row["submitted"]["time"] + 1
        millis = 1000 * row["inclusion"]["time"]
        row["inclusion"].update(millis=millis, timestamp=extrinsic(TRACE["compact"](millis)).hex())
        self.reject("block spacing")

    def test_bad_header(self):
        self.rows["T"]["inclusion"]["header"]["stateRoot"] = "0x" + "0"*64
        self.reject("block hash")

    def test_other_commit(self):
        pins = TRACE["pins"]()
        record = pins | dict(commit="0"*40, capture=self.data, captureSha256="")
        with self.assertRaisesRegex(ValueError, "wrong commit"):
            TRACE["check"](record, pins)

    def test_the_ledger_comparison_refuses_another_commit_before_it_starts(self):
        program = runpy.run_path(str(ROOT / "scripts/proofs/compare-usual-ledger.py"))
        pins = TRACE["pins"]()
        checksum = sha(json.dumps(self.data, sort_keys=True, separators=(",", ":")).encode())
        with TemporaryDirectory() as name:
            path = Path(name) / "usual-live.json"
            for commit, reason in (("0" * 40, "wrong commit"), (pins["commit"], "expected native capture")):
                record = pins | dict(commit=commit, capture=self.data, captureSha256=checksum)
                path.write_text(json.dumps(record))
                with (self.subTest(commit=commit), mock.patch.object(sys, "argv", ["compare", str(path)]),
                      mock.patch.object(subprocess, "run", side_effect=AssertionError("started")),
                      mock.patch.dict(program["TRACE"], pins=lambda: pins),
                      self.assertRaisesRegex(SystemExit, f"usual ledger comparison: {reason}")):
                    program["main"]()

    def test_the_suite_ends_with_the_comparison_with_compact(self):
        checks = runpy.run_path(str(ROOT / "scripts/long-checks.py"))
        commands, link = checks["SUITES"]["usual-network"], checks["RESULT_LINK"]
        self.assertIn("python3 -B scripts/compact_tools.py --install", commands[:-2])
        self.assertEqual(commands[-2:], [
            f"python3 -B scripts/proofs/replay-usual-localnet.py --output {link}/usual-live.json",
            f"python3 -B scripts/proofs/compare-usual-ledger.py {link}/usual-live.json"])

    def test_no_synthetic_switch(self):
        pins = TRACE["pins"]()
        data = json.dumps(self.data, sort_keys=True, separators=(",", ":")).encode()
        record = pins | dict(capture=self.data, captureSha256=sha(data), synthetic=True)
        for value in (True, False):
            record["synthetic"] = value
            with self.assertRaisesRegex(ValueError, "wrong live record"):
                TRACE["check"](record, pins)
        del record["synthetic"]
        with self.assertRaisesRegex(ValueError, "expected native capture"):
            TRACE["check"](record, pins)


if __name__ == "__main__":
    unittest.main()
