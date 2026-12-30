"""Offline checks for the retained ticket pair receipt."""
import copy
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / "scripts/proofs/replay-ticket-pair.py"))
RAW = REPLAY["RECORD"].read_bytes()
ORIGINAL = json.loads(RAW)
SETTLED = ("sale", "uncertifiedPair", "calleeAlone")


def changed(digest):
    return ("0" if digest[0] != "0" else "1") + digest[1:]


class TicketPairTests(unittest.TestCase):
    def setUp(self):
        self.report = copy.deepcopy(ORIGINAL)

    def test_live_summary_binds_the_fresh_record_and_audits(self):
        summary = {"liveLedgerRun": True, "recordSha256": REPLAY["digest"](REPLAY["RECORD"]),
                   "auditedSteps": 10, "alteredRecordsRefused": 5, **REPLAY["validate"](self.report)}
        check = REPLAY["check_live_summary"]
        check(REPLAY["RECORD"], summary)
        for key, value in (("liveLedgerRun", False), ("liveLedgerRun", 1), ("recordSha256", "0" * 64),
                           ("auditedSteps", 9), ("alteredRecordsRefused", 4), ("steps", 16), ("saleHeight", -1)):
            with self.subTest(key=key, value=value), self.assertRaisesRegex(ValueError, "live summary"):
                check(REPLAY["RECORD"], summary | {key: value})

    def test_only_verified_live_stdout_reaches_copy_and_pin(self):
        driver = (ROOT / "scripts/evidence-steps.sh").read_text()
        capture = driver[driver.index("capture() {"):driver.index("publish() {")]
        step = driver.split("  R9d-Ticket-pair)\n", 1)[1].split(" ;;", 1)[0]
        command = """set -eo pipefail
work=$2
P=scripts/proofs
proof() {
    if [[ $2 == --live ]]; then
        cat "$work/stdout"
        return "$status"
    fi
    echo "$2" >> "$work/actions"
}
record_pins() { echo "$*" >> "$work/actions"; }
status=$3
""" + capture + step
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            fresh = work / "ticket.json"
            fresh.write_bytes(RAW + b"\n")
            dest, actions = work / "published", work / "actions"
            summary = {"liveLedgerRun": True, "recordSha256": REPLAY["digest"](fresh),
                       "auditedSteps": 10, "alteredRecordsRefused": 5, **REPLAY["validate"](self.report)}

            def deliver(raw, status=0):
                (work / "stdout").write_text(raw)
                return subprocess.run(["bash", "-c", command, "ticket", dest, work, str(status)],
                                      cwd=ROOT, capture_output=True, text=True)

            valid = json.dumps(summary)
            faults = [("failed producer", valid, 7), ("extra", json.dumps(summary | {"extra": 1}), 0),
                      ("integer true", json.dumps(summary | {"liveLedgerRun": 1}), 0),
                      ("old receipt", json.dumps(summary | {"recordSha256": REPLAY["digest"](REPLAY["RECORD"])}), 0)]
            for key in summary:
                faults.extend([(key + " missing", json.dumps({k: v for k, v in summary.items() if k != key}), 0),
                               (key + " wrong", json.dumps(summary | {key: False}), 0),
                               (key + " duplicate", '{"' + key + '":false,' + valid[1:], 0)])
            for name, raw, status in faults:
                with self.subTest(name=name):
                    dest.unlink(missing_ok=True)
                    actions.unlink(missing_ok=True)
                    result = deliver(raw, status)
                    self.assertFalse(dest.exists())
                    self.assertFalse(actions.exists())
                    self.assertEqual(result.returncode, status or 1, result.stderr)
                    if not status:
                        self.assertIn("duplicate JSON key" if "duplicate" in name else "live summary", result.stderr)
            dest.unlink(missing_ok=True)
            actions.unlink(missing_ok=True)
            result = deliver(valid)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(dest.read_bytes(), fresh.read_bytes())
            self.assertEqual(actions.read_text().splitlines(), ["write ticket-pair", "--check", "--audit"])

    def row(self, step):
        return next(row for row in self.report["steps"] if row["step"] == step)

    def refuse(self, message):
        with self.assertRaisesRegex(ValueError, "ticket pair: " + message + "$"):
            REPLAY["validate"](self.report)

    def refuse_row(self, step, message, **values):
        with self.subTest(step=step, fields=sorted(values)):
            self.setUp()
            self.row(step).update(values)
            self.refuse(message)

    def refuse_audit(self, step, message, **values):
        with self.subTest(step=step, fields=sorted(values)):
            self.setUp()
            self.row(step)["audited"].update(values)
            self.refuse(message)

    def test_retained_record(self):
        report, result = REPLAY["check_record"](RAW, REPLAY["PIN"])
        sale = self.row("sale")
        self.assertEqual(sum(sale["audited"]["before"]), sum(sale["audited"]["after"]))
        self.assertEqual(len(sale["receipt"]["states"]), 2)
        self.assertEqual(result["steps"], len(report["steps"]))
        self.assertIs(result["liveLedgerRun"], False)

    def test_record_pin(self):
        with self.assertRaisesRegex(ValueError, "record pin"):
            REPLAY["check_record"](RAW + b" ", REPLAY["PIN"])

    def test_a_live_record_must_agree_with_the_finalized_chain(self):
        live = {"steps": [{"step": "sale", "transaction": "beef", "receipt": {
            "height": 6, "blockHash": "6" * 64, "finalizedHeight": 7, "finalizedHash": "7" * 64, "extrinsicIndex": 0}},
            {"step": "refused", "transaction": "dead", "ledgerReason": "reason"}]}
        extrinsics = {6: ["0xaabeef"], 7: ["0xcc"]}

        def rpc(_, method, params=()):
            if method == "chain_getHeader":
                return {"number": hex(max(extrinsics))}
            if method == "chain_getBlock":
                return {"block": {"extrinsics": extrinsics[int(params[0][2])]}}
            return "0x" + str(params[0] if params else 7) * 64
        with patch.dict(REPLAY["read_chain"].__globals__, rpc=rpc):
            self.assertEqual(REPLAY["read_chain"]("node", copy.deepcopy(live), {"height": 5}), 7)
            for field, value, reason in (("blockHash", "8" * 64, "canonical block"),
                                         ("finalizedHash", "8" * 64, "canonical finalized head"),
                                         ("finalizedHeight", 8, "canonical finalized head")):
                changed_live = copy.deepcopy(live)
                changed_live["steps"][0]["receipt"][field] = value
                with self.subTest(field=field), self.assertRaisesRegex(ValueError, reason):
                    REPLAY["read_chain"]("node", changed_live, {"height": 5})
            for blocks, reason in (({6: ["0xaacafe"], 7: ["0xcc"]}, "finalized extrinsic"),
                                   ({6: ["0xaabeef"], 7: ["0xdead"]}, "refused transaction was included")):
                extrinsics.update(blocks)
                with self.subTest(blocks=blocks), self.assertRaisesRegex(ValueError, reason):
                    REPLAY["read_chain"]("node", copy.deepcopy(live), {"height": 5})

    def test_duplicate_key(self):
        raw = RAW.replace(b"{", b'{"steps": [],', 1)
        with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
            REPLAY["check_record"](raw, REPLAY["hashlib"].sha256(raw).hexdigest())

    def test_scope(self):
        for field, value, message in (
                ("releaseCredit", True, "scope"), ("releaseCredit", 0, "scope"),
                ("independentAuthors", True, "scope"), ("genesis", "0" * 64, "scope"),
                ("opening", "private", "record fields"),
                ("artifacts", ORIGINAL["artifacts"] | {"Quota.take.verifier": "0"}, "artifacts"),
                ("artifacts", ORIGINAL["artifacts"] | {"Other.take.verifier": "0" * 64}, "artifacts"),
                ("artifacts", ORIGINAL["artifacts"] | {
                    "Quota.take.verifier": ORIGINAL["artifacts"]["LooseQuota.take.verifier"]}, "artifacts"),
                ("certificates", ORIGINAL["certificates"] | {"fixedStatements": 18}, "certificates"),
                ("addresses", ORIGINAL["addresses"] | {"twinQuota": ORIGINAL["addresses"]["quota"]}, "addresses"),
                ("admissions", ORIGINAL["admissions"] | {"booth+looseQuota": None}, "admissions"),
                ("blocksScanned", self.row("calleeAlone")["receipt"]["height"] - 1, "scanned blocks")):
            with self.subTest(field=field, value=value):
                self.report = copy.deepcopy(ORIGINAL) | {field: value}
                self.refuse(message)

    def test_every_step_is_required(self):
        for index in range(len(ORIGINAL["steps"])):
            with self.subTest(step=ORIGINAL["steps"][index]["step"]):
                self.setUp()
                del self.report["steps"][index]
                self.refuse("steps")

    def test_unlisted_field(self):
        for index in range(len(ORIGINAL["steps"])):
            with self.subTest(step=ORIGINAL["steps"][index]["step"]):
                self.setUp()
                self.report["steps"][index]["opening"] = "1"
                self.refuse(r"\w+ fields")

    def test_refusals(self):
        for step in REPLAY["REFUSALS"]:
            row = self.row(step)
            self.refuse_row(step, step + " reason", ledgerReason="Other")
            self.refuse_row(step, step + " reason", hostReason="Other")
            self.refuse_row(step, step + " node error", nodeError=row["nodeError"] | {"data": "Custom error: 0"})
            self.refuse_row(step, step + " height", atHeight=1)
            self.refuse_audit(step, step + " audited reason", ledgerReason="Other")
            self.refuse_audit(step, step + " proofs", provedBy=["loose"] * len(row["audited"]["calls"]))
            self.refuse_audit(step, "call order", calls=[])

    def test_a_refusal_is_not_older_than_the_last_step(self):
        self.row("secondSaleAdmitted")["atHeight"] = self.row("sale")["receipt"]["height"]
        self.refuse("receipt order")

    def test_calls(self):
        for step in ("sale", "reversedOrder"):
            calls = self.row(step)["audited"]["calls"]
            self.refuse_audit(step, "call order", calls=calls[::-1])
        booth, quota = self.row("sale")["audited"]["calls"]
        for step, message in (("sale", "sale claim"), ("changedCount", "changedCount claim")):
            claim = booth["claims"][0]
            commitment = "1" if step == "sale" else self.row(step)["audited"]["calls"][1]["commitment"]
            altered = [booth | {"claims": [claim | {"commitment": commitment}]},
                       self.row(step)["audited"]["calls"][1]]
            self.refuse_audit(step, message, calls=altered)
        self.refuse_audit("sale", "entrypoints", calls=[booth | {"claims": []}, quota])

    def test_totals(self):
        for step in SETTLED:
            sold, left = self.row(step)["audited"]["after"]
            for after in ([sold + 1, left], [sold, left - 1], [float(sold), left]):
                self.refuse_audit(step, step + " totals", after=after)
            self.refuse_audit(step, step + " proofs", provedBy=[None])

    def test_overdraw(self):
        for field, value in (("count", 30), ("left", 31), ("callerPrepared", 1), ("calleeReason", "Other")):
            self.refuse_row("overdraw", "overdraw", **{field: value})

    def test_receipts(self):
        for step in ("deploy", *SETTLED):
            receipt = self.row(step)["receipt"]
            for message, values in (
                    ("receipt fields", {"opening": "1"}),
                    ("receipt digests", {"intentId": "x"}),
                    ("receipt order", {"height": receipt["finalizedHeight"] + 1}),
                    ("receipt order", {"height": 1}),
                    ("finalized head", {"finalizedHash": changed(receipt["finalizedHash"])}),
                    ("extrinsic hash", {"extrinsicHash": changed(receipt["extrinsicHash"])}),
                    ("changed contracts", {"states": {}})):
                self.refuse_row(step, message, receipt=receipt | values)

    def test_one_intent_changes_both_contracts(self):
        states = self.row("sale")["receipt"]["states"]
        del states[self.report["addresses"]["quota"]]
        self.refuse("changed contracts")

    def test_transactions(self):
        for row in ORIGINAL["steps"]:
            if "receipt" in row and row["step"] != "deploy":
                self.refuse_row(row["step"], "extrinsic hash", transaction=row["transaction"][:-2] + "00")
                self.refuse_row(row["step"], "extrinsic hash", extrinsicPrefix="00")
        self.refuse_row("secondSale", "repeated transaction",
                        transaction=self.row("reversedOrder")["transaction"])
        self.refuse_row("secondSale", "transaction bytes", transaction="")


if __name__ == "__main__":
    unittest.main()
