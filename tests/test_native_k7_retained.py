"""Check the closed shape of a native ScalarWitness audit on synthetic runs, and the need for a signature."""
from copy import deepcopy
from contextlib import redirect_stderr, redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
with patch.object(sys, "path", [str(ROOT / "sdk/typescript/test"), *sys.path]):
    import scalar_review
    import synthetic_run

SYNTHETIC = synthetic_run.RUNS
OP = CHECK["OP"]
EDITION = {
    "operation": OP, "releaseApproved": False, "target": {"name": CHECK["PROFILE"]},
    "artifacts": {"sha256": {OP + suffix: SYNTHETIC["digest"](suffix) for suffix in (
        ".zkir", ".impact.json", ".witness.control.json")}},
    "bundle": {"manifestSha256": SYNTHETIC["digest"]("manifest"),
               "parametersSha256": CHECK["FINALITY"]["SRS"]},
    "processorComparison": {"k": 9},
}
IDENTITY = CHECK["subject"](EDITION)
RECORDED = {**IDENTITY, "sourceReviewSha256": synthetic_run.SOURCE_REVIEW}
LOSS = {"native": False, "native-loss": True}


def audit(run):
    return SYNTHETIC["native_audit"](RECORDED, run, CHECK["MOBILE"], lost=LOSS[run])


def encoded(record):
    return json.dumps(record, sort_keys=True).encode()


class NativeAudit(unittest.TestCase):
    def setUp(self):
        self.data = audit("native")
        self.enterContext(synthetic_run.signed_parts())

    def refuse(self, data, run="native"):
        with self.assertRaisesRegex(ValueError, "^invalid (native ScalarWitness audit|ScalarWitness finality)"):
            CHECK["review"](data if type(data) is bytes else encoded(data), run, IDENTITY)

    def changed(self, path, value, run="native"):
        data = audit(run)
        row = data
        for key in path[:-1]:
            row = row[key]
        row[path[-1]] = value
        return data

    def test_each_run_has_four_hosts_and_its_own_recovery(self):
        for run in LOSS:
            receipts = CHECK["review"](encoded(audit(run)), run, IDENTITY)
            self.assertEqual(set(receipts), {"rust", "cpp", "swift", "android"})
            self.assertEqual(CHECK["distinct"](receipts.values()), {"deployments": 4, "receipts": 8})
        self.refuse(audit("native-loss"), "native")
        self.refuse(audit("native"), "native-loss")
        self.refuse(SYNTHETIC["native_audit"](RECORDED, "base"))

    def test_another_program_is_refused(self):
        for field in RECORDED:
            self.refuse(dict(self.data, **{field: "9" * 64}))
        for field, bad in (("k", 9.0), ("preflightOnly", 0), ("preflightOnly", True),
                           ("privateValueMatchedAfterFinality", 1), ("recoveredSameTransaction", False),
                           ("callbacksPerHost", 5)):
            self.refuse(dict(self.data, **{field: bad}))

    def test_another_edition_has_no_subject(self):
        for change in ({"releaseApproved": True}, {"operation": "TypedWitness.PairWitness.claim"},
                       {"target": {"name": "midnight-ledger-9-zkir-3.2.1"}}):
            with self.assertRaisesRegex(ValueError, "another edition"):
                CHECK["subject"]({**EDITION, **change})

    def test_every_host_section_is_complete(self):
        for section in ("starts", "receipts", "binaries", "recovery"):
            for key in self.data[section]:
                data = deepcopy(self.data)
                del data[section][key]
                self.refuse(data)

    def test_an_unnamed_host_is_refused(self):
        for section in ("starts", "receipts", "recovery"):
            with self.subTest(section=section):
                data = deepcopy(self.data)
                data[section]["ios"] = data[section]["swift"]
                self.refuse(data)

    def test_binaries_are_distinct_digests(self):
        for key in self.data["binaries"]:
            for bad in (None, "A" * 64, "a" * 63, "0" * 64):
                self.refuse(self.changed(("binaries", key), bad))
        self.refuse(self.changed(("binaries", "cpp"), self.data["binaries"]["rust"]))

    def test_recovery_claims_are_host_specific(self):
        for run in LOSS:
            for host, recovery in audit(run)["recovery"].items():
                changes = [("callbacks", 4), ("callbacks", 5.0), ("seedless", 1), ("platform", "physical device"),
                           ("privateJournal", "sentinel"), ("boundary", "acknowledgedSubmit"),
                           ("boundary", "lostSubmitAcknowledgement"), *(
                               ("callSubmitDispatches", count) for count in (True, 1.0, 0, 2, "1", None))]
                for key, value in changes:
                    if recovery.get(key) == value and type(recovery.get(key)) is type(value):
                        continue
                    with self.subTest(run=run, host=host, key=key, value=value):
                        self.refuse(self.changed(("recovery", host, key), value, run), run)

    def test_starts_inclusion_and_public_state(self):
        for host, pair in self.data["receipts"].items():
            for key, bad in (("height", pair["deployment"]["height"]), ("height", 0),
                             ("blockHash", pair["call"]["blockHash"])):
                self.refuse(self.changed(("starts", host, key), bad))
            for role in pair:
                for key, bad in (("height", "01"), ("finalizedHeight", "1"), ("extrinsicIndex", True),
                                 ("contractStateSha256", "0" * 64), ("contractAddress", "1" * 64),
                                 ("event", "Failed"), ("intentId", "2" * 64)):
                    self.refuse(self.changed(("receipts", host, role, key), bad))

    def test_no_host_reuses_an_action_of_another(self):
        other = self.data["receipts"]["cpp"]["call"]
        for field in ("transactionId", "extrinsicHash", "contractAddress"):
            data = deepcopy(self.data)
            for role in ("deployment", "call") if field == "contractAddress" else ("deployment",):
                data["receipts"]["swift"][role][field] = other[field]
            self.refuse(data)

    def test_duplicate_keys_and_private_fields_are_refused_without_echo(self):
        raw = encoded(self.data)
        duplicate = raw.replace(b'"event": "Call"', b'"event":"Call","event":"Call"', 1)
        self.assertNotEqual(duplicate, raw)
        with self.assertRaisesRegex(ValueError, "duplicate field$"):
            CHECK["review"](duplicate, "native", IDENTITY)
        finality = "invalid ScalarWitness finality evidence"
        for path, text in (
            ((), "audit: fields"),
            (("binaries",), "audit: binaries"),
            (("starts", "cpp"), finality + ": start fields$"),
            (("recovery", "android"), "audit: android recovery"),
            (("receipts", "swift"), finality + ": pair fields$"),
            (("receipts", "rust", "deployment"), finality + ": receipt fields$"),
        ):
            data = deepcopy(self.data)
            row = data
            for key in path:
                row = row[key]
            row["privateJournal"] = "private-sentinel"
            with self.assertRaisesRegex(ValueError, text) as refused:
                CHECK["review"](encoded(data), "native", IDENTITY)
            self.assertNotIn("private-sentinel", str(refused.exception))
        for bad, text in (
            (b"[]", "invalid native ScalarWitness audit: fields"),
            (b"\xff", "^invalid native ScalarWitness audit: report UTF-8$"),
            (
                b"{",
                "^invalid native ScalarWitness audit: report JSON$",
            ),
        ):
            with self.assertRaisesRegex(ValueError, text):
                CHECK["review"](bad, "native", IDENTITY)


class Command(unittest.TestCase):
    def run_command(self, *arguments):
        output = io.StringIO()
        with patch("sys.argv", ["audit", *map(str, arguments)]), \
                patch.dict(CHECK["main"].__globals__, current_subject=lambda: IDENTITY), \
                redirect_stdout(output), redirect_stderr(io.StringIO()):
            try:
                CHECK["main"]()
                code = 0
            except SystemExit as stopped:
                code = stopped.code
        return code, output.getvalue()

    def test_an_unsigned_source_is_refused_before_the_run(self):
        with synthetic_run.signed_parts(synthetic_run.UNSIGNED):
            self.assertIn("source part of the ScalarWitness review is not signed", self.run_command("native")[0])

    def test_each_run_needs_its_own_run_signature(self):
        raws = {run: encoded(audit(run)) for run in LOSS}
        for run, raw in raws.items():
            others = {name: value for name, value in raws.items() if name != run}
            with self.subTest(unsigned=run), synthetic_run.signed_runs(others):
                self.assertIn(f"does not sign the run {scalar_review.RUNS[run]}", self.run_command(run)[0])
            with synthetic_run.signed_runs(raws):
                code, output = self.run_command(run)
                self.assertEqual(code, 0)
                self.assertEqual(json.loads(output), {
                    "deployments": 4, "receipts": 8, "run": run, "releaseApproved": False,
                    "sha256": hashlib.sha256(raw).hexdigest()})
                Path(scalar_review.RUNS[run]).write_bytes(raw + b" ")
                self.assertIn("changed after it was signed", self.run_command(run)[0])
            with synthetic_run.signed_runs(raws, synthetic_run.OLDER_SOURCE_PART):
                self.assertIn("SDKScalarPolicy.lean changed after", self.run_command(run)[0])

    def test_a_candidate_is_checked_but_never_passes(self):
        with tempfile.TemporaryDirectory() as folder:
            self.enterContext(synthetic_run.signed_parts())
            path = Path(folder) / "audit.json"
            path.write_bytes(encoded(audit("native")))
            code, output = self.run_command("native", "--candidate", path)
            self.assertEqual(code, "run part not signed: this audit is no evidence")
            self.assertEqual(json.loads(output)["receipts"], 8)
            code, output = self.run_command("native-loss", "--candidate", path)
            self.assertIn("invalid native ScalarWitness audit", code)
            self.assertEqual(output, "")


if __name__ == "__main__":
    unittest.main()
