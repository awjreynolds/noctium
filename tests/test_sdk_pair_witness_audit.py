"""Exercise the public PairWitness audit envelope without a node or auditor."""
from contextlib import contextmanager, redirect_stdout
from copy import deepcopy
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/audit-sdk-pair-witness.py"))
runpy.run_path(str(ROOT / "tests/pending_inputs.py"))["pair_inputs"](CHECK)
REPLAY = CHECK["REPLAY"]
FIELDS = CHECK["FIELDS"]
SCOPE = CHECK["SCOPE"]
RETAINED = json.loads((ROOT / REPLAY["RETAINED"]).read_text())


def digest(number):
    return f"{number:064x}"


def fixtures():
    old = deepcopy(RETAINED)
    original = deepcopy(old)
    original["deployment"]["contractAddress"] = digest(901)
    original["receipt"]["contractAddress"] = digest(901)
    original["deployment"].update(intentId=digest(908), transactionId=digest(902), extrinsicHash=digest(903),
                                  blockHash=digest(904), finalizedHash=digest(904))
    original["receipt"].update(intentId=digest(909), transactionId=digest(905), extrinsicHash=digest(906),
                               blockHash=digest(907), finalizedHash=digest(907))
    original["recovery"].update(submittedSha256=digest(905), recoveredSha256=digest(905))
    pair = {"deployment": {key: original["deployment"][key] for key in FIELDS},
            "call": {key: original["receipt"][key] for key in FIELDS}}
    return old, original, {"schemaVersion": 1, "releaseCredit": False, "auditScope": SCOPE,
                           "originalReport": original, "auditedPair": pair}


class PairWitnessAuditReport(unittest.TestCase):
    def setUp(self):
        retained, _, report = fixtures()
        CHECK["validate_audit_report"](report, retained=retained)

    def test_accepts_fresh_pair_and_returns_closed_public_projection(self):
        retained, _, report = fixtures()
        pair = CHECK["validate_audit_report"](report, retained=retained)
        self.assertEqual(pair, report["auditedPair"])
        self.assertEqual(set(pair), {"deployment", "call"})
        for row in pair.values():
            self.assertEqual(set(row), FIELDS)
        for field in ("privateValue", "privateRevision", "recovery", "exactState"):
            self.assertNotIn(field, pair)

    def test_rejects_scope_and_non_json_type_substitutions(self):
        for key, value in (("schemaVersion", True), ("releaseCredit", 0),
                           ("releaseCredit", True), ("auditScope", "other")):
            with self.subTest(key=key, value=value):
                retained, _, report = fixtures()
                report[key] = value
                with self.assertRaisesRegex(ValueError, "wrong PairWitness audit scope"):
                    CHECK["validate_audit_report"](report, retained=retained)
        retained, _, report = fixtures()
        report["originalReport"]["k"] = True
        with self.assertRaisesRegex(ValueError, "changed PairWitness identity or canonical state"):
            CHECK["validate_audit_report"](report, retained=retained)
        retained, _, report = fixtures()
        report["originalReport"]["exactState"]["bytes"] = True
        with self.assertRaisesRegex(ValueError, "wrong PairWitness exact state"):
            CHECK["validate_audit_report"](report, retained=retained)

    def test_rejects_envelope_and_pair_extras_or_missing_fields(self):
        pair = "independent PairWitness audit differs from SDK receipts"
        for edit, text in (
            (lambda report: report.update(unreviewed=True), "wrong PairWitness audit scope"),
            (lambda report: report["auditedPair"]["call"].update(privateValue={}), pair),
            (lambda report: report["auditedPair"]["deployment"].pop("transactionId"), pair),
            (lambda report: report["auditedPair"].pop("call"), pair),
        ):
            with self.subTest(edit=edit):
                retained, _, report = fixtures()
                edit(report)
                with self.assertRaisesRegex(ValueError, text):
                    CHECK["validate_audit_report"](report, retained=retained)

    def test_rejects_crossed_receipt_or_state_pins(self):
        for field in ("event", "transactionId", "extrinsicHash", "blockHash", "finalizedHash",
                      "contractStateSha256"):
            with self.subTest(field=field):
                retained, _, report = fixtures()
                row = report["auditedPair"]["call"]
                row[field] = report["auditedPair"]["deployment"][field]
                with self.assertRaisesRegex(
                    ValueError, "independent PairWitness audit differs from SDK receipts"
                ):
                    CHECK["validate_audit_report"](report, retained=retained)
        retained, _, report = fixtures()
        report["auditedPair"]["call"]["contractStateSha256"] = digest(999)
        with self.assertRaisesRegex(
            ValueError, "independent PairWitness audit differs from SDK receipts"
        ):
            CHECK["validate_audit_report"](report, retained=retained)
        retained, _, report = fixtures()
        report["originalReport"]["receipt"]["contractStateBytes"] += 1
        with self.assertRaisesRegex(ValueError, "wrong PairWitness exact state"):
            CHECK["validate_audit_report"](report, retained=retained)

    def test_rejects_call_for_a_different_contract(self):
        retained, _, report = fixtures()
        report["originalReport"]["receipt"]["contractAddress"] = digest(902)
        report["auditedPair"]["call"]["contractAddress"] = digest(902)
        with self.assertRaisesRegex(ValueError, "crossed PairWitness deployment and call"):
            CHECK["validate_audit_report"](report, retained=retained)

    def test_audited_pair_comparison_distinguishes_bool_from_integer(self):
        retained, _, report = fixtures()
        report["originalReport"]["receipt"]["extrinsicIndex"] = 1
        report["auditedPair"]["call"]["extrinsicIndex"] = True
        with self.assertRaisesRegex(
            ValueError, "independent PairWitness audit differs from SDK receipts"
        ):
            CHECK["validate_audit_report"](report, retained=retained)

    def test_rejects_changed_original_metadata_or_canonical_state(self):
        identity = "changed PairWitness identity or canonical state"
        exact = "wrong PairWitness exact state"
        edits = (
            (lambda original: original.update(sourceSha256=digest(999)), identity),
            (lambda original: original.update(verifierKeySha256=digest(999)), identity),
            (lambda original: original.update(parametersSha256=digest(999)), identity),
            (
                lambda original: original["deployment"].update(contractStateSha256=digest(999)),
                "independent PairWitness audit differs from SDK receipts",
            ),
            (
                lambda original: original["receipt"].update(
                    contractStateBytes=original["receipt"]["contractStateBytes"] + 1
                ),
                exact,
            ),
            (lambda original: original["exactState"].update(sha256=digest(999)), exact),
        )
        for edit, text in edits:
            with self.subTest(edit=edit):
                retained, _, report = fixtures()
                edit(report["originalReport"])
                with self.assertRaisesRegex(ValueError, text):
                    CHECK["validate_audit_report"](report, retained=retained)

    def test_rejects_reused_intent_and_crossed_hash(self):
        retained, original, report = fixtures()
        original["receipt"]["intentId"] = retained["deployment"]["intentId"]
        with self.assertRaisesRegex(ValueError, "reused retained PairWitness receipt"):
            CHECK["validate_audit_report"](report, retained=retained)
        retained, original, report = fixtures()
        for row in (original["receipt"], report["auditedPair"]["call"]):
            row["extrinsicHash"] = retained["deployment"]["blockHash"]
        with self.assertRaisesRegex(ValueError, "reused retained PairWitness receipt"):
            CHECK["validate_audit_report"](report, retained=retained)

    def test_rejects_reused_receipt_and_contract_identities(self):
        for field in ("transactionId", "extrinsicHash", "blockHash", "finalizedHash"):
            retained, _, report = fixtures()
            report["originalReport"]["deployment"][field] = retained["deployment"][field]
            if field in ("blockHash", "finalizedHash"):
                report["originalReport"]["deployment"]["blockHash"] = retained["deployment"]["blockHash"]
                report["originalReport"]["deployment"]["finalizedHash"] = retained["deployment"]["finalizedHash"]
            report["auditedPair"]["deployment"][field] = report["originalReport"]["deployment"][field]
            if field in ("blockHash", "finalizedHash"):
                report["auditedPair"]["deployment"]["blockHash"] = report["originalReport"]["deployment"]["blockHash"]
                report["auditedPair"]["deployment"]["finalizedHash"] = report["originalReport"]["deployment"]["finalizedHash"]
            with (
                self.subTest(field=field),
                self.assertRaisesRegex(ValueError, "reused retained PairWitness receipt"),
            ):
                CHECK["validate_audit_report"](report, retained=retained)
        retained, _, report = fixtures()
        for key in ("deployment", "receipt"):
            report["originalReport"][key]["contractAddress"] = retained[key]["contractAddress"]
        for key in ("deployment", "call"):
            report["auditedPair"][key]["contractAddress"] = retained["deployment"]["contractAddress"]
        with self.assertRaisesRegex(ValueError, "reused retained PairWitness contract"):
            CHECK["validate_audit_report"](report, retained=retained)


class PairWitnessAuditRunner(unittest.TestCase):
    def run_with_auditor(self, *, echo_false=False, compiler=None, retained=None):
        _, original, _ = fixtures()
        projected = {"deployment": {key: original["deployment"][key] for key in FIELDS},
                     "call": {key: original["receipt"][key] for key in FIELDS}}
        events = []
        if compiler:
            original["compilerDigest"] = compiler
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            auditor = work / "auditor"
            auditor.write_bytes(b"test auditor")
            srs = work / "params" / "bls_midnight_2p9"
            srs.parent.mkdir()
            srs.write_bytes(b"srs")

            @contextmanager
            def node(prefix, *, separate_relay_bridge):
                self.assertEqual(prefix, "noctium-sdk-pair-audit-")
                self.assertIs(separate_relay_bridge, True)
                events.append("open")
                try:
                    yield CHECK["AUDIT"]["ENDPOINT"]
                finally:
                    events.append("close")

            def run_case(case, env):
                events.append(case)
                return original

            def call(command, *, input, **kwargs):
                events.append("auditor")
                self.assertEqual(command, [str(auditor.resolve()), CHECK["AUDIT"]["ENDPOINT"], str(srs)])
                self.assertEqual(kwargs["env"], {})
                if events.count("auditor") == 1:
                    self.assertIsNone(kwargs.get("check"))
                    bad = json.loads(input)
                    self.assertNotEqual(bad, projected)
                    self.assertEqual(kwargs["stderr"], subprocess.DEVNULL)
                    if echo_false:
                        return subprocess.CompletedProcess(command, 0, stdout=input)
                    return subprocess.CompletedProcess(command, 1, stdout=b"")
                self.assertIs(kwargs.get("check"), True)
                return subprocess.CompletedProcess(
                    command, 0, stdout=json.dumps(projected).encode())

            with patch.dict(CHECK["REPLAY"], validate_report=lambda report, inputs: None,
                            validate_receipts=lambda report, start: [report["deployment"], report["receipt"]],
                            bundle_inputs=lambda bundle, registry: {}, prepare=lambda *args: None,
                            run_case=run_case), \
                    patch.dict(CHECK["COUNTER"], check_chain=lambda rows, start: None), \
                    patch.dict(CHECK["COUNTER"]["CHAIN"], disposable_node=node), \
                    patch("subprocess.run", side_effect=call), \
                    patch.dict(CHECK["AUDIT"], capture_start=lambda endpoint: original["start"]):
                if echo_false:
                    with self.assertRaisesRegex(
                        ValueError, "PairWitness public auditor accepted a false extrinsic"
                    ):
                        CHECK["run"](work, work, work, auditor, {}, preflight=False)
                else:
                    result = CHECK["run"](work, work, work, auditor, {}, preflight=False, retained=retained)
                    self.assertEqual(result["auditedPair"], projected)
                    self.assertEqual(sum(event == "auditor" for event in events), 2)
        self.assertEqual(events[-1], "close")

    def test_live_audit_requires_negative_verification_then_exact_pair(self):
        self.run_with_auditor()

    def test_live_audit_compares_with_the_call_of_the_same_compiler(self):
        call = {**fixtures()[0], "compilerDigest": digest(1000)}
        self.run_with_auditor(compiler=digest(1000), retained=call)
        for stale in (None, fixtures()[0]):
            with self.assertRaisesRegex(ValueError, "changed PairWitness identity or canonical state"):
                self.run_with_auditor(compiler=digest(1000), retained=stale)

    def test_rejects_auditor_that_echoes_false_receipt(self):
        self.run_with_auditor(echo_false=True)


class PairWitnessAuditCLI(unittest.TestCase):
    def test_cli_emits_json_and_keeps_preflight_silent(self):
        _, _, report = fixtures()
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            bundle = root / "bundle"
            bundle.mkdir()
            registry = root / "registry.json"
            registry.write_text("{}")
            auditor = root / "auditor"
            auditor.write_text("stub")
            calls = []

            def run(work, bundle_arg, registry_arg, auditor_arg, env, *, preflight, retained):
                calls.append((work.parent, bundle_arg, registry_arg, auditor_arg, env["CARGO_NET_OFFLINE"], retained, preflight))
                return None if preflight else report

            with patch.dict(CHECK["main"].__globals__, ROOT=root, run=run), patch.object(
                    sys, "argv", ["audit-sdk-pair-witness.py", str(bundle), str(registry), str(auditor)]):
                output = io.StringIO()
                with redirect_stdout(output):
                    CHECK["main"]()
                self.assertEqual(json.loads(output.getvalue()), report)
            with patch.dict(CHECK["main"].__globals__, ROOT=root, run=run), patch.object(
                    sys, "argv", ["audit-sdk-pair-witness.py", str(bundle), str(registry), str(auditor), "--preflight"]):
                output = io.StringIO()
                with redirect_stdout(output):
                    CHECK["main"]()
                self.assertEqual(output.getvalue(), "")
            call = root / "call.json"
            call.write_text('{"fresh": 1}')
            with patch.dict(CHECK["main"].__globals__, ROOT=root, run=run), patch.object(
                    sys, "argv", ["audit-sdk-pair-witness.py", str(bundle), str(registry), str(auditor),
                                  "--call", str(call)]), redirect_stdout(io.StringIO()):
                CHECK["main"]()
            self.assertEqual([call[-2] for call in calls], [None, None, {"fresh": 1}])
            self.assertEqual([call[-1] for call in calls], [False, True, False])
            self.assertEqual([call[1:5] for call in calls], [
                (bundle, registry, auditor, "true")] * 3)


if __name__ == "__main__":
    unittest.main()
