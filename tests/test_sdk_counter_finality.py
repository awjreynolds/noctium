"""Offline checks for the SDK private counter finality report."""
import hashlib
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-counter-finality.py"))


def sample(browser=False):
    retained = runpy.run_path(str(ROOT / "tests/test_private_counter_finality.py"))["sample"]()

    def public_receipt(row):
        return {key: value for key, value in row.items()
                if key in CHECK["AUDIT"]["FIELDS"] | {"contractStateBytes"}}

    report = {"deployment": public_receipt(retained["deployment"]),
              "calls": [public_receipt(call["receipt"]) for call in retained["calls"]],
              "broadcasts": 2, "recoveries": 2}
    if browser:
        report.update(passed=True, workerRestarted=True)
    return report


PINS = ("manifestSha256", "sdkSha256", "clientSha256", "configSha256", "nodeDriverSha256",
        "nodeRunnerSha256", "browserDriverSha256")


def pair(mapped=False):
    """Return a report of two hosts with distinct deployments and transactions."""
    report = {**dict.fromkeys(PINS, "a" * 64), "node": sample(), "browser": sample(browser=True)}
    browser = report["browser"]
    for row in (browser["deployment"], *browser["calls"]):
        for key in ("contractAddress", "transactionId", "extrinsicHash"):
            row[key] = "b" + row[key][1:]
    if mapped:
        report["mapFixture"] = CHECK["MAP_FIXTURE"].copy()
        for host in (report["node"], browser):
            for row, (state, length) in zip((host["deployment"], *host["calls"]), CHECK["MAP_STATES"], strict=True):
                row.update(contractStateSha256=state, contractStateBytes=length)
    return report


class SdkCounterFinalityTest(unittest.TestCase):
    def assert_rejected(self, reason, mutate, browser=False):
        report = sample(browser)
        CHECK["validate"](report, browser=browser)
        mutate(report)
        with self.assertRaisesRegex(ValueError, f"^{reason}$"):
            CHECK["validate"](report, browser=browser)

    def test_only_the_requested_output_roles_differ(self):
        check = CHECK["check_metadata"]
        bundled = {"roles": ["ledger", "witness"], "artifacts": ["plan"]}
        emitted = {**bundled, "roles": [*bundled["roles"], "control", "typescriptBinding"]}
        check(emitted, bundled)
        for roles in (bundled["roles"], emitted["roles"][::-1], [*emitted["roles"], "extra"]):
            with self.subTest(roles=roles), self.assertRaisesRegex(ValueError, "generated roles"):
                check({**emitted, "roles": roles}, bundled)
        for change in ({"roles": emitted["roles"]}, {"artifacts": []}, {"extra": True}):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "generated metadata"):
                check(emitted, {**bundled, **change})

    def test_map_stage_binds_source_verifier_and_srs(self):
        from tempfile import TemporaryDirectory
        from unittest.mock import patch
        fixture = CHECK["MAP_FIXTURE"]
        build = {key: fixture[key] for key in ("k", "verifierSha256", "parametersSha256")}
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "contracts/MapCounter.lean"
            source.parent.mkdir()
            original = runpy.run_path(str(ROOT / "tests/pending_inputs.py"))["test_input"]
            source.write_bytes(original("scripts/proofs/replay-sdk-counter-finality.py",
                                        "contracts/MapCounter.lean", fixture["sourceSha256"]))
            compiled = root / "counter-compiled"
            plan = compiled / (CHECK["COUNTER"]["PINS"]["entrypoint"] + ".impact.json")
            plan_digest = fixture["planSha256"]

            def digest(path):
                if path == plan:
                    return plan_digest
                return hashlib.sha256(path.read_bytes()).hexdigest()
            validate = CHECK["validate_map_inputs"]
            with patch.dict(validate.__globals__, ROOT=root, digest=digest):
                validate(build, compiled)
                for field in build:
                    with self.subTest(field=field), self.assertRaisesRegex(ValueError, "^unexpected counter map proof inputs$"):
                        validate({**build, field: 7 if field == "k" else "0" * 64}, compiled)
                with self.assertRaisesRegex(ValueError, "map proof inputs"):
                    validate({**build, "k": float(build["k"])}, compiled)
                plan_digest = "0" * 64
                with self.assertRaisesRegex(ValueError, "map proof inputs"):
                    validate(build, compiled)
                plan_digest = fixture["planSha256"]
                source.write_bytes(b"other counter")
                with self.assertRaisesRegex(ValueError, "^unexpected counter map proof inputs$"):
                    validate(build, compiled)

    def test_accepts_a_pair_only_with_its_own_map_fixture(self):
        report, mapped = pair(), pair(mapped=True)
        CHECK["validate_pair"](report)
        CHECK["validate_pair"](mapped, mapped=True)
        with self.assertRaisesRegex(ValueError, "^unexpected counter map fixture$"):
            CHECK["validate_pair"](report, mapped=True)
        with self.assertRaisesRegex(ValueError, "^unexpected counter replay identity$"):
            CHECK["validate_pair"](mapped)
        k = CHECK["MAP_FIXTURE"]["k"]
        for change in ({"releaseCredit": 0}, {"k": k - 1}, {"k": float(k)}, {"planSha256": "0" * 64},
                       {"verifierSha256": "0" * 64}, {"sourceSha256": "0" * 64}, {"unreviewed": True}):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "map fixture"):
                CHECK["validate_pair"]({**mapped, "mapFixture": {**mapped["mapFixture"], **change}}, mapped=True)
        for name in ("node", "browser"):
            with self.subTest(host=name), self.assertRaisesRegex(ValueError, "recoveries"):
                CHECK["validate_pair"]({**mapped, name: {**mapped[name], "recoveries": 1}}, mapped=True)

    def test_a_pair_names_every_build_digest(self):
        report = pair()
        CHECK["validate_pair"](report)
        for name in PINS:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "replay identity"):
                CHECK["validate_pair"]({**report, name: "short"})
            with self.subTest(name=name, absent=True), self.assertRaisesRegex(ValueError, "replay identity"):
                CHECK["validate_pair"]({key: value for key, value in report.items() if key != name})

    def test_map_snapshots_are_distinct_and_exact(self):
        for browser in (False, True):
            report = sample(browser)
            rows = [report["deployment"], *report["calls"]]
            for row, (pin, length) in zip(rows, CHECK["MAP_STATES"], strict=True):
                row.update(contractStateSha256=pin, contractStateBytes=length)
            self.assertEqual(CHECK["validate"](report, browser, mapped=True), rows)
            with self.assertRaisesRegex(ValueError, "^unexpected counter length$"):
                CHECK["validate"](report, browser)
            for i, row in enumerate(rows):
                for key in ("contractStateSha256", "contractStateBytes"):
                    reason = ("unexpected counter length" if key == "contractStateBytes"
                              else "invalid ScalarWitness finality evidence: state digest")
                    saved = row[key]
                    row[key] = rows[i - 1][key]
                    with self.subTest(i=i, key=key), self.assertRaisesRegex(ValueError, f"^{reason}$"):
                        CHECK["validate"](report, browser, mapped=True)
                    row[key] = saved
                size = row.pop("contractStateBytes")
                with self.assertRaisesRegex(ValueError, "^unexpected counter missing map state length$"):
                    CHECK["validate"](report, browser, mapped=True)
                row["contractStateBytes"] = size

    def test_rejects_reused_deployment_or_transaction_across_hosts(self):
        for key in ("contractAddress", "transactionId", "extrinsicHash"):
            report = pair()
            CHECK["validate_pair"](report)
            reason = "shared deployment" if key == "contractAddress" else f"reused {key}"
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, f"^unexpected counter {reason}$"):
                browser = report["browser"]
                rows = [browser["deployment"], *browser["calls"]]
                for row in rows if key == "contractAddress" else rows[:1]:
                    row[key] = report["node"]["deployment"][key]
                CHECK["validate_pair"](report)

    def test_pair_checks_call_identity_and_exact_fields(self):
        report = pair()
        CHECK["validate_pair"](report)
        with self.assertRaisesRegex(ValueError, "replay identity"):
            CHECK["validate_pair"]({**report, "unreviewed": True})
        for key in ("transactionId", "extrinsicHash"):
            row = report["browser"]["calls"][1]
            saved = row[key]
            row[key] = report["node"]["calls"][0][key]
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "reused " + key):
                CHECK["validate_pair"](report)
            row[key] = saved

    def test_exact_browser_verdict_and_counts(self):
        report = sample(browser=True)
        CHECK["validate"](report, browser=True)
        for field, value, reason in (("passed", 1, "worker restart"), ("broadcasts", 3, "broadcasts"),
                                     ("recoveries", 2.0, "recoveries"), ("calls", report["calls"][:1], "calls")):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, reason):
                CHECK["validate"]({**report, field: value}, browser=True)

    def test_deployment_and_call_boundaries(self):
        report = sample()
        CHECK["validate"](report)
        deployment = report["deployment"]
        first, last = report["calls"]
        for row, change, reason in (
            (deployment, {"extra": True}, "receipt fields"),
            (deployment, {"contractStateBytes": 1484.0}, "length"),
            (first, {"contractAddress": "f" * 64}, "call order"),
            (first, {"height": deployment["finalizedHeight"]}, "call order"),
            (last, {"transactionId": deployment["transactionId"]}, "invalid ScalarWitness finality evidence"),
        ):
            saved = row.copy()
            row.update(change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, reason):
                CHECK["validate"](report)
            row.clear()
            row.update(saved)

    def test_accepts_ordered_node_receipts(self):
        report = sample()
        rows = CHECK["validate"](report)
        self.assertEqual(rows, [report["deployment"], *report["calls"]])

    def test_accepts_browser_receipts_only_with_restart_verdict(self):
        report = sample(browser=True)
        self.assertEqual(CHECK["validate"](report, browser=True),
                         [report["deployment"], *report["calls"]])

    def test_accepts_receipts_without_optional_state_size(self):
        report = sample()
        for row in [report["deployment"], *report["calls"]]:
            row.pop("contractStateBytes")
        self.assertEqual(CHECK["validate"](report), [report["deployment"], *report["calls"]])
        CHECK["validate"](sample(True), browser=True)
        with self.assertRaisesRegex(ValueError, "^unexpected counter host fields$"):
            CHECK["validate"](sample(), browser=True)

    def test_rejects_wrong_counts_and_boolean_counts(self):
        for key, value in (("broadcasts", 1), ("recoveries", 1),
                           ("broadcasts", True), ("recoveries", False)):
            self.assert_rejected(f"unexpected counter {key}", lambda report, key=key, value=value: report.__setitem__(key, value))

    def test_rejects_receipt_order_identity_and_state_changes(self):
        self.assert_rejected("invalid ScalarWitness finality evidence: state digest", lambda report: report["calls"].reverse())
        self.assert_rejected("unexpected counter call order", lambda report: report["calls"][1].__setitem__("contractAddress", "f" * 64))
        self.assert_rejected("invalid ScalarWitness finality evidence: reused transaction", lambda report: report["calls"][1].__setitem__(
            "transactionId", report["calls"][0]["transactionId"]))
        self.assert_rejected("invalid ScalarWitness finality evidence: state digest", lambda report: report["calls"][1].__setitem__(
            "contractStateSha256", report["calls"][0]["contractStateSha256"]))
        self.assert_rejected("unexpected counter call order", lambda report: report["calls"][1].__setitem__("height", "5"))

    def test_rejects_malformed_receipt_shapes_and_counts(self):
        self.assert_rejected("unexpected counter receipt fields", lambda report: report["calls"][0].update(witness="secret"))
        self.assert_rejected("unexpected counter receipt fields", lambda report: report["calls"][0].pop("transactionId"))
        self.assert_rejected("unexpected counter length", lambda report: report["calls"][0].__setitem__("contractStateBytes", 1483))
        self.assert_rejected("invalid ScalarWitness finality evidence: extrinsic index", lambda report: report["calls"][0].__setitem__("extrinsicIndex", True))
        self.assert_rejected("unexpected counter host fields", lambda report: report.__setitem__("privateJournal", {"secret": 1}))

    def test_rejects_extra_fields_and_invalid_browser_flags(self):
        self.assert_rejected("unexpected counter host fields", lambda report: report.__setitem__("entrypoint", "Other.advance"))
        self.assert_rejected("unexpected counter host fields", lambda report: report.__setitem__("manifestSha256", "0" * 64))
        self.assert_rejected("unexpected counter worker restart", lambda report: report.update(passed=False), browser=True)
        self.assert_rejected("unexpected counter worker restart", lambda report: report.update(workerRestarted=1), browser=True)
        self.assert_rejected("unexpected counter host fields", lambda report: report.update(callbacks=[]), browser=True)


if __name__ == "__main__":
    unittest.main()
