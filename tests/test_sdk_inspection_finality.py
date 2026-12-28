"""Offline checks for ConstructorPreflight inspection finality."""
import hashlib
import json
import runpy
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-initializer-finality.py"))
INITIALIZER = runpy.run_path(str(ROOT / "tests/test_sdk_initializer_finality.py"))
SAMPLE = INITIALIZER["sample"]
RECEIPT = INITIALIZER["RECEIPT"]

GENERATED_FIELD = "generatedClientSha256"
GENERATED_PATHS = (
    "package.json",
    "dist/ConstructorPreflight.inspect.js",
    "dist/inspect-live.mjs",
    "node_modules/@noctium/sdk/package.json",
    "node_modules/@noctium/sdk/dist/index.js",
    "node_modules/@noctium/sdk/dist/binding.js",
)


def sample():
    report = SAMPLE()
    report["operation"] = "ConstructorPreflight.inspect"
    deployments = []
    for index, entry in enumerate(report["deployments"]):
        deploy = RECEIPT("Deploy", 1 + 6 * index, entry["receipt"]["contractAddress"])
        del deploy["intentId"]
        deploy["contractStateBytes"], deploy["contractStateSha256"] = CHECK["STATES"][entry["seedValue"]]
        call = RECEIPT("Call", 4 + 6 * index, deploy["contractAddress"])
        del call["intentId"]
        call["contractStateBytes"], call["contractStateSha256"] = CHECK["SPENT"][entry["seedValue"]]
        deployments.append({"seedValue": entry["seedValue"], "receipt": deploy, "call": call})
    report["deployments"] = deployments
    return report


class InspectionFinality(unittest.TestCase):
    def reject(self, change, text):
        report = sample()
        CHECK["validate"](report, inspect=True)
        change(report)
        with self.assertRaisesRegex(ValueError, text):
            CHECK["validate"](report, inspect=True)

    def test_retained_inspections(self):
        raw = (ROOT / "docs/development/sdk-inspection-finality.json").read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("initializer")["sdk-inspection-finality"])
        report = json.loads(raw, object_pairs_hook=CHECK["AUDIT"]["unique"])
        runpy.run_path(str(ROOT / "tests/pending_inputs.py"))["initializer_inputs"](self, CHECK, "sdk-inspection-finality", report)
        self.assertEqual(len(CHECK["validate"](report, inspect=True)), 6)
        with self.assertRaisesRegex(ValueError, "unexpected initializer identity operation$"):
            CHECK["validate"](report)

    def test_checked_actions(self):
        report = sample()
        rows = CHECK["validate"](report, inspect=True)
        self.assertEqual([(r["event"], r["height"]) for r in rows],
                         list(zip(["Deploy", "Call"] * 3, ("2", "5", "8", "11", "14", "17"), strict=True)))

    def test_exact_inventory_and_fields(self):
        self.reject(lambda r: r["deployments"].reverse(), "unexpected initializer seed value$")
        self.reject(
            lambda r: r["deployments"].pop(), "unexpected initializer deployment count$"
        )
        self.reject(lambda r: r["deployments"][0].update(extra=True), "unexpected initializer seed fields$")
        self.reject(
            lambda r: r["deployments"][0]["call"].update(extra=True),
            "unexpected initializer contract",
        )
        self.reject(
            lambda r: r["deployments"][0].update(seedValue=19), "unexpected initializer seed value$"
        )

    def test_state_and_identity_binding(self):
        self.reject(
            lambda r: r["deployments"][0]["call"].update(contractStateSha256="0" * 64),
            "state digest$",
        )
        self.reject(
            lambda r: r["deployments"][0]["call"].update(contractStateBytes=1),
            "unexpected initializer state size",
        )
        self.reject(
            lambda r: r["deployments"][0]["call"].update(contractAddress="f" * 64),
            "unexpected initializer contract",
        )
        self.reject(
            lambda r: r["deployments"][0]["call"].update(
                height=r["deployments"][0]["receipt"]["height"]
            ),
            "unexpected initializer transaction order",
        )
        self.reject(
            lambda r: r["deployments"][0]["call"].update(
                transactionId=r["deployments"][0]["receipt"]["transactionId"]
            ),
            "reused transaction$",
        )

    def test_inspection_requires_a_call_and_the_correct_mode(self):
        self.reject(lambda r: r["deployments"][0].pop("call"), "unexpected initializer seed fields$")
        self.reject(
            lambda r: r.update(operation="ConstructorPreflight.constructor"),
            "unexpected initializer identity operation$",
        )
        self.reject(
            lambda r: r["deployments"][0]["call"].update(event="Deploy"),
            "receipt event$",
        )
        self.reject(
            lambda r: r["deployments"][0]["call"].update(contractStateBytes=1528.0),
            "unexpected initializer state size",
        )
        report = sample()
        CHECK["validate"](report, inspect=True)
        with self.assertRaisesRegex(ValueError, "unexpected initializer identity operation$"):
            CHECK["validate"](report)

    def test_call_must_finalize_before_next_deployment(self):
        self.reject(
            lambda r: r["deployments"][0]["call"].update(finalizedHeight="8"),
            "unexpected initializer transaction order",
        )
        self.reject(
            lambda r: r["deployments"][0]["call"].update(height="3"),
            "unexpected initializer transaction order",
        )

    def test_distinct_cross_seed_transactions(self):
        for field in ("transactionId", "extrinsicHash", "blockHash", "finalizedHash"):
            with self.subTest(field=field):
                self.reject(
                    lambda r: r["deployments"][2]["call"].update(
                        {field: r["deployments"][0]["receipt"][field]}
                    ),
                    {"transactionId": "reused transaction$", "extrinsicHash": "reused extrinsic$"}.get(field, "reused block$"),
                )

    def test_cross_seed_state(self):
        self.reject(lambda r: r["deployments"][1]["call"].update(
            contractStateSha256=CHECK["SPENT"]["0"][1]), "state digest$")


class GeneratedInspectionFinality(unittest.TestCase):
    def setUp(self):
        self.report = sample()
        self.pins = CHECK["GENERATED_PINS"]
        self.report[GENERATED_FIELD] = dict(self.pins)
        for entry in self.report["deployments"]:
            entry["transcriptSha256"] = CHECK["transcript_digest"](entry)
        CHECK["validate"](self.report, inspect=True, generated=True)

    def test_retained_generated_inspections(self):
        raw = (ROOT / "docs/development/sdk-generated-inspection-finality.json").read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("initializer")["sdk-generated-inspection-finality"])
        report = json.loads(raw, object_pairs_hook=CHECK["AUDIT"]["unique"])
        runpy.run_path(str(ROOT / "tests/pending_inputs.py"))["initializer_inputs"](self, CHECK, "sdk-generated-inspection-finality", report)
        self.assertEqual(len(CHECK["validate"](report, generated=True)), 6)
        driver = ROOT / "sdk/typescript/test/generated/inspect-live.mjs"
        self.assertEqual(hashlib.sha256(driver.read_bytes()).hexdigest(),
                         report[GENERATED_FIELD]["dist/inspect-live.mjs"])

    def test_generated_completion_required_per_seed(self):
        with self.assertRaisesRegex(ValueError, "unexpected initializer seed fields$"):
            CHECK["validate"]({**sample(), GENERATED_FIELD: self.pins}, generated=True)
        first, second, _ = self.report["deployments"]
        first["transcriptSha256"] = second["transcriptSha256"]
        with self.assertRaisesRegex(ValueError, "transcript"):
            CHECK["validate"](self.report, generated=True)

    def test_generated_report_requires_pinned_client_inventory(self):
        self.assertEqual(set(self.pins), set(GENERATED_PATHS))
        for path in GENERATED_PATHS:
            with self.subTest(path=path):
                self.assertRegex(self.pins[path], r"\A[0-9a-f]{64}\Z")
        rows = CHECK["validate"](self.report, inspect=True, generated=True)
        self.assertEqual(rows, [entry[field] for entry in self.report["deployments"]
                                for field in ("receipt", "call")])

    def test_generated_report_rejects_missing_extra_and_changed_pins(self):
        for path in GENERATED_PATHS:
            missing = dict(self.pins)
            del missing[path]
            digest = self.pins[path]
            changed = {**self.pins, path: ("1" if digest[0] == "0" else "0") + digest[1:]}
            for change, pins in (("missing", missing), ("changed", changed)):
                with (
                    self.subTest(path=path, change=change),
                    self.assertRaisesRegex(
                        ValueError, "unexpected initializer report generated client hashes"
                    ),
                ):
                    CHECK["validate"]({**self.report, GENERATED_FIELD: pins}, inspect=True, generated=True)
        extra = {**self.pins, "dist/extra.js": self.pins["dist/inspect-live.mjs"]}
        with self.assertRaisesRegex(
            ValueError, "unexpected initializer report generated client hashes"
        ):
            CHECK["validate"]({**self.report, GENERATED_FIELD: extra}, inspect=True, generated=True)

    def test_generated_and_native_reports_reject_swapped_modes(self):
        CHECK["validate"](sample(), inspect=True)
        CHECK["validate"](SAMPLE())
        for report, inspect, generated in (
            (sample(), True, True),
            (SAMPLE(), True, True),
            (self.report, True, False),
            (self.report, False, False),
        ):
            with (
                self.subTest(
                    operation=report["operation"],
                    inspect=inspect,
                    generated=generated,
                    has_generated_pins=GENERATED_FIELD in report,
                ),
                self.assertRaisesRegex(ValueError, "unexpected initializer identity fields$"),
            ):
                CHECK["validate"](report, inspect=inspect, generated=generated)


if __name__ == "__main__":
    unittest.main()
