"""Offline checks for funded ConstructorPreflight deployments."""
from contextlib import nullcontext
import hashlib
import json
from pathlib import Path
import subprocess
import runpy
import tempfile
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = runpy.run_path(str(ROOT / "tests/compiler_fixture.py"))
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-initializer-finality.py"))
GENESIS = CHECK["AUDIT"]["GENESIS"]
COMPILER = FIXTURE["digest"](CHECK["IDENTITY"], ROOT)
RECEIPT = runpy.run_path(str(ROOT / "tests/test_private_counter_finality.py"))["receipt"]


def sample():
    rows = []
    for index, case in enumerate(CHECK["pinned_actions"]()["cases"]):
        seed = case["seedValue"]
        receipt = RECEIPT("Deploy", 3 * index + 1, case["contractAddress"])
        del receipt["intentId"]
        receipt["contractStateBytes"], receipt["contractStateSha256"] = CHECK["STATES"][seed]
        rows.append({"seedValue": seed, "receipt": receipt})
    return {"operation": "ConstructorPreflight.constructor", "compilerDigest": COMPILER,
            "deploymentEvidenceSha256": CHECK["DEPLOYMENT_PIN"],
            "genesis": GENESIS, "releaseCredit": False, "start": {"height": "0", "blockHash": GENESIS},
            "deployments": rows}


class InitializerFinality(unittest.TestCase):
    def reject(self, change, text):
        report = sample()
        CHECK["validate"](report)
        change(report)
        with self.assertRaisesRegex(ValueError, text):
            CHECK["validate"](report)

    def test_checked_actions(self):
        report = sample()
        rows = CHECK["validate"](report)
        self.assertEqual(rows, [entry["receipt"] for entry in report["deployments"]])
        self.assertEqual([row["seedValue"] for row in report["deployments"]], ["0", "19", "65535"])

    def test_retained_deployments(self):
        path = ROOT / "docs/development/sdk-initializer-finality.json"
        raw = path.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("initializer")["sdk-initializer-finality"])
        report = json.loads(raw, object_pairs_hook=CHECK["AUDIT"]["unique"])
        runpy.run_path(str(ROOT / "tests/pending_inputs.py"))["initializer_inputs"](self, CHECK, "sdk-initializer-finality", report)
        self.assertEqual(len(CHECK["validate"](report)), 3)

    def test_a_record_without_a_compiler_is_refused(self):
        for change in (lambda report: report.pop("compilerDigest"),
                       lambda report: report.update(compilerDigest="A" * 64)):
            self.reject(change, "the record names no compiler digest")

    def test_a_run_names_the_compiler_that_it_built(self):
        work = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(FIXTURE["inventory"](CHECK["IDENTITY"]))
        external, report = subprocess.run, sample()
        programs, stale = [], False

        def program(command, **options):
            if command[0] == "git":
                return external(command, **options)
            programs.append(command[0])
            if command[0] == "cargo":
                name = command[command.index("--") - 1]
                evidence = options["env"].get("NOCTIUM_CONSTRUCTOR_FINALITY")
                if evidence:
                    Path(evidence).write_text(json.dumps(report["deployments"]))
                return subprocess.CompletedProcess(command, 0, f"test {name} ... ok\n")
            return subprocess.CompletedProcess(command, int(stale and command[0] == "lake"), "")

        counter, env = CHECK["COUNTER"], {}
        self.enterContext(patch.dict(counter["FUNDS"], prepare_parameters=Mock()))
        self.enterContext(patch.dict(counter, check_chain=Mock()))
        self.enterContext(patch.dict(
            counter["CHAIN"], disposable_node=lambda *_, **__: nullcontext("local")))
        self.enterContext(patch.dict(
            CHECK["BUILDER"], check_deploy_actions=lambda _: CHECK["pinned_actions"]()))
        self.enterContext(patch.dict(CHECK["AUDIT"], capture_start=lambda _: report["start"]))
        self.enterContext(patch.object(subprocess, "run", side_effect=program))
        compiler = CHECK["prepare"](work, env)
        self.assertEqual(programs, ["bash", "lake", "cargo"])
        self.assertEqual(CHECK["settle"](work, env, compiler), report)
        stale = True
        with self.assertRaisesRegex(SystemExit, "older than its sources"):
            CHECK["prepare"](work, {})

    def test_exact_rust_selection(self):
        name = "sdk_initializer_action_preflight"
        result = subprocess.CompletedProcess([], 0, stdout=f"test {name} ... ok\n")
        with patch.object(subprocess, "run", return_value=result):
            CHECK["run_test"](name, {})
            for output in ("running 0 tests", "test another ... ok", f"test {name} ... ignored"):
                result.stdout = output
                with (
                    self.subTest(output=output),
                    self.assertRaisesRegex(
                        ValueError, "unexpected initializer Rust test selection"
                    ),
                ):
                    CHECK["run_test"](name, {})

    def test_policy(self):
        for key, value in (("releaseCredit", True), ("releaseCredit", 0), ("operation", "ConstructorPreflight.inspect"),
                           ("deploymentEvidenceSha256", "0" * 64), ("genesis", "1" * 64), ("journal", {})):
            with self.subTest(key=key, value=value):
                self.reject(
                    lambda report: report.update({key: value}), "unexpected initializer identity " + ("fields" if key == "journal" else key) + "$"
                )

    def test_exact_inventory(self):
        self.reject(lambda r: r.update(deployments={}), "unexpected initializer deployment list")
        self.reject(
            lambda r: r["deployments"].pop(), "unexpected initializer deployment count$"
        )
        self.reject(
            lambda r: r["deployments"].append(r["deployments"][0]),
            "unexpected initializer deployment count$",
        )
        self.reject(lambda r: r["deployments"].reverse(), "unexpected initializer seed value$")
        self.reject(
            lambda r: r["deployments"][0].update(seedValue=0), "unexpected initializer seed value$"
        )
        self.reject(
            lambda r: r["deployments"][1].update(seedValue="019"), "unexpected initializer seed value$"
        )
        self.reject(
            lambda r: r["deployments"][2].update(wallet="private"), "unexpected initializer seed fields$"
        )

    def test_receipt_binding(self):
        receipt = "invalid ScalarWitness finality evidence"
        for key, value, text in (
            ("contractAddress", "f" * 64, "unexpected initializer contract address$"),
            ("event", "Call", receipt + ": receipt event$"),
            ("contractStateSha256", CHECK["STATES"]["0"][1], receipt + ": state digest$"),
            ("contractStateBytes", 1520, "unexpected initializer state size"),
            ("contractStateBytes", 1528.0, "unexpected initializer state size"),
            ("height", "3", "unexpected initializer transaction order"),
            ("height", "05", receipt + ": height$"),
            ("extrinsicIndex", False, receipt + ": extrinsic index$"),
            ("body", [], "unexpected initializer contract fields$"),
        ):
            with self.subTest(key=key, value=value):
                self.reject(lambda r: r["deployments"][1]["receipt"].update({key: value}), text)

    def test_no_reused_identity(self):
        for key in ("transactionId", "extrinsicHash", "blockHash", "finalizedHash"):
            with self.subTest(key=key):
                self.reject(
                    lambda r: r["deployments"][2]["receipt"].update(
                        {key: r["deployments"][0]["receipt"][key]}
                    ),
                    {"transactionId": "reused transaction$", "extrinsicHash": "reused extrinsic$"}.get(key, "reused block$"),
                )

    def test_start(self):
        self.reject(
            lambda r: r.update(start={"height": "2", "blockHash": "a" * 64}),
            "unexpected initializer transaction order",
        )
        self.reject(
            lambda r: r["start"].update(blockHash="b" * 64),
            "invalid ScalarWitness finality evidence: start genesis$",
        )
        self.reject(
            lambda r: r.update(
                start={"height": "1", "blockHash": r["deployments"][2]["receipt"]["blockHash"]}
            ),
            "unexpected initializer start block reuse",
        )


if __name__ == "__main__":
    unittest.main()
