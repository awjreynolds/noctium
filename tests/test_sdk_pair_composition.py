"""A composed call has two state witnesses for one inclusion."""
from contextlib import nullcontext
import copy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch

from tests.test_sdk_pair_finality import CHECK, ROOT, digest, sample


class ComposedReceipt(unittest.TestCase):
    def setUp(self):
        self.report, self.source = sample()
        entries = self.report["deployments"]
        entries.pop(0)
        arguments, caller = (item["receipt"] for item in entries)
        self.report.update(
            call={**caller, "event": "Call", "transactionId": digest(201), "intentId": digest(202),
                  "blockHash": digest(203), "finalizedHash": digest(204), "height": "9",
                  "finalizedHeight": "10", "extrinsicHash": digest(205)},
            callee={"contractAddress": arguments["contractAddress"], "contractStateBytes": 1482,
                    "contractStateSha256": digest(206)},
            result={"total": "14", "route": arguments["contractAddress"]},
        )

    def validate(self, report):
        return CHECK["validate"](report, self.source, composed=True)

    def test_independent_ledger_reuses_artifacts_and_changes_identities(self):
        docs = ROOT / "docs/development"
        original = CHECK["load"](docs / "sdk-pair-composed-call.json")
        raw = (docs / "sdk-pair-cold-audit.json").read_bytes()
        self.assertEqual(CHECK["digest"](raw), "bad34f32adb487849d2fe44ccb6e420b4c04c2fecf6621a907a2d37d31f34fb2")
        audited = json.loads(raw)
        first = original["deployments"][0]
        source = {"sourceSha256": first["sourceSha256"], "manifestSha256": first["compilerManifestSha256"],
                  "files": {item["operation"] + suffix: item[key] for item in original["deployments"]
                            for suffix, key in ((".impact.json", "planSha256"), (".zkir", "circuitSha256"))}}
        runs = [CHECK["validate"](report, source, composed=True) for report in (original, audited)]
        self.assertEqual([row["height"] for row in runs[1]], ["5", "8", "11", "11"])
        for key in ("transactionId", "intentId", "contractAddress", "extrinsicHash"):
            self.assertTrue({row[key] for row in runs[0]}.isdisjoint(row[key] for row in runs[1]), key)

    def test_one_inclusion_two_addresses(self):
        first, second, primary, secondary = self.validate(self.report)
        self.assertEqual(primary, self.report["call"])
        self.assertEqual(secondary, {**primary, **self.report["callee"]})
        self.assertEqual((primary["contractAddress"], secondary["contractAddress"]),
                         (second["contractAddress"], first["contractAddress"]))
        with self.assertRaises(ValueError):
            CHECK["validate"](self.report, self.source)

    def test_cold_audit_uses_validated_snapshot_and_propagates_failure(self):
        with tempfile.TemporaryDirectory() as work:
            env = {"NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE": "submitter.json"}
            def observe(case, settings):
                self.assertEqual(case, "localnet::tests::sdk_pair_deployment::sdk_pair_cold_audit")
                path = Path(settings["NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE"])
                self.assertEqual(path.parent, Path(work))
                self.assertEqual(json.loads(path.read_bytes()), self.report)
                raise ValueError("cold observation differs")
            with patch.dict(CHECK["cold_audit"].__globals__, run_case=observe):
                with self.assertRaisesRegex(ValueError, "cold observation differs"):
                    CHECK["cold_audit"](Path(work), env, self.report)
            self.assertEqual(env["NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE"], "submitter.json")

    def test_live_run_requires_cold_observer_before_publication(self):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            registry = work / "registry.json"
            registry.write_text(json.dumps({"sources": [self.source]}))
            pin = CHECK["digest"](registry.read_bytes())
            k7 = work / "build/verified-params/ledger-9-zkir-321/bls_midnight_2p7"
            k7.parent.mkdir(parents=True)
            k7.write_bytes(b"test")
            (work / "params").mkdir()
            payload = {k: v for k, v in self.report.items() if k not in ("start", "registrySha256")}
            (work / "deployments.json").write_text(json.dumps(payload))
            chain = Mock()
            observer = Mock(side_effect=ValueError("cold observation differs"))
            counter = CHECK["COUNTER"]
            with (
                patch.dict(CHECK["run"].__globals__, check_config=lambda path: {}, run_case=Mock(),
                           cold_audit=observer),
                patch.dict(CHECK["SDK"], registry_pin=pin),
                patch.dict(CHECK["AUDIT"], capture_start=lambda url: self.report["start"],
                           SRS=counter["FUNDS"]["digest"](k7)),
                patch.dict(counter, check_chain=chain),
                patch.dict(counter["CHAIN"], disposable_node=lambda *a, **kw: nullcontext("local")),
                patch.dict(counter["FUNDS"], prepare_parameters=Mock()),
                self.assertRaisesRegex(ValueError, "cold observation differs"),
            ):
                CHECK["run"](work, None, registry, {"NOCTIUM_CHECKOUT": str(work)}, False, composed=True)
            chain.assert_called_once_with(self.validate(self.report), self.report["start"])
            observer.assert_called_once()
            self.assertEqual(observer.call_args.args[2], {**self.report, "registrySha256": pin})

    def test_crossed_calls(self):
        arguments, caller = (entry["receipt"] for entry in self.report["deployments"])
        for field, changes in (
            ("call", {"contractAddress": arguments["contractAddress"], "contractStateBytes": 1,
                      "contractStateSha256": digest(500), "event": "Deploy", "height": "8",
                      "transactionId": arguments["transactionId"], "intentId": caller["intentId"],
                      "extrinsicHash": caller["extrinsicHash"], "blockHash": caller["finalizedHash"]}),
            ("callee", {"contractAddress": caller["contractAddress"], "contractStateBytes": True,
                        "contractStateSha256": arguments["contractStateSha256"], "transactionId": digest(207)}),
            ("result", {"route": caller["contractAddress"], "total": "0"}),
        ):
            for key, value in changes.items():
                with self.subTest(field=field, key=key), self.assertRaises(ValueError):
                    changed = copy.deepcopy(self.report)
                    changed[field][key] = value
                    self.validate(changed)

    def test_incomplete_composition(self):
        for key in ("result", "call", "callee"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.validate({k: v for k, v in self.report.items() if k != key})
        self.report["deployments"].reverse()
        with self.assertRaises(ValueError):
            self.validate(self.report)
