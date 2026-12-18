"""Offline controls for funded escrow receipt comparison."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/compare-funded-escrow-receipts.py"
CHECK = runpy.run_path(str(SCRIPT))
ARCHIVE = ROOT / "docs/development/eligibility-escrow-funded-receipt.json"


def token(value):
    return sha256(value.encode()).hexdigest()


class FundedEscrowComparisonTest(unittest.TestCase):
    def setUp(self):
        self.historical = ARCHIVE.read_bytes()
        self.archive = json.loads(self.historical)
        self.fresh = deepcopy(self.archive)
        for field in CHECK["HASH_FIELDS"] - CHECK["STABLE_FIELDS"]:
            self.fresh[field] = token(field)
        self.fresh.update(inclusionHeight=12, finalizedHeight=14, extrinsicIndex=3)
        for role in CHECK["WIDTHS"]:
            self.fresh["leanVerifiedStatements"][role]["sha256"] = token(role + " statement")
            self.fresh["bundles"][role]["compilerRevision"] = token("new revision")[:40]
            self.fresh["bundles"][role]["manifestSha256"] = token(role + " manifest")

    def compare(self, fresh=None, historical=None, **kwargs):
        return CHECK["compare"](
            self.historical if historical is None else historical,
            json.dumps(self.fresh if fresh is None else fresh).encode(),
            **kwargs,
        )

    def test_retained_funded_pairs(self):
        runs = [
            ("4ed93393", "06ca3df63838b32be5bda42d0d05178e53b5ed6d8ba17154e4ed7ebbcb3930a9"),
            ("bd1a92cc", "f10638e42e91998fc13ad15f3fff6bf5b7ddb285d6f0d03d20d8fa1959066b53"),
        ]
        seen = {key: {self.archive[key]} for key in CHECK["FRESH_IDS"]}
        for revision, pin in runs:
            with self.subTest(revision=revision):
                raw = ARCHIVE.with_name(f"eligibility-escrow-funded-{revision}.json").read_bytes()
                result = CHECK["compare"](self.historical, raw, fresh_pin=pin)
                self.assertEqual(result["status"], "matched")
                self.assertEqual(len(result["matchedStableFields"]), 23)
                self.assertFalse(result["independentLedgerVerification"])
                run = json.loads(raw)
                for bundle in run["bundles"].values():
                    self.assertTrue(bundle["compilerRevision"].startswith(revision))
                for key, values in seen.items():
                    self.assertNotIn(run[key], values)
                    values.add(run[key])

    def test_allows_independently_varying_run_fields(self):
        result = self.compare(fresh_pin=sha256(json.dumps(self.fresh).encode()).hexdigest())
        self.assertEqual(result["status"], "matched")
        self.assertEqual(len(result["matchedStableFields"]), 23)
        self.assertIs(result["independentLedgerVerification"], False)
        self.assertIn("vaultStateSha256", result["changedRunFields"])
        self.assertIn("leanVerifiedStatements.registry.sha256", result["changedRunFields"])
        self.assertIn("registryStateSha256", result["matchedStableFields"])
        self.fresh["bundles"] = self.archive["bundles"]
        self.assertEqual(self.compare()["status"], "matched")

    def test_requires_pinned_history_and_respects_optional_fresh_pin(self):
        with self.assertRaisesRegex(ValueError, "historical receipt SHA-256"):
            self.compare(historical=self.historical + b"\n")
        with self.assertRaisesRegex(ValueError, "fresh receipt SHA-256"):
            self.compare(fresh_pin=token("other receipt"))

    def test_rejects_changes_in_stable_identities(self):
        for group, field, value in (
            ("chain", "genesis", token("other genesis")),
            ("chain", "transactionVersion", 5),
            ("bundles.registry", "circuitSha256", token("other circuit")),
            ("bundles.vault", "impactSha256", token("other impact")),
            ("bundles.vault", "srsSha256", token("other SRS")),
            ("bundles.registry", "verifierKeySha256", token("other verifier")),
            ("", "runtimeCodeHash", token("other runtime")),
            ("", "metadataSha256", token("other metadata")),
            ("", "registryStateSha256", token("other state")),
        ):
            with self.subTest(group=group, field=field), self.assertRaisesRegex(ValueError, "stable field differs"):
                candidate = deepcopy(self.fresh)
                node = candidate
                for part in group.split(".") if group else []:
                    node = node[part]
                node[field] = value
                self.compare(fresh=candidate)

    def test_requires_a_rejected_replay_and_unchanged_state_for_both_roles(self):
        for field in sorted(CHECK["REPLAY_FIELDS"]):
            for value in (False, 1):
                with self.subTest(field=field, value=value), self.assertRaisesRegex(ValueError, "post-final replay"):
                    candidate = deepcopy(self.fresh)
                    candidate["postFinalReplay"][field] = value
                    self.compare(fresh=candidate)
        self.fresh["leanVerifiedStatements"]["registry"]["fields"] = 87
        with self.assertRaisesRegex(ValueError, "registry statement"):
            self.compare()

    def test_rejects_crossed_metadata_and_reused_identities(self):
        for field in CHECK["FRESH_IDS"] | {"vaultStateSha256"}:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "reused"):
                self.compare(fresh=self.fresh | {field: self.archive[field]})
        candidate = deepcopy(self.fresh)
        candidate["bundles"]["vault"]["compilerRevision"] = token("other revision")[:40]
        with self.assertRaisesRegex(ValueError, "bundle provenance"):
            self.compare(fresh=candidate)
        candidate = deepcopy(self.fresh)
        candidate["leanVerifiedStatements"]["vault"]["sha256"] = self.archive["leanVerifiedStatements"]["vault"]["sha256"]
        with self.assertRaisesRegex(ValueError, "reused vault statement"):
            self.compare(fresh=candidate)

    def test_checks_finality_and_types(self):
        for changed in ({"finalizedHeight": 11}, {"finalizedHeight": 12},
                        {"finalizedHash": self.fresh["inclusionHash"]}):
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "finality"):
                self.compare(fresh=self.fresh | changed)
        with self.assertRaisesRegex(ValueError, "extrinsic index"):
            self.compare(fresh=self.fresh | {"extrinsicIndex": True})
        with self.assertRaisesRegex(ValueError, "contract address"):
            self.compare(fresh=self.fresh | {"vaultAddress": self.fresh["registryAddress"]})

    def test_checks_known_optional_offline_replay_shape(self):
        self.fresh["offlineReplay"] = {
            "expectedSha256": token("expected"), "publicBundleSha256": token("public bundle"),
            "matchingStatementExports": ["registry", "vault"],
        }
        self.assertEqual(self.compare()["status"], "matched")
        self.fresh["offlineReplay"]["matchingStatementExports"].reverse()
        with self.assertRaisesRegex(ValueError, "offlineReplay"):
            self.compare()

    def test_rejects_nonstandard_json_and_bounded_parser_failures(self):
        invalid = {
            "invalid UTF-8": b'{"event":"\xff"}',
            "trailing object": json.dumps(self.fresh).encode() + b"{}",
            "unclosed deep nesting": b"[" * 1500 + b"0" + b"]" * 1499,
            "nested duplicate": b'{"chain":{"genesis":"unapproved","genesis":null}}',
            **{value.decode(): b'{"inclusionHeight":' + value + b"}"
               for value in (b"NaN", b"Infinity", b"-Infinity")},
        }
        for label, raw in invalid.items():
            with self.subTest(label=label), self.assertRaisesRegex(
                    CHECK["InvalidReceipt"], "^invalid fresh receipt JSON$"):
                CHECK["compare"](self.historical, raw)
        for raw in (b"", b" " * (CHECK["MAX_RECEIPT"] + 1)):
            with self.assertRaisesRegex(CHECK["InvalidReceipt"], "^invalid fresh receipt size$"):
                CHECK["compare"](self.historical, raw)

    def test_rejects_nested_bad_types_without_ignoring_equal_values(self):
        for path, value, reason in (
            (("intentId",), 17, "intentId"),
            (("intentId",), "0" * 64, "intentId"),
            (("intentId",), "A" * 64, "intentId"),
            (("chain", "specVersion"), float(self.fresh["chain"]["specVersion"]), "chain identity"),
            (("chain", "networkId"), [], "chain identity"),
            (("bundles", "registry", "compilerRevision"), "a" * 64, "registry bundle identity"),
            (("leanVerifiedStatements", "vault", "fields"), 87.0, "vault statement"),
            (("leanVerifiedStatements", "vault", "sha256"), {}, "vault statement"),
            (("finalizedHeight",), 2**64, "finality"),
            (("extrinsicIndex",), 2**32, "extrinsic index"),
        ):
            with self.subTest(path=path, value=value), self.assertRaisesRegex(
                    CHECK["InvalidReceipt"], reason):
                candidate = deepcopy(self.fresh)
                node = candidate
                for key in path[:-1]:
                    node = node[key]
                node[path[-1]] = value
                self.compare(fresh=candidate)

    def test_rejects_nested_shape_failures_before_projection(self):
        candidate = deepcopy(self.fresh)
        candidate["bundles"]["registry"]["unapproved"] = "payload"
        with self.assertRaisesRegex(CHECK["InvalidReceipt"], "^unexpected fields in fresh registry bundle$"):
            self.compare(fresh=candidate)
        candidate = deepcopy(self.fresh)
        del candidate["leanVerifiedStatements"]["vault"]
        with self.assertRaisesRegex(CHECK["InvalidReceipt"], "^unexpected fields in fresh statements$"):
            self.compare(fresh=candidate)
        with self.assertRaisesRegex(CHECK["InvalidReceipt"], "^unexpected fields in fresh offlineReplay$"):
            self.compare(fresh=self.fresh | {"offlineReplay": None})

    def test_cli_redacts_malformed_raw_input_and_unreadable_paths(self):
        experiments = ROOT / "build/experiments"
        experiments.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="escrow-invalid.", dir=experiments) as directory:
            candidate = Path(directory) / "unapproved-filename.json"
            args = [sys.executable, "-B", str(SCRIPT), "--historical", str(ARCHIVE),
                    "--fresh", str(candidate)]
            candidate.write_bytes(b'{"unapproved-key": "unapproved-value"')
            malformed = subprocess.run(args, capture_output=True, text=True)
            self.assertEqual(malformed.returncode, 1)
            self.assertEqual(malformed.stderr, "")
            self.assertEqual(json.loads(malformed.stdout),
                             {"status": "rejected", "reason": "invalid fresh receipt JSON"})
            candidate.unlink()
            unreadable = subprocess.run(args, capture_output=True, text=True)
            self.assertEqual(unreadable.returncode, 1)
            self.assertEqual(unreadable.stderr, "")
            self.assertEqual(json.loads(unreadable.stdout),
                             {"status": "rejected", "reason": "unable to read receipt"})

    def test_rejects_unrecognized_and_duplicate_json_fields(self):
        with self.assertRaisesRegex(ValueError, "^unexpected fields in fresh receipt$"):
            self.compare(fresh=self.fresh | {"unapproved": "payload"})
        raw = b'{"event":"unapproved value",' + json.dumps(self.fresh).encode()[1:]
        with self.assertRaisesRegex(ValueError, "^invalid fresh receipt JSON$"):
            CHECK["compare"](self.historical, raw)


if __name__ == "__main__":
    unittest.main()
