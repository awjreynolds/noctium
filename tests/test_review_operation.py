#!/usr/bin/env python3
"""Check the parts of the offline bundle review which need no Lean run."""

import json
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
REVIEW = runpy.run_path(str(ROOT / "scripts/proofs/review-operation.py"))
OPERATIONS = tuple(REVIEW["DEPLOYMENTS"])
PRIVATE = "private-value-7f3a"


def policy(operation):
    return REVIEW["committed_record"](operation)


def deployment(operation):
    return json.loads((ROOT / REVIEW["DEPLOYMENTS"][operation]["record"]).read_bytes())


def encode(value):
    return json.dumps(value).encode()


class ReviewTest(unittest.TestCase):
    def refuses(self, expected, call, *arguments):
        with self.assertRaisesRegex(ValueError, expected) as caught:
            call(*arguments)
        self.assertNotIn(PRIVATE, str(caught.exception))

    def check_deployment(self, operation, record):
        artifacts = policy(operation)["artifactSha256"]
        return REVIEW["check_deployment"](operation, encode(record), artifacts)

    def test_accepts_the_current_public_records(self):
        for operation in OPERATIONS:
            with self.subTest(operation):
                REVIEW["check_policy"](operation, encode(policy(operation)))
                self.assertTrue(self.check_deployment(operation, deployment(operation)))

    def test_altered_theorem_statement(self):
        for operation in OPERATIONS:
            record = policy(operation)
            row = record["evidence"]["roots"][0]
            row["propositionSha256"] = "0" * 64
            with self.subTest(operation):
                self.refuses(
                    f"behavioural_statement_changed.*{row['declaration']}.propositionSha256",
                    REVIEW["check_policy"],
                    operation,
                    encode(record),
                )

    def test_other_changed_policy_fields(self):
        record = policy("claim")
        record["assumptions"].pop()
        self.refuses(
            "statement_changed: assumptions", REVIEW["check_policy"], "claim", encode(record)
        )
        record = policy("claim")
        record["artifactSha256"]["PrivateClaim.claim.zkir"] = "0" * 64
        self.refuses(
            "differs from the checkout: PrivateClaim.claim.zkir",
            REVIEW["check_policy"],
            "claim",
            encode(record),
        )

    def test_stale_receipt(self):
        claim = deployment("claim")
        claim["material"]["callCircuitSha256"] = "0" * 64
        plan = deployment("claim")
        plan["material"]["planSha256"] = "0" * 64
        mint = deployment("mint")
        next(row for row in mint["funded"]["operations"] if row["entrypoint"] == "mint")[
            "circuitSha256"
        ] = "0" * 64
        for operation, record in (("claim", claim), ("claim", plan), ("mint", mint)):
            self.refuses("stale receipt", self.check_deployment, operation, record)

    def test_historical_receipt_is_stale(self):
        record = json.loads((ROOT / "tests/private-claim-deployment-evidence.json").read_bytes())
        self.refuses("stale receipt", self.check_deployment, "claim", record)

    def test_edited_receipt_for_current_artifacts(self):
        record = deployment("claim")
        record["audit"]["address"] = PRIVATE
        self.refuses("fails its evidence check", self.check_deployment, "claim", record)
        record = deployment("mint")
        record["funded"]["genesis"] = PRIVATE
        self.refuses("fails its evidence check", self.check_deployment, "mint", record)

    def test_never_repeats_private_text(self):
        policies = [policy("claim") | {PRIVATE: PRIVATE}, policy("claim") | {"scope": PRIVATE}]
        policies.append(policy("claim") | {"evidence": {"roots": [PRIVATE]}})
        policies.append(policy("claim") | {"operation": PRIVATE})
        for record in policies:
            self.refuses(
                "policy.json|statement_changed", REVIEW["check_policy"], "claim", encode(record)
            )
        self.refuses("not strict JSON", REVIEW["check_policy"], "claim", PRIVATE.encode())
        self.refuses(
            "evidence check",
            self.check_deployment,
            "claim",
            deployment("claim") | {PRIVATE: PRIVATE},
        )

    def test_missing_deployment_is_reported(self):
        self.assertIn("missing", REVIEW["MISSING"])
        with tempfile.TemporaryDirectory() as directory:
            bundle = Path(directory)
            for name in ("policy.json", *policy("claim")["artifactSha256"]):
                (bundle / name).write_bytes(b"{}")
            self.assertNotIn("deployment.json", REVIEW["read_bundle"]("claim", bundle))

    def test_bundle_holds_only_public_regular_files(self):
        with tempfile.TemporaryDirectory() as directory:
            bundle = Path(directory)
            self.refuses("missing files", REVIEW["read_bundle"], "claim", bundle)
            for name in ("policy.json", *policy("claim")["artifactSha256"]):
                (bundle / name).write_bytes(b"{}")
            extra = bundle / f"{PRIVATE}.json"
            extra.write_text(PRIVATE)
            self.refuses("1 unexpected files", REVIEW["read_bundle"], "claim", bundle)
            extra.rename(bundle / "deployment.json")
            (bundle / "policy.json").unlink()
            (bundle / "policy.json").symlink_to(bundle / "deployment.json")
            self.refuses("not a regular file", REVIEW["read_bundle"], "claim", bundle)

    def test_artifact_bytes_must_match(self):
        files = {name: b"other" for name in policy("claim")["artifactSha256"]}
        files["policy.json"] = encode(policy("claim"))
        self.refuses("differs from the policy record", REVIEW["check_bundle"], "claim", files)


if __name__ == "__main__":
    unittest.main()
