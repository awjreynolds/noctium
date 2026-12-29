#!/usr/bin/env python3
"""Check the candidate policy records and frozen corpus without running Lean."""

import copy
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
EDITS = runpy.run_path(str(ROOT / "tests/operation-policy/edits.py"))
CORPUS = EDITS["CORPUS"]
RAW = CORPUS["CORPUS"].read_bytes()
WAITING = {row["record"] for row in json.loads(
    (ROOT / "docs/compatibility/pending-evidence.json").read_bytes())["pending"]}


def load(name):
    operation = EDITS["OPERATIONS"][name]
    return json.loads((ROOT / operation["record"]).read_bytes()), operation


class Records(unittest.TestCase):
    def test_records_match_their_sources(self):
        for name in EDITS["OPERATIONS"]:
            with self.subTest(name):
                record, operation = load(name)
                if all(EDITS["sha"]((ROOT / path).read_bytes()) == pin
                       for path, pin in record["sourceSha256"].items()):
                    EDITS["validate"](record, operation)
                    continue
                self.assertIn(operation["record"], WAITING)
                with self.assertRaisesRegex(ValueError, "record_source_changed"):
                    EDITS["validate"](record, operation)

    def test_every_theorem_has_its_digests(self):
        for name in EDITS["OPERATIONS"]:
            for row in load(name)[0]["evidence"]["roots"]:
                for key in ("propositionSha256", "modelSha256"):
                    with self.subTest(theorem=row["declaration"], key=key):
                        self.assertRegex(row[key], r"^[0-9a-f]{64}$")

    def test_no_record_claims_review_or_approval(self):
        changes = [
            ("status", "approved", "record_status"),
            ("releaseApproved", True, "record_claims_approval"),
            ("independentPolicyReviewVerified", True, "record_claims_approval"),
            ("reviewedBy", "an agent", "record_claims_review"),
        ]
        for name in EDITS["OPERATIONS"]:
            for key, value, reason in changes:
                record, operation = load(name)
                record[key] = value
                with self.subTest(name=name, key=key), self.assertRaisesRegex(ValueError, reason):
                    EDITS["validate"](record, operation)

    def test_crossed_operation_and_stale_source_are_rejected(self):
        claim, claim_operation = load("claim")
        mint, mint_operation = load("mint")
        with self.assertRaisesRegex(ValueError, "record_operation"):
            EDITS["validate"](mint, claim_operation)
        with self.assertRaisesRegex(ValueError, "record_operation"):
            EDITS["validate"](claim, mint_operation)
        claim["sourceSha256"]["examples/PrivateClaim.lean"] = "0" * 64
        with self.assertRaisesRegex(
            ValueError, "record_source_changed: examples/PrivateClaim.lean"
        ):
            EDITS["validate"](claim, claim_operation)

    def test_mint_record_keeps_its_open_questions(self):
        questions = " ".join(load("mint")[0]["openQuestions"])
        for phrase in ("no caller-authority check", "Jubjub coordinate admission"):
            self.assertIn(phrase, questions)

    def test_only_identities_may_change(self):
        record, _ = load("claim")
        root = record["evidence"]["roots"][0]["declaration"]
        source, artifact = "examples/PrivateClaim.lean", "PrivateClaim.claim.zkir"

        def identity(value):
            value["sourceSha256"][source] = value["artifactSha256"][artifact] = "0" * 64
            value["evidence"]["roots"][0]["modelSha256"] = "0" * 64

        changed = copy.deepcopy(record)
        identity(changed)
        self.assertEqual(
            EDITS["changed_fields"](record, changed),
            {"sources": [source], "artifacts": [artifact], "models": [root]},
        )

        behavioural = {
            "scope.observers.source.audience": lambda r: r["scope"]["observers"]["source"].update(
                audience="host"
            ),
            "scope.admittedInputs": lambda r: r["scope"]["admittedInputs"].append("a valid path"),
            "propositionSha256": lambda r: r["evidence"]["roots"][0].update(
                propositionSha256="0" * 64
            ),
            "axioms": lambda r: r["evidence"]["roots"][0]["axioms"].append("sorryAx"),
            "evidence.roots": lambda r: r["evidence"]["roots"].pop(),
            "position": lambda r: r["evidence"]["roots"].reverse(),
            "targetProfileSha256": lambda r: r.update(targetProfileSha256="0" * 64),
            "releaseApproved": lambda r: r.update(releaseApproved=0),
            "artifactSha256": lambda r: r["artifactSha256"].pop(artifact),
        }
        for field, change in behavioural.items():
            changed = copy.deepcopy(record)
            change(changed)
            with (
                self.subTest(field),
                self.assertRaisesRegex(ValueError, f"behavioural_statement_changed: .*{field}"),
            ):
                EDITS["changed_fields"](record, changed)


class Corpus(unittest.TestCase):
    def test_frozen_digest_rejects_an_edit(self):
        corpus = CORPUS["load"](RAW, CORPUS["CORPUS_SHA256"])
        self.assertEqual(set(corpus["suites"]), {"claim", "mint", "escrow"})
        with self.assertRaisesRegex(ValueError, "corpus_changed"):
            CORPUS["load"](
                RAW.replace(b"retry is refused", b"retry is accepted"), CORPUS["CORPUS_SHA256"]
            )

    def test_each_identity_must_match(self):
        row = json.loads(RAW)["suites"]["claim"]["statements"][0]
        CORPUS["compare"](row, row)
        for key in ("propositionSha256", "modelSha256", "axioms"):
            with self.subTest(key), self.assertRaisesRegex(ValueError, f"{key}_changed"):
                CORPUS["compare"](row, row | {key: "changed"})

    def test_corpus_covers_the_required_cases(self):
        suites = json.loads(RAW)["suites"].values()
        self.assertEqual(
            {row["category"] for suite in suites for row in suite["statements"]},
            {
                "source-functional",
                "disclosure",
                "progress",
                "failure",
                "native-preservation",
                "composition",
            },
        )
        self.assertEqual(
            {row["kind"] for suite in suites for row in suite["negatives"]},
            CORPUS["NEGATIVE_KINDS"],
        )

    def test_shared_theorems_have_one_identity(self):
        statements = {
            row["declaration"]: row
            for suite in json.loads(RAW)["suites"].values()
            for row in suite["statements"]
        }
        shared = 0
        for name in EDITS["OPERATIONS"]:
            for row in load(name)[0]["evidence"]["roots"]:
                if row["declaration"] in statements:
                    shared += 1
                    for key in ("propositionSha256", "modelSha256", "axioms"):
                        self.assertEqual(
                            row[key], statements[row["declaration"]][key], row["declaration"]
                        )
        self.assertEqual(shared, 7)

    def test_mint_credit_matches_the_retained_profile(self):
        roles = runpy.run_path(str(ROOT / "scripts/proofs/check-mint-proof-profile.py"))["ROLES"]
        rows = {row["declaration"]: row for row in load("mint")[0]["evidence"]["roots"]}
        for role in ("source", "credit"):
            declaration, proposition = roles[role]
            self.assertEqual(rows[declaration]["propositionSha256"], proposition)


if __name__ == "__main__":
    unittest.main()
