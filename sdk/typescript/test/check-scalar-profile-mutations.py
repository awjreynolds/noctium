"""Negative controls for a freshly replayed SDK operation report."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import sys
import unittest

import scalar_review
import synthetic_run as synthetic

checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))


def operation_of(report):
    """Read the operation from the proofs, so that no run has to supply it."""
    provenance = report["roles"][0]["provenance"]
    artifacts = provenance["artifactSha256"]
    return {**synthetic.OPERATION, "registrySha256": provenance["relatedEvidenceSha256"]["sdk-registry.json"],
            "sourceSha256": provenance["sourceSha256"]["contracts/WitnessSource.lean"],
            "targetSha256": report["profile"]["sha256"], "metadataSha256": artifacts["noctium.json"],
            "bindingSha256": artifacts["bindings/typescript/" + report["operation"] + ".ts"],
            "planSha256": artifacts[report["operation"] + ".impact.json"]}


class Profile(unittest.TestCase):
    def setUp(self):
        self.report = json.loads(profile)
        operation = operation_of(self.report)
        pinned = synthetic.pinned_operation(checker, synthetic.operation_raw(operation))
        self.operation_pin = pinned.__enter__()
        self.addCleanup(pinned.__exit__, None, None, None)
        heads = synthetic.summary()["finalizedHeads"]
        self.rows = checker["expected_scenarios"](synthetic.operation_raw(operation), heads)
        subject = scalar_review.source_subject(self.report, checker["REPORT_PIN"], self.operation_pin, registry)
        self.review = {**synthetic.SOURCE_PART, **subject}

    def test_source_review_requires_the_exact_generated_operation(self):
        raw = synthetic.operation_raw(operation_of(self.report))
        check = checker["checked_operation_subject"]
        self.assertEqual(check(self.report, registry, raw)["operationProfileSha256"], self.operation_pin)
        with self.assertRaisesRegex(ValueError, "unexpected development operation profile"):
            check(self.report, registry, raw + b" ")
        crossed = synthetic.operation_raw({**operation_of(self.report), "bindingSha256": "0" * 64})
        with synthetic.pinned_operation(checker, crossed), self.assertRaisesRegex(ValueError, "crossed SDK identity"):
            check(self.report, registry, crossed)

    def check_live(self, rows, **changes):
        with synthetic.signed_parts({**self.review, **changes}):
            return checker["check_live"](directory, rows)

    def test_the_signed_report_and_both_scenarios_fit(self):
        result = self.check_live(self.rows)
        self.assertIs(result["releaseApproved"], False)
        self.assertEqual((result["scope"], result["runReview"]), ("development-replay", "not signed"))
        outcome, height = "wrong localnet outcome", "invalid finalized height"
        for field, value, text in (
            ("privateCommitsPerCall", True, outcome),
            ("privateCommitsPerCall", 2, outcome),
            ("extra", "unreviewed", "unexpected public field"),
            ("browserFinalizedHeight", "0", height),
            ("nodeFinalizedHeight", "08", height),
            ("recovered", False, outcome),
            ("nodeFinalizedHeight", str(2**64), height),
            ("droppedAcknowledgement", True, outcome),
            ("contractStateSha256", "0" * 64, outcome),
        ):
            changed = deepcopy(self.rows)
            changed[0][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, text):
                self.check_live(changed)
        count = "expected normal and dropped acknowledgement scenarios"
        for changed, text in (
            (self.rows[:1], count),
            (self.rows[::-1], outcome),
            (self.rows + self.rows, count),
        ):
            with self.assertRaisesRegex(ValueError, text):
                self.check_live(changed)

    def test_a_start_needs_a_signature_of_this_report(self):
        with synthetic.signed_parts(synthetic.UNSIGNED), \
                self.assertRaisesRegex(scalar_review.NotSigned, "source part"):
            checker["check_live"](directory, self.rows)
        for field, value, reason in (
            ("proofProfileSha256", "0" * 64, "does not cover"), ("policy", "all-outcomes", "does not cover"),
            ("operationProfileSha256", "0" * 64, "does not cover"), ("modelSha256", {}, "does not cover"),
            ("entrypointIndex", 1, "another entrypoint"), ("releaseApproved", True, "unknown state"),
        ):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, reason):
                self.check_live(self.rows, **{field: value})
        sources = self.review["sourceSha256"]
        name = min(sources)
        with self.assertRaisesRegex(ValueError, "covers another " + name):
            self.check_live(self.rows, sourceSha256={**sources, name: "0" * 64})
        changed = deepcopy(self.report)
        changed["roles"][1]["provenance"]["modelSha256"] = "0" * 64
        with synthetic.signed_parts(self.review), self.assertRaisesRegex(ValueError, "does not cover"):
            checker["reviewed_policy"](changed, registry)

    def test_crossed_identity(self):
        for index in range(4):
            changed = deepcopy(self.report)
            changed["roles"][index]["provenance"]["artifactSha256"]["noctium.json"] = "0" * 64
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, "crossed SDK identity"):
                checker["compare"](changed, self.rows)
        changed = deepcopy(self.report)
        changed["roles"][2:] = changed["roles"][2:][::-1]
        with self.assertRaisesRegex(ValueError, "missing role"):
            checker["compare"](changed, self.rows)

    def test_changed_role(self):
        render = checker["SCALAR"]["PROFILE"]["render_json"]
        self.assertEqual(render(self.report).encode(), profile)
        for mutation in ("omit", "swap", "observer", "premise", "artifact", "approval"):
            changed = deepcopy(self.report)
            roles = changed["roles"]
            if mutation == "omit":
                roles.pop()
            elif mutation == "swap":
                roles[2]["proofDeclaration"] = roles[3]["proofDeclaration"]
            elif mutation == "observer":
                roles[1]["policyDeclaration"] = "all-outcomes"
            elif mutation == "premise":
                roles[2]["policyNormalizedProposition"] = "True"
            elif mutation == "artifact":
                roles[0]["provenance"]["artifactSha256"]["noctium.json"] = "0" * 64
            else:
                changed["gates"][-1].update(status="checked", repairAction=None)
            with self.subTest(mutation=mutation), synthetic.signed_parts(self.review), \
                    self.assertRaisesRegex(ValueError, "does not cover"):
                checker["reviewed_policy"](changed, registry)


if __name__ == "__main__":
    path = Path(sys.argv.pop(1))
    directory = path.parent
    profile = path.read_bytes()
    registry = (directory / "sdk-registry.json").read_bytes()
    unittest.main()
