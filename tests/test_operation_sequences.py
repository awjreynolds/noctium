#!/usr/bin/env python3
"""Check the sequence comparison and revision report without Lean or Rust."""

import copy
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
RUN = runpy.run_path(str(ROOT / "tests/operation-sequences/sequences.py"))
REVISIONS = runpy.run_path(str(ROOT / "scripts/proofs/compare-policy-revisions.py"))
RAW = RUN["SEQUENCES"].read_bytes()
FIXTURE = RUN["load"](RAW, RUN["SEQUENCES_SHA256"])


def rows(name):
    return [copy.deepcopy(step["expected"]) for step in FIXTURE["operations"][name]["steps"]]


def reload(change):
    fixture = copy.deepcopy(FIXTURE)
    change(fixture)
    raw = json.dumps(fixture).encode()
    return RUN["load"](raw, RUN["sha"](raw))


def traced(accepted=True, **fields):
    refused = {} if accepted else {"refusedBy": "circuit"}
    row = {"call": "PrivateClaim.claim", "accepted": accepted, "refusedBy": None, "at": None}
    return {**row, "groups": [["16", "1"], ["145"]], **refused, **fields}


def source_state(record, source, recorded, current, pending):
    """Return why a recorded source may differ from the file, or None when they are equal."""
    if recorded == current:
        return None
    rows = [row for row in pending if row["record"] == record]
    if len(rows) != 1 or not rows[0]["step"].strip() or source not in rows[0]["reason"]:
        raise ValueError(f"{record}: {source} changed, and no open step names it")
    return f"{record}: {source} changed. Open step {rows[0]['step']}: {rows[0]['reason']}"


class SourcePins(unittest.TestCase):
    def test_tracked_sources_are_current_or_a_named_open_step(self):
        pending = json.loads((ROOT / "docs/compatibility/pending-evidence.json").read_text())["pending"]
        for name, operation in RUN["OPERATIONS"].items():
            with self.subTest(operation=name):
                record, source = FIXTURE["operations"][name]["record"], operation["source"]
                recorded = json.loads((ROOT / record).read_text())["sourceSha256"][source]
                current = RUN["sha"]((ROOT / source).read_bytes())
                if state := source_state(record, source, recorded, current, pending):
                    print(state)

    def test_a_changed_source_needs_its_own_open_step(self):
        row = {"record": "policy.json", "step": "R6-f", "reason": "Claim.lean differs. Renew it."}
        self.assertIsNone(source_state("policy.json", "Claim.lean", "a", "a", []))
        state = source_state("policy.json", "Claim.lean", "a", "b", [row])
        self.assertIn("Open step R6-f", state)
        for pending in ([], [row | {"record": "other.json"}], [row | {"step": " "}],
                        [row | {"reason": "Token.lean differs."}]):
            with self.subTest(pending=pending), self.assertRaisesRegex(ValueError, "no open step"):
                source_state("policy.json", "Claim.lean", "a", "b", pending)

    def test_stale_last_source_stops_before_any_replay(self):
        fixture = copy.deepcopy(FIXTURE)
        source = RUN["OPERATIONS"]["claim"]["source"]
        scope = RUN["main"].__globals__
        with tempfile.NamedTemporaryFile("w", suffix=".json") as record:
            json.dump({"sourceSha256": {source: RUN["sha"]((ROOT / source).read_bytes())}}, record)
            record.flush()
            for name in ("claim", "mint"):
                fixture["operations"][name]["record"] = record.name
            self.refuse_mint(scope, fixture)

    def refuse_mint(self, scope, fixture):
        with patch.dict(scope, load=lambda *_: fixture, Runner=self.fail_if_started):
            with patch("sys.argv", ["sequences.py", "claim", "mint"]):
                with self.assertRaisesRegex(ValueError, "source_pin: mint"):
                    RUN["main"]()

    def fail_if_started(self, *_):
        self.fail("started replay before checking every selected source")


class Traces(unittest.TestCase):
    def test_each_field_of_a_call_is_compared(self):
        plan = [[traced()], [traced(accepted=False)]]
        self.assertIsNone(RUN["trace_divergence"](plan, copy.deepcopy(plan)))
        for field, value in [
            ("groups", [["16", "1"], ["146"]]),
            ("groups", [["16"], ["1", "145"]]),
            ("groups", None),
            ("refusedBy", "ledger"),
            ("at", 5),
            ("accepted", True),
        ]:
            native = copy.deepcopy(plan)
            native[1][0][field] = value
            found = RUN["trace_divergence"](plan, native)
            self.assertEqual(found, {"step": 2, "call": "PrivateClaim.claim", "field": field})

    def test_both_sides_must_trace_the_same_calls(self):
        with self.assertRaisesRegex(ValueError, "trace_step_count"):
            RUN["trace_divergence"]([[traced()]], [])
        with self.assertRaisesRegex(ValueError, "trace_calls"):
            RUN["trace_divergence"]([[traced()]], [[traced(call="PrivateClaim.other")]])

    def test_a_pinned_call_needs_its_verdict_and_instructions(self):
        steps = [[traced(accepted=False)], [traced()], *[[traced(accepted=False)]] * 3]
        pinned = RUN["pinned_traces"]("claim", steps)
        self.assertEqual([row["fixtureStep"] for row in pinned], [2, 5])
        for step, change, problem in [
            (1, {"accepted": False}, "traced_verdict"),
            (4, {"groups": None}, "traced_groups"),
        ]:
            changed = copy.deepcopy(steps)
            changed[step][0].update(change)
            with self.assertRaisesRegex(ValueError, problem):
                RUN["pinned_traces"]("claim", changed)

    def test_every_call_is_pinned_accepted_and_refused_where_it_can_be(self):
        pinned = json.loads(RUN["TRACES"].read_bytes())
        self.assertEqual(pinned.keys(), RUN["TRACED"].keys())
        for name, operation in RUN["TRACED"].items():
            verdicts = {}
            for row in pinned[name]["calls"]:
                silent = row["call"].endswith(".computeAccountId")
                self.assertEqual(row["groups"] == [], silent)
                verdicts.setdefault(row["call"], {})[row["fixtureStep"]] = row["accepted"]
            expected = {
                call: {
                    step: verdict
                    for step, verdict in zip(steps, (True, False), strict=True)
                    if step
                }
                for call, steps in operation["traced"].items()
            }
            self.assertEqual(verdicts, expected)

    def test_every_token_entrypoint_is_traced(self):
        listed = FIXTURE["operations"]["mint"]["contracts"][RUN["TOKEN"]]
        entrypoints = {f"{RUN['TOKEN']}.{name}" for name in sum(listed.values(), [])}
        traced = {call for name in ("mint", "token") for call in RUN["TRACED"][name]["traced"]}
        self.assertEqual(traced, entrypoints)

    def test_a_changed_retained_file_is_reported(self):
        pinned = json.loads(RUN["TRACES"].read_bytes())
        RUN["retain"](RUN["TRACES"], pinned, False, "retained_trace_changed")
        pinned["claim"]["calls"][0]["groups"][0][0] += "1"
        with self.assertRaisesRegex(ValueError, "retained_trace_changed: claim"):
            RUN["retain"](RUN["TRACES"], pinned, False, "retained_trace_changed")


class Fixture(unittest.TestCase):
    def test_an_edited_expectation_needs_a_new_digest(self):
        with self.assertRaisesRegex(ValueError, "sequences_changed"):
            RUN["load"](RAW.replace(b'"17"', b'"18"', 1), RUN["SEQUENCES_SHA256"])

    def test_expectations_must_follow_the_policy_model(self):
        def change(fixture):
            fixture["operations"]["mint"]["steps"][2]["expected"]["supply"] = "7"

        with self.assertRaisesRegex(ValueError, "policy_model_differs: mint"):
            reload(change)

    def test_a_policy_which_admits_nothing_fails_progress(self):
        def change(fixture):
            row = fixture["operations"]["escrow"]
            row["steps"] = row["steps"][:3]

        with self.assertRaisesRegex(ValueError, "no_accepted_call: escrow"):
            reload(change)

    def test_a_policy_which_refuses_nothing_fails(self):
        def change(fixture):
            row = fixture["operations"]["mint"]
            row["steps"] = row["steps"][:1]

        with self.assertRaisesRegex(ValueError, "no_refusal: mint"):
            reload(change)

    def test_approval_wording_is_refused(self):
        with self.assertRaisesRegex(ValueError, "sequences_claim_approval"):
            reload(lambda fixture: fixture.update(status="approved"))

    def test_mint_rows_match_the_earlier_public_corpus(self):
        corpus = json.loads((ROOT / "tests/fixtures/mint-sequence.json").read_bytes())["steps"]
        steps = FIXTURE["operations"]["mint"]["steps"]
        self.assertEqual(
            [
                (row["amount"], str(row["requestedEpoch"]), row["accepted"], row["supply"])
                for row in corpus
            ],
            [
                (*step["inputs"].values(), step["expected"]["accepted"], step["expected"]["supply"])
                for step in steps
            ],
        )

    def test_private_inputs_match_the_policy_records(self):
        for name, row in FIXTURE["operations"].items():
            record = json.loads((ROOT / row["record"]).read_bytes())
            self.assertEqual(record["operation"], row["operation"])
            if name == "escrow":
                private = {"childOpening", *record["scope"]["visibility"]["private"]}
            else:
                listed = record["scope"]["operation"]["inputs"]
                private = {item["name"] for item in listed if item["visibility"] == "private"}
            used = set(row["steps"][0]["inputs"])
            self.assertEqual(set(row["private"]), private & used, name)


class Coverage(unittest.TestCase):
    def setUp(self):
        self.contracts = {"Vault": {"covered": ["release"], "notCovered": ["view"]}}

    def test_every_entrypoint_is_listed_once(self):
        RUN["check_coverage"](self.contracts, {"Vault": ["view", "release"]})
        cases = {
            "omitted_entrypoint: Vault: drain": {"Vault": ["release", "view", "drain"]},
            "unknown_entrypoint: Vault: view": {"Vault": ["release"]},
            "unknown_contract: Vault": {},
        }
        for message, inventory in cases.items():
            with self.subTest(message), self.assertRaisesRegex(ValueError, message):
                RUN["check_coverage"](self.contracts, inventory)
        self.contracts["Vault"]["covered"].append("view")
        with self.assertRaisesRegex(ValueError, "duplicate_entrypoint: Vault"):
            RUN["check_coverage"](self.contracts, {"Vault": ["view", "release"]})


class Comparison(unittest.TestCase):
    def setUp(self):
        self.policy = rows("mint")
        self.observed = {"source": rows("mint"), "native": rows("mint")}

    def label(self, policy=None, changed=False):
        return RUN["classify"](self.policy, policy or self.policy, self.observed, changed)

    def test_each_cause_has_its_own_label(self):
        self.assertEqual(self.label(), ["match"])
        self.assertEqual(self.label(changed=True), ["equivalent-variant"])
        altered = rows("mint")
        altered[1]["accepted"] = True
        self.assertEqual(self.label(altered), ["policy-change"])
        for boundary in self.observed:
            with self.subTest(boundary):
                self.observed[boundary][2]["supply"] = "7"
                self.assertEqual(self.label(changed=True), ["implementation-change"])
                self.assertEqual(self.label(altered), ["policy-change", "implementation-change"])
                self.observed[boundary] = rows("mint")

    def test_matching_changes_on_both_sides_are_both_reported(self):
        altered = rows("mint")
        altered[2]["supply"] = "7"
        self.observed = {"source": altered, "native": altered}
        self.assertEqual(self.label(altered), ["policy-change", "implementation-change"])

    def test_malformed_output_is_an_infrastructure_error(self):
        def short(trace):
            trace.pop()

        def wrong_type(trace):
            trace[0]["accepted"] = 1

        def extra(trace):
            trace[0]["secret"] = "1"

        for change in (short, wrong_type, extra):
            with self.subTest(change.__name__):
                self.observed["native"] = rows("mint")
                change(self.observed["native"])
                with self.assertRaisesRegex(RUN["Infrastructure"], "native: malformed trace"):
                    self.label()

    def test_the_earliest_call_wins_across_boundaries(self):
        self.observed["source"][4]["supply"] = "1"
        self.observed["native"][1]["memos"] = "9"
        self.assertEqual(
            RUN["divergence"](self.policy, self.observed),
            {"step": 2, "field": "memos", "policy": "1", "source": "1", "native": "9"},
        )


class Reduction(unittest.TestCase):
    def run_candidates(self, fails):
        return lambda candidates: [fails(candidate) for candidate in candidates]

    def test_only_needed_calls_remain(self):
        def fails(steps):
            if "b" in steps and "e" in steps[steps.index("b") :]:
                return {"step": steps.index("e") + 1, "field": "supply"}
            return None

        kept = RUN["reduce_sequence"](
            list("abcdef"), {"step": 5, "field": "supply"}, self.run_candidates(fails)
        )
        self.assertEqual(kept, [1, 4])

    def test_a_different_failure_does_not_replace_the_first(self):
        def fails(steps):
            full = steps == list("ab")
            return {"step": len(steps), "field": "supply" if full else "accepted"}

        kept = RUN["reduce_sequence"](
            list("ab"), {"step": 2, "field": "supply"}, self.run_candidates(fails)
        )
        self.assertEqual(kept, [0, 1])


class RetainedFailures(unittest.TestCase):
    def setUp(self):
        self.failures = json.loads(RUN["FAILURES"].read_bytes())

    def test_each_failure_starts_from_the_pinned_state(self):
        self.assertEqual(set(self.failures), set(FIXTURE["operations"]))
        for name, failure in self.failures.items():
            row = FIXTURE["operations"][name]
            with self.subTest(name):
                self.assertEqual(failure["sequencesSha256"], RUN["SEQUENCES_SHA256"])
                self.assertEqual(failure["initial"], row["initial"])
                steps = [
                    row["steps"][item["fixtureStep"] - 1] for item in failure["reducedSequence"]
                ]
                policy = RUN["expect"](FIXTURE, name, [step["inputs"] for step in steps])
                self.assertEqual([item["policy"] for item in failure["reducedSequence"]], policy)
                observed = {
                    side: [item[side] for item in failure["reducedSequence"]]
                    for side in ("source", "native")
                }
                first = RUN["divergence"](policy, observed)
                self.assertEqual(first, failure["firstDivergence"])
                self.assertEqual(first["step"], len(steps))
                self.assertLess(len(steps), failure["fullSequence"]["firstDivergence"]["step"])

    def test_private_inputs_are_redacted(self):
        for name, failure in self.failures.items():
            for item in failure["reducedSequence"]:
                original = FIXTURE["operations"][name]["steps"][item["fixtureStep"] - 1]["inputs"]
                for key, value in item["inputs"].items():
                    private = key in FIXTURE["operations"][name]["private"]
                    self.assertEqual(value, "<private>" if private else original[key], key)
                private = FIXTURE["operations"][name]["private"]
                self.assertEqual(RUN["redact"](original, private), item["inputs"])


class RevisionReport(unittest.TestCase):
    CLAIM = "PrivateClaim.claim"
    RECORD = "docs/development/private-claim-policy-candidate.json"

    def compare(self, path=None, change=None):
        def read(name):
            file = ROOT / name
            return file.read_bytes() if file.exists() else None

        def changed(name):
            raw = read(name)
            if name != path:
                return raw
            value = change(json.loads(raw)) if name.endswith(".json") else change(raw)
            return (
                value
                if value is None
                else json.dumps(value).encode()
                if name.endswith(".json")
                else value
            )

        return REVISIONS["compare"](read, changed)

    def edit(self, change):
        def apply(record):
            change(record)
            return record

        return self.compare(self.RECORD, apply)

    def assert_invalidated(self, report, categories, operations=(CLAIM,)):
        self.assertEqual(report["invalidatedApprovals"], sorted(operations))
        for name in operations:
            row = report["operations"][name]
            self.assertEqual(row["changed"], categories)
            self.assertFalse(row["earlierApprovalReusable"])
            self.assertNotEqual(*row["approvalSubject"].values())

    def test_reformatting_changes_nothing(self):
        report = self.edit(lambda record: None)
        self.assertEqual(report["invalidatedApprovals"], [])
        self.assertFalse(any(row["changed"] for row in report["operations"].values()))

    def test_each_record_part_has_its_own_category(self):
        cases = {
            "observer": [
                lambda r: r["scope"]["observers"]["source"].update(audience="the host operator"),
                lambda r: r["scope"]["operation"]["inputs"][3].update(visibility="public"),
            ],
            "premise": [
                lambda r: r["scope"]["enabledWhen"].append("no call is eligible"),
                lambda r: r["assumptions"].pop(),
            ],
            "policy": [
                lambda r: r["scope"]["refusedTransitions"].pop(),
                lambda r: r["scope"]["exclusions"].pop(),
                lambda r: r.update(unlisted="value"),
            ],
            "coverage": [lambda r: r["scope"]["operation"]["inputs"].pop(0)],
            "statement": [
                lambda r: r["evidence"]["roots"][0].update(propositionSha256="0" * 64),
                lambda r: r["evidence"]["roots"][0]["axioms"].append("sorryAx"),
                lambda r: r["evidence"]["roots"].reverse(),
                lambda r: r["evidence"]["roots"].pop(),
            ],
            "artifact": [
                lambda r: r["artifactSha256"].update({"noctium.json": "0" * 64}),
                lambda r: r["evidence"]["roots"][0].update(modelSha256="0" * 64),
                lambda r: r.update(targetProfileSha256="0" * 64),
            ],
        }
        for category, changes in cases.items():
            for index, change in enumerate(changes):
                with self.subTest(category=category, index=index):
                    report = self.edit(change)
                    found = report["operations"][self.CLAIM]["changed"]
                    self.assertIn(category, found)
                    allowed = {
                        ("coverage", 0): ["observer", "coverage"],
                        ("statement", 3): ["statement", "artifact"],
                    }
                    self.assert_invalidated(report, allowed.get((category, index), [category]))

    def test_a_source_edit_is_found_when_the_record_is_not_updated(self):
        source = "examples/PrivateClaim.lean"
        report = self.compare(source, lambda raw: raw + b"\n")
        self.assert_invalidated(report, ["artifact"])
        self.assertEqual(report["operations"][self.CLAIM]["recordOutOfDate"], [f"source.{source}"])

    def test_an_added_entrypoint_and_a_removed_record_change_coverage(self):
        def change(fixture):
            fixture["operations"]["claim"]["contracts"]["PrivateClaim"]["notCovered"].append(
                "drain"
            )
            return fixture

        report = self.compare("tests/operation-sequences/sequences.json", change)
        self.assert_invalidated(report, ["coverage"])
        self.assert_invalidated(self.compare(self.RECORD, lambda _: None), ["coverage"])

    def test_the_sdk_registry_covers_every_sdk_operation(self):
        def change(reviews):
            reviews["registrySha256"] = "0" * 64
            return reviews

        path = "docs/development/sdk-policy-reviews.json"
        operations = json.loads((ROOT / path).read_bytes())["operations"]
        self.assert_invalidated(self.compare(path, change), ["coverage"], sorted(operations))

    def test_an_approval_claim_grants_nothing(self):
        report = self.edit(lambda r: r.update(releaseApproved=True, status="approved"))
        self.assertEqual(report["operations"][self.CLAIM]["changed"], ["approval"])
        self.assertEqual(report["invalidatedApprovals"], [])
        self.assertIs(report["releaseApproved"], False)
        self.assertIs(report["independentPolicyReviewVerified"], False)


if __name__ == "__main__":
    unittest.main()
