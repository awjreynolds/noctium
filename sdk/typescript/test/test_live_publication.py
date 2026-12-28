"""Check the public summary of a live run on a synthetic run, without a ledger or a proof replay."""
from copy import deepcopy
import hashlib
import re
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import replay_corpus as corpus
from replay_evidence import REFUSALS, expected_scenarios
from replay_graph import LIVE_GRAPH_OUTPUTS
import scalar_review
import synthetic_run as synthetic

CHECKER = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
SCALAR = CHECKER["SCALAR"]
OPERATION = synthetic.OPERATION
SUPPLEMENT = b"supplement"


def proof_report():
    provenance = {
        "relatedEvidenceSha256": {"sdk-registry.json": OPERATION["registrySha256"]},
        "sourceSha256": {"contracts/WitnessSource.lean": OPERATION["sourceSha256"]},
        "artifactSha256": {
            "noctium.json": OPERATION["metadataSha256"],
            "bindings/typescript/" + SCALAR["OP"] + ".ts": OPERATION["bindingSha256"],
            SCALAR["OP"] + ".impact.json": OPERATION["planSha256"]}}
    roles = [{"role": role["role"], "provenance": deepcopy(provenance)}
             for role in SCALAR["ROLES"] + SCALAR["NATIVE_ROLES"]]
    return {"operation": SCALAR["OP"], "roles": roles,
            "profile": {"name": CHECKER["PROFILE"], "sha256": OPERATION["targetSha256"]}}


class Publication(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.directory = Path(folder.name)
        (self.directory / "sdk-registry.json").write_text("{}")
        (self.directory / "sdk-supplement.json").write_bytes(SUPPLEMENT)
        self.report = proof_report()
        raw = synthetic.operation_raw()
        supplement = {"REPORT": hashlib.sha256(SUPPLEMENT).hexdigest()}
        for context in (
            synthetic.pinned_operation(CHECKER, raw),
            patch.dict(CHECKER["VERIFY"], verify=lambda operation, directory: self.report),
            patch.object(scalar_review, "verify_source_review", return_value="s" * 64),
            patch.object(CHECKER["runpy"], "run_path", return_value=supplement),
        ):
            context.__enter__()
            self.addCleanup(context.__exit__, None, None, None)
        run = synthetic.summary()
        rows = expected_scenarios(raw, run["finalizedHeads"])
        self.summary = {**run, **CHECKER["check_live"](self.directory, rows),
                        "sdkSupplementSha256": supplement["REPORT"],
                        **{control + "OnBothHosts": True for control in CHECKER["CONTROLS"]}}

    def verify(self, summary, **options):
        return CHECKER["check_publication"](self.directory, summary, **options)

    def refuse(self, reason, change, **options):
        changed = deepcopy(self.summary)
        change(changed)
        with self.assertRaisesRegex(ValueError, reason):
            self.verify(changed, **options)

    def test_a_run_says_that_its_run_part_is_not_signed(self):
        self.verify(self.summary)
        self.assertEqual(self.summary["runReview"], "not signed")
        self.refuse("unexpected live SDK summary: runReview$", lambda run: run.update(runReview="signed"))
        self.refuse("unexpected live SDK summary: missing runReview$", lambda run: run.pop("runReview"))

    def test_an_unsigned_source_part_stops_the_check(self):
        with patch.object(scalar_review, "verify_source_review", side_effect=scalar_review.NotSigned("not signed")), \
                self.assertRaisesRegex(scalar_review.NotSigned, "not signed"):
            self.verify(self.summary)

    def test_only_a_requested_termination_is_claimed(self):
        crash = dict(self.summary, nodeTerminatedAfterAcceptance=True)
        self.verify(crash, terminated=True)
        for summary, terminated in ((crash, False), (self.summary, True),
                                    *((dict(crash, nodeTerminatedAfterAcceptance=bad), True)
                                      for bad in (False, 1, "true", None))):
            reason = ("extra fields" if not terminated else "missing nodeTerminatedAfterAcceptance"
                      if summary is self.summary else "nodeTerminatedAfterAcceptance") + "$"
            with self.subTest(terminated=terminated), self.assertRaisesRegex(ValueError, reason):
                self.verify(summary, terminated=terminated)

    def test_every_claim_is_required_and_exact(self):
        for control in (*CHECKER["CONTROLS"], *REFUSALS):
            for bad in (False, 1, "true", None):
                self.refuse(f"unexpected live SDK summary: {control}OnBothHosts$",
                            lambda run, bad=bad: run.update({control + "OnBothHosts": bad}))
            self.refuse(f"unexpected live SDK summary: missing {control}OnBothHosts$", lambda run: run.pop(control + "OnBothHosts"))
        for field, value in (("private", "private-marker"), ("releaseApproved", 0),
                             ("localnetProjectionSha256", "0" * 64), ("sourceReviewSha256", "0" * 64)):
            self.refuse("unexpected live SDK summary: " + ("extra fields" if field == "private" else field) + "$", lambda run: run.update({field: value}))

    def test_another_build_is_refused(self):
        def pin(name, value="0" * 64, member=None):
            def change(run):
                run["buildSha256"][name] = value
                if member:
                    run["buildSha256"]["installedFiles"][member] = value
            return change

        graph = "unexpected live SDK application graph: "
        for name in LIVE_GRAPH_OUTPUTS:
            self.refuse(graph + re.escape(name) + "$", pin(name))
        for name in corpus.REPLAY_WORKERS:
            self.refuse("unexpected SDK replay worker", pin(name))
        self.refuse(graph + r"typescript/dist/transaction-host\.js$", pin("transactionHost", member="typescript/dist/transaction-host.js"))
        self.refuse("unexpected SDK replay Node adapter", pin("nodeAdapter", member="node/transaction.mjs"))
        self.refuse("unexpected browser adapter", pin("browserAdapter"))
        for name in ("scalarDevelopmentEdition", "sdkBoundaryReport", "browserController", "proofParameters"):
            self.refuse(f"invalid SDK audit corpus: {name}$", pin(name))
        for reason, change in (("build fields", lambda run: run["buildSha256"].pop("nodeRunner")),
                       ("chunk count", lambda run: run["buildSha256"].update(nodeContractRequest="1" * 64))):
            self.refuse(f"invalid SDK audit corpus: {reason}$", change)
        self.refuse("invalid SDK archive or installed files: inventory$", lambda run: run["buildSha256"]["installedFiles"].pop("LICENSE"))
        [chunk, _] = [name for name in LIVE_GRAPH_OUTPUTS if name.startswith("web/chunk-")]

        def rename(run):
            run["buildSha256"]["web/chunk-01234567.js"] = run["buildSha256"].pop(chunk)

        self.refuse(graph + "output names$", rename)

    def test_another_operation_or_other_heights_are_refused(self):
        self.refuse("unexpected development operation profile",
                    lambda run: run["operationProfile"].update(entrypointIndex=1))
        self.refuse("invalid ScalarWitness finality evidence: inclusion height$",
                    lambda run: run["finalizedHeads"]["normal"].update(node=["7", "8", "9"]))

    def test_heights_that_the_scenario_forbids_are_refused(self):
        raw, heads = synthetic.operation_raw(), self.summary["finalizedHeads"]
        for scenario, values in (("normal", ["8", "8", "8"]), ("normal", ["8", "7", "9"]),
                                 ("dropped", ["8", "8", "9"]), ("dropped", ["9", None, "8"])):
            for host in synthetic.HOSTS:
                changed = deepcopy(heads)
                changed[scenario][host] = values
                with (
                    self.subTest(host=host, values=values),
                    self.assertRaisesRegex(ValueError, "wrong receipt heights"),
                ):
                    expected_scenarios(raw, changed)
        for missing in ({"normal": heads["normal"]}, {**heads, "dropped": {"node": heads["dropped"]["node"]}}):
            with self.assertRaisesRegex(ValueError, "missing replay"):
                expected_scenarios(raw, missing)

    def test_followup_receipts_cover_distinct_chains(self):
        followups = self.summary["followupReceipts"]
        self.assertEqual(corpus.followup_fields(self.summary), {"followupReceipts": followups})
        genesis = corpus.FINALITY["GENESIS"]
        for change, text in (
            (
                {"transactionId": followups["dropped"]["browser"]["transactionId"]},
                "invalid SDK audit corpus: followup transactions$",
            ),
            (
                {"extrinsicHash": followups["dropped"]["browser"]["extrinsicHash"]},
                "invalid SDK audit corpus: followup extrinsics$",
            ),
            (
                {"blockHash": genesis, "finalizedHash": genesis},
                "invalid ScalarWitness finality evidence: finalized block hash$",
            ),
            ({"private": "private-marker"}, "invalid ScalarWitness finality evidence: receipt fields$"),
        ):
            changed = deepcopy(self.summary)
            changed["followupReceipts"]["normal"]["node"].update(change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, text):
                corpus.followup_fields(changed)
        for rows, text in (
            ({"node": followups["normal"]["node"]}, "invalid SDK audit corpus: followup hosts$"),
            ({**followups["normal"], "extra": {}}, "invalid SDK audit corpus: followup hosts$"),
            (
                {**followups["normal"], "node": followups["normal"]["browser"]},
                "invalid ScalarWitness finality evidence: second call address$",
            ),
        ):
            with self.assertRaisesRegex(ValueError, text):
                corpus.followup_fields({**self.summary, "followupReceipts": {**followups, "normal": rows}})

    def test_the_build_identity_names_exactly_the_public_inputs(self):
        import inspect
        import replay_build

        source = inspect.getsource(replay_build.build_identity)
        named = {name for name in corpus.PUBLIC | corpus.REPLAY_BOOTSTRAP.keys() if f'"{name}"' in source}
        self.assertEqual(named, {name for name in corpus.PUBLIC if not name.startswith("web/")}
                         | corpus.REPLAY_BOOTSTRAP.keys())


if __name__ == "__main__":
    unittest.main()
