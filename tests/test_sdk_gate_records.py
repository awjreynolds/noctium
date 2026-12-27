"""Close one SDK gate with a pinned record. Every record here is synthetic test data."""
import copy
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
COVERAGE = runpy.run_path(str(ROOT / "scripts/proofs/sdk-operation-coverage.py"))
GATES = COVERAGE["GATES"]
CHECK = GATES["check"]
ENCODED = COVERAGE["SDK"]["encoded"]
DIGEST = COVERAGE["SDK"]["digest"]
GATE_NAMES = ("policy-review", "processor", "host", "deployment")
FIRST, SECOND = "TypedWitness.PairWitness.claim", "TypedWitness.PairCaller.forward"
DOMAIN = "synthetic: every admitted input"
LEAN = "synthetic/Processor.lean"


def subject(operation):
    """Synthetic open gates, current identities and validated receipt digests."""
    return {"gates": {gate: f"Synthetic requirement for {gate}." for gate in GATE_NAMES},
            "identity": {"sourceSha256": "1" * 64, "registrySha256": "2" * 64,
                         "targetProfile": {"name": "synthetic", "sha256": "3" * 64},
                         "proofProfileSha256": DIGEST(operation.encode()),
                         "verifierKeySha256": DIGEST(b"key" + operation.encode()), "genesis": "4" * 64},
            "receipts": set()}


class GateRecords(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.subjects = {op: subject(op) for op in (FIRST, SECOND)}
        for pattern in GATES["HOST_SOURCES"]:
            self.write(pattern.replace("**", "nested").replace("*", "synthetic"), b"synthetic host source")

    def write(self, name, raw):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        return DIGEST(raw)

    def record(self, gate, basis, scope, evidence, operation=FIRST):
        current = self.subjects[operation]
        identity = copy.deepcopy(current["identity"])
        if gate == "host":
            identity["hostSourceSha256"] = GATES["host_source_digest"](self.root)
        return {"operation": operation, "gate": gate, "requirement": current["gates"][gate], "basis": basis,
                "scope": scope, "claim": "Synthetic claim.", "excludes": ["Synthetic exclusion."],
                "identity": identity,
                "evidence": {name: self.write(name, raw) for name, raw in evidence.items()}}

    def deployment(self, operation=FIRST):
        name = f"synthetic/{operation}.json"
        record = self.record("deployment", "finalized-receipts", {"network": "localnet"},
                             {name: ENCODED({"synthetic": operation})}, operation)
        self.subjects[operation]["receipts"].add(record["evidence"][name])
        return record

    def host(self):
        ran = {key: self.subjects[FIRST]["identity"][key] for key in ("genesis", "verifierKeySha256", "targetProfile")}
        ran.update(operation=FIRST, status="passed", results=[{"status": "passed"}], hostSourceSha256=GATES["host_source_digest"](self.root))
        paths = {host: f"synthetic/{host}.json" for host in ("chrome", "node")}
        return self.record("host", "host-runs", {"network": "localnet", "hosts": paths},
                           {path: ENCODED({**ran, "host": host}) for host, path in paths.items()})

    def statement(self, gate, basis, fields):
        document = {"operation": FIRST, "gate": gate, "basis": basis, "domain": DOMAIN,
                    "proofProfileSha256": self.subjects[FIRST]["identity"]["proofProfileSha256"], **fields}
        return self.record(gate, basis, {"domain": DOMAIN},
                           {"synthetic/statement.json": ENCODED(document), LEAN: b"-- synthetic"})

    def review(self, **changes):
        return self.statement("policy-review", "outside-review", {
            "accepted": True, "by": "synthetic outside reviewer", "role": "independent-outside-reviewer", **changes})

    def decision(self, **changes):
        return self.statement("processor", "owner-trust-decision", {
            "accepted": True, "by": GATES["OWNER"], "role": "owner", **changes})

    def proof(self, **changes):
        return self.statement("processor", "kernel-proof", {"proofs": [{
            "declaration": "Synthetic.processor", "proposition": "True", "axioms": ["propext"],
            "source": LEAN, **changes}]})

    def check(self, *records, **header):
        raw = ENCODED({"schemaVersion": 1, "releaseApproved": False, "records": list(records), **header})
        self.write(GATES["RECORDS"], raw)
        with patch.dict(CHECK.__globals__, RECORDS_PIN=DIGEST(raw)):
            return CHECK(self.root, self.subjects)

    def rejects(self, message, *records, **header):
        with self.assertRaisesRegex(ValueError, message):
            self.check(*records, **header)

    def test_each_accepted_basis_closes_one_gate(self):
        self.assertEqual(self.check(), [])
        for build in (self.deployment, self.host, self.review, self.decision, self.proof):
            with self.subTest(build=build.__name__):
                record = build()
                self.assertEqual(self.check(record), [record])
        both = [self.deployment(), self.deployment(SECOND)]
        self.assertEqual(self.check(*both), both)

    def test_changed_or_missing_evidence(self):
        record = self.deployment()
        name, = record["evidence"]
        self.write(name, b"{}\n")
        self.rejects("differs from reviewed evidence", record)
        (self.root / name).unlink()
        self.rejects("expected a regular file", record)
        self.rejects("names no evidence", {**record, "evidence": {}})
        for path in ("/etc/hosts", "../outside.json", "synthetic//x.json"):
            with self.subTest(path=path):
                self.rejects("leaves the repository", {**record, "evidence": {path: "0" * 64}})

    def test_every_stale_identity(self):
        for build in (self.deployment, self.host):
            record = build()
            for key in record["identity"]:
                with self.subTest(gate=record["gate"], key=key):
                    self.rejects(f"is stale, {key} changed",
                                 {**record, "identity": {**record["identity"], key: "0" * 64}})
                    fewer = {k: v for k, v in record["identity"].items() if k != key}
                    self.rejects("wrong identity fields", {**record, "identity": fewer})

    def test_web_client_change_stales_the_host_record(self):
        self.write("runtime/web/src/client.rs", b"client")
        host = self.host()
        self.write("runtime/web/src/client.rs", b"changed")
        self.rejects("is stale, hostSourceSha256 changed", host)

    def test_failed_or_empty_host_reports_cannot_close_a_gate(self):
        record = self.host()
        path = record["scope"]["hosts"]["chrome"]
        ran = GATES["ART"]["strict_json"]((self.root / path).read_bytes(), path)
        for change in ({"status": "failed"}, {"results": []}, {"results": [{"status": "failed"}]},
                       {"results": [{}]}, {"targetProfile": {"name": "other"}}):
            with self.subTest(change=change):
                record["evidence"][path] = self.write(path, ENCODED({**ran, **change}))
                self.rejects("chrome report", record)

    def test_host_source_change_stales_only_host_records(self):
        host, deployment = self.host(), self.deployment()
        self.write("sdk/node/synthetic.mjs", b"changed host source")
        self.rejects("is stale, hostSourceSha256 changed", host)
        self.assertEqual(self.check(deployment), [deployment])
        (self.root / "sdk/node/synthetic.mjs").unlink()
        self.rejects("no host source matches", host)

    def test_unknown_duplicate_or_misassigned_records(self):
        record = self.deployment()
        self.rejects("duplicate record", record, record)
        self.rejects("unknown operation", {**record, "operation": "Synthetic.other"})
        self.rejects("is stale", {**record, "operation": SECOND})
        self.rejects("is not an open gate", {**record, "gate": "decoded-operation"})
        self.rejects("different requirement", {**record, "gate": "host"})
        self.rejects("different requirement", {**record, "requirement": "Weaker requirement."})
        self.rejects("wrong record fields", {**record, "note": "extra"})
        self.rejects("wrong record fields", {k: v for k, v in record.items() if k != "excludes"})
        for change in ({"claim": " "}, {"excludes": []}, {"excludes": [""]}):
            self.rejects("needs a claim and its exclusions", {**record, **change})
        del self.subjects[FIRST]["gates"]["deployment"]
        self.rejects("is not an open gate", record)

    def test_receipts_from_another_operation(self):
        record, other = self.deployment(), self.deployment(SECOND)
        self.rejects("no settled receipt report", {**record, "evidence": other["evidence"]})

    def test_deployment_only_report_settles_no_call(self):
        settled, deployed = COVERAGE["settled_reports"], COVERAGE["PAIR_FINALITY_PIN"]
        self.assertEqual(settled({"reportSha256": deployed}), set())
        self.assertEqual(settled({"reportSha256": deployed, "composedCall": {"reportSha256": "5" * 64}}), {"5" * 64})

    def test_wider_or_incomplete_scope(self):
        deployment, host = self.deployment(), self.host()
        for record in (deployment, host):
            for network in ("preview", "mainnet", "public", None):
                self.rejects("must be scoped to localnet", {**record, "scope": {**record["scope"], "network": network}})
        self.rejects("unknown scope", {**deployment, "scope": {"network": "localnet", "release": True}})
        self.rejects("has no scope", {**deployment, "scope": "localnet"})
        node = {"node": host["scope"]["hosts"]["node"]}
        self.rejects("for each of", {**host, "scope": {"network": "localnet", "hosts": node}})

    def test_host_report_is_missing_or_for_another_run(self):
        record = self.host()
        hosts = record["scope"]["hosts"]
        self.rejects("chrome report ran a different", {
            **record, "scope": {**record["scope"], "hosts": {**hosts, "chrome": hosts["node"]}}})
        kept = {hosts["chrome"]: record["evidence"][hosts["chrome"]]}
        self.rejects("node report is not in the evidence", {**record, "evidence": kept})
        ran = GATES["ART"]["strict_json"]((self.root / hosts["node"]).read_bytes(), "synthetic")
        for key in ran.keys() - {"results", "status"}:
            with self.subTest(key=key):
                pin = self.write(hosts["node"], ENCODED({**ran, key: "stale"}))
                evidence = {**record["evidence"], hosts["node"]: pin}
                self.rejects("node report ran a different", {**record, "evidence": evidence})

    def test_policy_review_needs_an_outside_reviewer(self):
        self.rejects("not accepted by the independent-outside-reviewer", self.review(by=GATES["OWNER"]))
        self.rejects("not accepted by the independent-outside-reviewer", self.review(role="agent"))
        self.rejects("not accepted by the independent-outside-reviewer", self.review(accepted=False))
        self.rejects("not accepted by the independent-outside-reviewer", self.review(by=""))
        self.rejects("disclaims release sign-off", self.review(releaseApproved=False))
        self.rejects("cannot be closed by agent-review", {**self.review(), "basis": "agent-review"})

    def test_retained_agent_reviews_cannot_close_policy_review(self):
        for name in ("sdk-policy-reviews.json", "sdk-scalar-policy-review.json", "sdk-scalar-run-review.json"):
            path = f"docs/development/{name}"
            with self.subTest(name=name):
                raw = (ROOT / path).read_bytes()
                record = self.review()
                self.write(path, raw)
                self.rejects("needs one outside-review statement", {**record, "evidence": {path: DIGEST(raw)}})
                self.rejects("disclaims release sign-off",
                             {**record, "evidence": {**record["evidence"], path: DIGEST(raw)}})

    def test_processor_needs_a_proof_or_owner_decision(self):
        for basis in ("bounded-comparison", "outside-review", "host-runs"):
            self.rejects(f"cannot be closed by {basis}", {**self.decision(), "basis": basis})
        self.rejects("not accepted by the owner", self.decision(by="synthetic agent"))
        self.rejects("not accepted by the owner", self.decision(accepted="true"))
        self.rejects("unreviewed axiom", self.proof(axioms=["sorryAx"]))
        self.rejects("proof source is not in the evidence", self.proof(source="synthetic/Other.lean"))
        self.rejects("proof source is not in the evidence", self.proof(source="synthetic/statement.json"))
        self.rejects("malformed proof", self.proof(proposition=""))
        self.rejects("lists no proof", self.statement("processor", "kernel-proof", {"comparedCases": 589824}))

    def test_statement_for_another_gate_or_domain(self):
        record = self.decision()
        self.rejects("needs one owner-trust-decision statement", {**record, "scope": {"domain": "every input"}})
        self.rejects("needs a stated domain", {**record, "scope": {"domain": ""}})
        for changed in ({"gate": "policy-review"}, {"operation": SECOND}, {"proofProfileSha256": "0" * 64}):
            with self.subTest(changed=changed):
                self.rejects("needs one owner-trust-decision statement", self.decision(**changed))

    def test_record_file_header_and_pin(self):
        self.rejects("wrong record file header", releaseApproved=True)
        self.rejects("wrong record file header", releaseApproved=0)
        self.rejects("wrong record file header", schemaVersion=True)
        self.rejects("wrong record file header", note="extra")
        self.check()
        path = self.root / GATES["RECORDS"]
        with self.assertRaisesRegex(ValueError, "differs from reviewed evidence"):
            path.write_bytes(path.read_bytes() + b"\n")
            CHECK(self.root, self.subjects)
        path.unlink()
        with self.assertRaisesRegex(ValueError, "expected a regular file"):
            CHECK(self.root, self.subjects)

    def test_retained_record_file_matches_its_pin(self):
        raw = COVERAGE["VERIFY"]["checked"](ROOT / GATES["RECORDS"], GATES["RECORDS_PIN"])
        self.assertIs(GATES["ART"]["strict_json"](raw, GATES["RECORDS"])["releaseApproved"], False)

    def test_closed_gate_leaves_the_findings_and_keeps_its_scope(self):
        ops = COVERAGE["REPORT_DIRS"]
        reviews = {"operation": FIRST, "parts": {"source": "signed", "run": "signed"}, "runs": {"native": "signed"}}
        result = {"operations": [], "reviews": reviews, "reports": {op: {"evidence": {"operation": op, "gates": [
            {"name": gate, "status": "missing", "repairAction": "Synthetic."} for gate in GATE_NAMES]}} for op in ops}}
        gaps = COVERAGE["gaps"]
        before = list(gaps(result))
        self.assertEqual(len(before), 24)
        record = self.deployment()
        after = list(gaps({**result, "gateRecords": [record]}))
        self.assertEqual([gap for gap in before if gap not in after], [(FIRST, "gate/deployment", "Synthetic.")])
        self.assertEqual(len(after), 23)
        line = GATES["describe"](record)
        for words in ("localnet only", "Synthetic exclusion.", "No release approval."):
            self.assertIn(words, line)
        self.assertIn("localnet only on chrome and node", GATES["describe"](self.host()))
        self.assertIn(f"domain {DOMAIN}", GATES["describe"](self.decision()))


if __name__ == "__main__":
    unittest.main()
