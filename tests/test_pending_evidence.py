"""A pending result is unavailable to all evidence consumers."""

from pathlib import Path
import re
import sys
import unittest
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import pending_evidence as evidence


class Pending(unittest.TestCase):
    record = {"record": "report", "step": "R5", "reason": "previous runtime", "digest": "a" * 64}

    def inventory(self, entries, reviewed=None):
        return evidence.partition({"report": "R5"}, {"R5", "R9b"}, {"report": "a" * 64},
                                  reviewed or {}, entries)

    def test_scope_links_name_the_current_lean_sources(self):
        page = ROOT / "docs/review/scope.md"
        note = r"( \(historical digest, refresh pending\))?"
        rows = re.findall(rf"\]\(([^)]+\.lean)\){note} `([0-9a-f]{{64}})`", page.read_text())
        self.assertGreaterEqual(len(rows), 4)
        for link, historical, digest in rows:
            with self.subTest(link=link):
                compare = self.assertNotEqual if historical else self.assertEqual
                compare(evidence.digest((page.parent / link).read_bytes()), digest)

    def test_claim_summary_names_its_recorded_source_artifact_and_export(self):
        record = evidence.read(ROOT / "tests/private-claim-lowering-evidence.json")
        page = (ROOT / "docs/development/private-claim-lowering-proofs.md").read_text()
        paragraph = next(line for line in page.splitlines() if "[qualification summary]" in line)
        self.assertEqual(re.findall(r"`([0-9a-f]{64})`", paragraph),
                         [record[key] for key in ("sourceSha256", "artifactSha256", "proofExportSha256")])

    def test_unlisted_stale_record(self):
        with self.assertRaisesRegex(ValueError, "missing from pending"):
            self.inventory([])

    def test_current_record_cannot_be_pending(self):
        reviewed = {"report": "a" * 64}
        self.assertEqual(self.inventory([], reviewed), {})
        with self.assertRaisesRegex(ValueError, "current record"):
            self.inventory([self.record], reviewed)

    def test_renewal_requires_matching_bytes_and_step(self):
        for change, reason in (({"step": "R9b"}, "wrong renewal"), ({"digest": "b" * 64}, "pending record changed"),
                               ({"reason": ""}, "invalid pending")):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, reason):
                self.inventory([self.record | change])
        with self.assertRaisesRegex(ValueError, "reviewed digest changed"):
            self.inventory([], {"report": "b" * 64})

    def test_a_shared_list_is_open_without_a_digest_and_never_reviewed(self):
        name = "scripts/code_rules/known-hits.json"
        record = self.record | {"record": name}
        row = {key: value for key, value in record.items() if key != "digest"}

        def partition(entries, reviewed, listed):
            return evidence.partition({listed: "R5"}, {"R5", "R9b"}, {listed: "a" * 64}, reviewed, entries)

        self.assertEqual(partition([row], {}, name), {name: row})
        for entries, reviewed, listed, reason in (
                ([], {}, name, "missing from pending"), ([], {name: "a" * 64}, name, "never reviewed"),
                ([record], {}, name, "has no digest"), ([row | {"record": "report"}], {}, "report", "pending record changed"),
                ([row | {"step": "R9b"}], {}, name, "wrong renewal"),
                ([row | {"reason": " "}], {}, name, "invalid pending")):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                partition(entries, reviewed, listed)

    def test_growth_requires_changed_sources(self):
        waiting = self.inventory([self.record])
        evidence.growth({}, waiting, False)
        evidence.growth(waiting, {}, True)
        with self.assertRaisesRegex(ValueError, "grew"):
            evidence.growth({}, waiting, True)

    def test_no_pending_credit(self):
        waiting = self.inventory([self.record])
        row = {"status": "accepted", "id": "row", "evidence": ["report"], "result": {"record": "other"}}
        gate = {"gate": "gate", "operation": "entry", "claim": "claim", "evidence": {"report": "a" * 64}}
        with self.assertRaisesRegex(ValueError, "row credits report"):
            evidence.check_credit({}, waiting, [row], [])
        with self.assertRaisesRegex(ValueError, "gate: claim credits report"):
            evidence.check_credit({}, waiting, [], [gate])

    def test_reviewed_record_cannot_credit_an_unchecked_theorem(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            record = root / "inventory.json"
            record.write_text('{"claims":[{"name":"Reader.accepts"}]}')
            waiting = {"theorem:Reader.accepts": {"step": "R6-i3"}}
            with self.assertRaisesRegex(ValueError, "inventory.json credits theorem:Reader.accepts"):
                evidence.check_reviewed_records(root, [record.name], waiting)
            evidence.check_reviewed_records(root, [record.name], {})

    def test_a_page_must_disclose_each_pending_reference(self):
        waiting = self.inventory([self.record])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            page = root / "page.md"
            page.write_text("[run](report)\n")
            with self.assertRaisesRegex(ValueError, "missing or stale evidence notice"):
                evidence.check_pages(root, ["page.md"], waiting)
            page.write_text(page.read_text() + evidence.notice("page.md") + "\n")
            evidence.check_pages(root, ["page.md"], waiting)
            with self.assertRaisesRegex(ValueError, "missing or stale evidence notice"):
                evidence.check_pages(root, ["page.md"], {})
            page.write_text("[run](report)\n> Current qualification needs evidence from R5.\n"
                            + evidence.notice("page.md") + "\n")
            with self.assertRaisesRegex(ValueError, "missing or stale evidence notice"):
                evidence.check_pages(root, ["page.md"], waiting)

    def test_the_notice_names_the_target_and_no_internal_step(self):
        target = evidence.read(ROOT / evidence.TARGET)
        for page in evidence.read(ROOT / evidence.KEEP)["page"]:
            text = (ROOT / page).read_text()
            for line in [line for line in text.splitlines() if line.startswith(evidence.NOTICE)]:
                with self.subTest(page):
                    self.assertIn(f"Ledger {target['ledger']} with ZKIR {target['zkir']}.", line)
                    self.assertNotRegex(line, r"\bR\d")


class Reconciliation(unittest.TestCase):
    def setUp(self):
        import reconcile_pending
        self.writer = reconcile_pending
        self.hashes = {"a": "a" * 64, "b": "b" * 64, "c": "c" * 64, "d": "d" * 64}
        self.owners = {"a": "R5", "b": "R5", "c": "R6", "d": "R7"}
        self.doc = {"sources": "0" * 64, "reviewed": {"d": "4" * 64}, "pending": [
            {"record": path, "step": owner, "digest": "1" * 64,
             "reason": "held source awaits reading" if path == "b" else
             f"No completed run of {owner} on the current compiler and runtime. Retained for comparison only."}
            for path, owner in self.owners.items() if path != "d"]}
        self.result = {"open": [], "prepared": {}}

    def reconcile(self, writers):
        return self.writer.reconcile(self.doc, self.owners, self.hashes, writers)

    def test_a_passing_owner_leaves_a_shared_list_open(self):
        row = {key: value for key, value in self.doc["pending"][0].items() if key != "digest"}
        doc = self.doc | {"pending": [row, *self.doc["pending"][1:]]}
        with patch.object(evidence, "SHARED", {"a"}):
            table = self.writer.reconcile(doc, self.owners, self.hashes, {"R5": self.result})
        self.assertEqual((table["pending"][0], "a" in table["reviewed"]), (row, False))

    def test_only_a_passing_owner_renews_a_record(self):
        self.assertEqual(self.reconcile({}), self.doc)
        proposal = self.reconcile({"R5": self.result})
        self.assertEqual(proposal["reviewed"], {"a": self.hashes["a"], "d": "4" * 64})
        pending = evidence.pending(proposal["pending"])
        self.assertEqual(pending["b"], dict(self.doc["pending"][1], digest=self.hashes["b"]))
        self.assertEqual(pending["c"], self.doc["pending"][2])
        with self.assertRaisesRegex(ValueError, "pending record changed: c"):
            evidence.partition(self.owners, set(self.owners.values()), self.hashes,
                               proposal["reviewed"], proposal["pending"])
        self.assertEqual(self.reconcile({"R7": self.result})["reviewed"]["d"], self.hashes["d"])

    def test_open_builder_and_preparation_never_grant_credit(self):
        result = dict(self.result, open=["R10"], prepared={"c": self.hashes["c"]})
        proposal = self.reconcile({"R5": result})
        self.assertEqual(proposal["reviewed"], self.doc["reviewed"])
        self.assertEqual(evidence.pending(proposal["pending"])["c"]["digest"], self.hashes["c"])
        with self.assertRaisesRegex(ValueError, "unverified prepared record: c"):
            self.reconcile({"R5": dict(result, prepared={"c": "0" * 64})})

    def test_review_binds_exact_table_round_writer_list_and_base(self):
        request = dict(table="a", previous="b", revision="c", session="d", run="e", writers="f")
        approved = dict(request, reviewer="reader", decision="approved")
        self.writer.verify(request, approved)
        for name in approved:
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "review must approve this round"):
                self.writer.verify(request, dict(approved, **{name: ""}))

    def test_open_prerequisite_cannot_renew_changed_reviewed_bytes(self):
        with self.assertRaisesRegex(ValueError, "changed reviewed record with open prerequisites: d"):
            self.reconcile({"R7": dict(self.result, open=["R10"])})

    def test_handoff_refuses_an_inserted_prior_success(self):
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            path = work / "writers.json"
            raw = b'{"R1":{}}'
            path.write_bytes(raw)
            key = evidence.digest(raw)
            self.assertEqual(self.writer.writer_snapshot(work, key), raw)
            path.write_bytes(b'{"R1":{},"R9b":{"log":"old"}}')
            with self.assertRaisesRegex(ValueError, "writer list differs from the current scheduler passes"):
                self.writer.writer_snapshot(work, key)

    def test_commit_checks_exact_bytes_and_revision_after_child_success(self):
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            target = root / evidence.LIST
            target.parent.mkdir(parents=True)
            target.write_bytes(b"{}\n")
            request = dict(revision="head", table=evidence.digest(target.read_bytes()))
            approval = dict(request, reviewer="reader", decision="approved")
            with patch.object(self.writer, "ROOT", root), patch.object(self.writer.subprocess, "check_output", return_value=b"{}"), \
                    patch.object(self.writer, "candidate", return_value=(target.read_bytes(), request, {}, {})), \
                    patch.object(evidence, "read", return_value=approval):
                self.writer.verify_result(root, {}, "head")
                with self.assertRaisesRegex(ValueError, "approved inventory changed before commit"):
                    self.writer.verify_result(root, {}, "other")
                target.write_bytes(b"{}  \n")
                with self.assertRaisesRegex(ValueError, "approved inventory changed before commit"):
                    self.writer.verify_result(root, {}, "head")

    def test_only_the_notice_line_changes_and_holds_survive(self):
        page = "page.md"
        first = evidence.notice(page)
        old = {"a": {"step": "R5"}, "b": {"step": "R8"}}
        remaining = {"b": old["b"]}
        body = b"# Heading\r\n\r\n"
        end = b"\r\n\r\n[one](a) and [two](b)\r\n"
        raw = body + first.encode() + end
        expected = body + evidence.notice(page).encode() + end
        self.assertEqual(self.writer.replace_notice(page, raw, old, remaining), expected)
        self.assertEqual(self.writer.replace_notice(page, raw, old, {}), body + end)
        self.assertEqual(self.writer.replace_notice(page, body + end, {}, {}), body + end)
        for invalid in (first.encode(), b"> Current qualification needs evidence from R5."):
            with self.assertRaisesRegex(ValueError, "restart notice"):
                self.writer.replace_notice(page, body + invalid + end, {}, {})
        for broken in (raw + raw, raw.replace(b"Ledger", b"Other"), body + end, raw + b"> Current qualification needs evidence.\n"):
            with self.assertRaisesRegex(ValueError, "missing restart notice"):
                self.writer.replace_notice(page, broken, old, remaining)

    def test_an_unrelated_change_since_restart_refuses_the_page(self):
        from unittest.mock import patch
        page = "page.md"
        graph = {"R16-pending": {"outputs": [evidence.LIST, page]}}
        original = (evidence.notice(page) + "\n[run](a)\n").encode()
        doc = {"pending": [{"record": "a", "digest": "1" * 64, "step": "R5", "reason": "held"}],
               "reviewed": {page: evidence.digest(original)}}
        with patch.object(evidence, "read", return_value={"page": [page], **evidence.read(evidence.ROOT / evidence.TARGET)}), \
                patch.object(self.writer, "committed", side_effect=[original, original + b"extra\n"]):
            with self.assertRaisesRegex(ValueError, "page changed since restart"):
                self.writer.notices(graph, doc, doc, {}, "current", "restart")

    def test_interrupted_native_preparation_requires_a_separately_reviewed_baseline(self):
        from unittest.mock import patch
        page = "docs/compatibility/native-220.md"
        graph = {"R16-pending": {"outputs": [evidence.LIST, page]}}
        summary = (evidence.notice(page) + "\nThe table currently lists 0 accepted rows, "
                   "219 open rows and 1 paused row.\n").encode()
        held = dict(record=page, digest="1" * 64, step="R12", reason="held source awaits reading")
        doc = {"pending": [held], "reviewed": {}}
        with patch.object(evidence, "read", return_value={"page": [page], **evidence.read(evidence.ROOT / evidence.TARGET)}), \
                patch.object(self.writer, "committed", return_value=summary):
            with self.assertRaisesRegex(ValueError, "wrong restart page"):
                self.writer.notices(graph, doc, doc, {}, "next", "next")
            baseline = {"pending": [dict(held, digest=evidence.digest(summary))], "reviewed": {}}
            _, after = self.writer.notices(graph, baseline, baseline, {}, "next", "next")
            self.assertEqual(after[page], summary)
            self.assertEqual(baseline["pending"][0]["reason"], held["reason"])

    def test_page_substitution_is_refused_after_child_exit(self):
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            target = root / evidence.LIST
            target.parent.mkdir(parents=True)
            target.write_bytes(b"{}\n")
            request = dict(revision="head", table=evidence.digest(target.read_bytes()))
            page = root / "page.md"
            page.write_bytes(b"approved\n")
            result = target.read_bytes(), request, {}, {page.name: page.read_bytes()}
            approval = dict(request, reviewer="reader", decision="approved")
            with patch.object(self.writer, "ROOT", root), patch.object(self.writer.subprocess, "check_output", return_value=b"{}"), \
                    patch.object(self.writer, "candidate", return_value=result), patch.object(evidence, "read", return_value=approval):
                self.writer.verify_result(root, {}, "head")
                page.write_bytes(b"changed\n")
                with self.assertRaisesRegex(ValueError, "approved inventory changed before commit"):
                    self.writer.verify_result(root, {}, "head")

    def test_inventory_never_hashes_itself(self):
        graph, owners = evidence.records(ROOT)
        outputs = graph["R16-pending"]["outputs"]
        self.assertEqual(outputs[0], evidence.LIST)
        self.assertEqual(len(set(outputs[1:])), 50)
        self.assertLessEqual(set(outputs[1:]), set(evidence.read(ROOT / evidence.KEEP)["page"]))
        self.assertEqual(graph["R12"]["prepare"], ["docs/compatibility/native-220.md"])
        self.assertEqual(owners["docs/compatibility/native-220.md"], "R12")
        self.assertNotIn(evidence.LIST, owners)


if __name__ == "__main__":
    unittest.main()
