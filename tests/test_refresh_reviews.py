from contextlib import redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import subprocess
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import review_native_rows as review

REPLAY = review.REPLAY
RUN = runpy.run_path(str(ROOT / "scripts/refresh-evidence.py"))
SCOPE = RUN["schedule"].__globals__


def node(*after, **options):
    return {"after": list(after), "outputs": []} | options


class NativeReview(unittest.TestCase):
    def test_timeout_only_opens_independent_reconciliation(self):
        graph = {"R15": node(), "R12": node("R15"), "R13": dict(node("R12"), not_run="decision"),
                 "R16-pending": node("R13", "R12"), "R16-site": node("R16-pending"),
                 "R16-review": node("R16-site"), "R16-quick": node("R16-site")}
        for status, message, pending in (("REVIEW", "native review timeout: log", True),
                                         ("REVIEW", "missing", False), ("FAILED", "native review timeout: log", False)):
            with self.subTest(status=status, message=message), tempfile.TemporaryDirectory() as tmp:
                scheduler = RUN["Refresh"](graph, graph, "source", Path(tmp), False, None)
                scheduler.settle("R15", (status, message, 10))
                scheduler.upstream["R15"] = "key"
                scheduler.advance()
                self.assertEqual(scheduler.results["R12"][:2], ("BLOCKED", "R15"))
                self.assertEqual("R16-pending" in scheduler.ready, pending)
                self.assertEqual("R15" in scheduler.still_open["R16-quick"], pending)
                self.assertFalse(scheduler.board.writer_passes)

    def test_completed_r15_requires_new_rebind_even_with_matching_checkpoint(self):
        graph = {"R15": node(), "R12": node("R15", requires=["NATIVE_REVIEWS"])}
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, NATIVE_REVIEWS=tmp + "/review"):
            path = Path(tmp) / "review"
            path.write_bytes(b"reader bytes")
            scheduler = RUN["Refresh"](graph, graph, "source", Path(tmp), False, None)
            scheduler.settle("R15", ("PASS", "log", 10))
            scheduler.upstream["R15"] = "key"
            key = RUN["fingerprint"](graph["R12"], "source", scheduler.upstream)
            folder = Path(tmp) / "R12.old"
            folder.mkdir()
            (Path(tmp) / "R12.current").symlink_to(folder.name)
            (folder / "step.log").write_bytes(b"completed R12\n")
            checkpoint = Path(tmp) / "R12.json"
            RUN["save"](checkpoint, dict(inputs=key, outputs=RUN["paths_digest"]([]),
                                         log="R12.old/step.log", sha256=review.digest(folder / "step.log")))
            with patch.dict(SCOPE, STATE=Path(tmp)):
                self.assertEqual(RUN["reason"](checkpoint, key, RUN["paths_digest"]([])), "")
                scheduler.advance()
            self.assertEqual(scheduler.ready, {"R12": key})
            self.assertNotIn("R12", scheduler.results)

    def test_native_review_needs_complete_tsv_for_this_request(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, NATIVE_REVIEWS=tmp + "/rows",
                NOCTIUM_WAIT_FOR_NATIVE_REVIEW="0"):
            work = Path(tmp)
            path = work / "rows"
            marker = work / "rows.complete"
            snapshot = work / "review-pins/request.json"
            expected = dict(revision="a" * 40, eligible=["row"], run=work.name, session="new", rows={"row": "pin"})
            path.write_text("first row\n")
            with patch.object(review, "request", return_value=expected), \
                    patch.dict(REPLAY, load_reviews=lambda *args: {"row": {}}) as replay:
                with patch.dict(replay, load_reviews=lambda *args: self.fail("read incomplete or stale TSV")):
                    self.assertEqual(review.main(work, "head"), 78)
                    pin = review.digest(snapshot)
                    for request, rows in (("0" * 64, review.digest(path)), (pin, "0" * 64), (pin, "")):
                        marker.write_text(f"{request} {rows}\n")
                        self.assertEqual(review.main(work, "head"), 78)
                    self.assertFalse((work / "reviews.sha256").exists())
                path.write_text("first row\nsecond row\n")
                marker.write_text(f"{pin} {review.digest(path)}\n")
                self.assertEqual(review.main(work, "head"), 0)
                self.assertEqual((work / "reviews.sha256").read_text().strip(), review.digest(path))

    def test_native_review_deadline_is_closed(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(review.time, "monotonic", return_value=5):
            path = Path(tmp) / "decision"
            path.touch()
            (Path(tmp) / "decision.complete").write_text(f"{'a' * 64} {review.digest(path)}\n")
            self.assertFalse(review.wait_for(path, "a" * 64, 5))
            self.assertTrue(review.wait_for(path, "a" * 64, 6))

    def test_wait_expires_without_approval(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, NATIVE_REVIEWS=tmp + "/missing",
                NOCTIUM_WAIT_FOR_NATIVE_REVIEW="1"), patch.object(review, "request", return_value={}), \
                patch.object(review.time, "monotonic", side_effect=[0, 14400]), \
                patch.object(review.time, "sleep", side_effect=AssertionError("wait exceeded four hours")), \
                patch("sys.stdout", new_callable=io.StringIO) as out:
            work = Path(tmp)
            self.assertEqual(review.main(work, "head"), 78)
            self.assertEqual(out.getvalue().splitlines()[-1], review.TIMEOUT)
            self.assertFalse((work / "reviews.sha256").exists())

    def test_tsv_must_match_eligible_rows_and_replay_commit(self):
        inventory = REPLAY["Inventory"]()
        key = next(k for k, e in inventory.rows.items() if REPLAY["needs_reader"](e["row"]) and e["row"]["status"] != "paused")
        expected = dict(revision="a" * 40, eligible=[key])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "review"
            header = "\t".join(REPLAY["REVIEW_FIELDS"]) + "\n"
            path.write_text(header)
            with self.assertRaisesRegex(ValueError, "expected reviewed open rows"):
                review.approved(path, expected, review.digest(path))
            path.write_text(header + "\t".join([key, expected["revision"], "reader", "success", "boundary", "work"]) + "\n")
            self.assertEqual(review.approved(path, expected, review.digest(path)), review.digest(path))
            with self.assertRaisesRegex(ValueError, "expected reviewed open rows"):
                review.approved(path, dict(expected, eligible=[]), review.digest(path))
            with self.assertRaisesRegex(REPLAY["ReplayError"], "was read at"):
                review.approved(path, dict(expected, revision="b" * 40), review.digest(path))

    def test_rebind_rejects_a_changed_tsv_or_head(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, NATIVE_REVIEWS=tmp + "/review"):
            work = Path(tmp)
            path = work / "review"
            path.write_bytes(b"original")
            board = RUN["Board"]()
            head = RUN["git"]("rev-parse", "HEAD")
            for revision, pin in (("different", review.digest(path)), (head, "wrong")):
                board.native_review = revision, pin
                with self.assertRaisesRegex(ValueError, "differs from this round"):
                    RUN["reviewed_rows"](board, work)
            board.native_review = head, review.digest(path)
            RUN["reviewed_rows"](board, work)
            self.assertEqual((work / "reviews.tsv").read_bytes(), path.read_bytes())

    def test_held_sources_and_dependencies_do_not_count_as_only_r10(self):
        rows = {key: dict(record=key, row=dict(dependencies=deps, path="production",
                evidence=["source"], result={"files": {}})) for key, deps in
                (("one", []), ("held", []), ("child", ["held"]), ("unread", []), ("paused", []))}
        inventory = SimpleNamespace(rows=rows, records={k: {"sharedInputs": {}} for k in rows})
        states = {k: dict(state=REPLAY["receipts"].REPLAYED) for k in rows}
        states["paused"]["state"] = "paused"
        states["unread"]["awaitsReader"] = True
        outcomes = {k: dict(reads={}) for k in rows}
        outcomes["held"]["reads"]["file"] = "digest"
        table = REPLAY["row_blockers"](inventory, states, outcomes, {"file": {}}, ["R10"])
        self.assertEqual(table["onlyR10"], 1)
        self.assertEqual(table["rows"]["child"], ["R10", "pending: file"])
        self.assertEqual(table["rows"]["unread"], ["R10", "awaits reader"])
        self.assertEqual(table["rows"]["paused"], ["paused"])
        self.assertFalse(any(map(REPLAY["is_accepted"], states.values())))


class ClaimBuild(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.scope = runpy.run_path(str(ROOT / "scripts/proofs/run-private-claim.py"))["Run"].prepare.__globals__
        self.foreign = root / "foreign"
        self.foreign.write_bytes(b"program from another commit")
        self.enterContext(patch.dict(os.environ, CLAIM_HELPER=str(self.foreign), CARGO_TARGET_DIR=str(root / "old")))
        (root / "bls_midnight_2p9").write_bytes(b"parameters")
        (root / "build-manifest.json").write_text('{"binary": "zkir"}')
        options = SimpleNamespace(checkout=root, run=root / "run", parameters=root, zkir=root,
                                  candidate=root, helper=self.foreign, initializer=self.foreign)
        self.run_claim = self.scope["Run"](options)
        self.head = "a" * 40
        self.enterContext(patch.dict(self.scope, git=lambda root, command, *args:
                                     "" if command == "status" else self.head))
        self.enterContext(patch.object(subprocess, "run", side_effect=self.command))
        self.checked = None
        self.built = []
        self.move_head = False

    def command(self, args, cwd, check, **kwargs):
        self.assertTrue(check)
        if "tests/check-claim-initialization.py" in args:
            self.checked = Path(args[-2]).read_bytes()
        if args[0] == "cargo":
            self.assertEqual(cwd, self.run_claim.checkout)
            target = Path(kwargs["env"]["CARGO_TARGET_DIR"])
            self.assertEqual(target.parent, cwd / "runtime/target")
            self.assertEqual(list(target.iterdir()), [])
            self.built = args
            for index, arg in enumerate(args):
                if arg == "--example":
                    path = target / "debug/examples" / args[index + 1]
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(path.name.encode())
            if self.move_head:
                self.head = "b" * 40

    def test_deployment_records_only_its_own_build(self):
        self.run_claim.prepare()
        record = json.loads((self.run_claim.public / "helper-provenance.json").read_bytes())
        self.assertEqual(self.run_claim.helper.read_bytes(), b"audit_claim_deployment")
        self.assertEqual(self.checked, b"claim_initialization")
        self.assertEqual(record["runtimeSourceCommit"], self.head)
        self.assertEqual(record["helperSha256"], self.scope["digest"](self.run_claim.helper))
        self.assertEqual(record["command"], " ".join(self.built))
        self.assertIn("--locked", self.built)
        self.assertNotIn("CLAIM_HELPER", RUN["DRIVER"].read_text())
        self.assertNotIn("CLAIM_HELPER", RUN["GRAPH"].read_text())
        self.run_claim.helper.write_bytes(self.foreign.read_bytes())
        with self.assertRaisesRegex(ValueError, "helper changed"):
            self.run_claim.helper_pin()

    def test_changed_revision_stops_provenance(self):
        self.move_head = True
        with self.assertRaisesRegex(ValueError, "changed during"):
            self.run_claim.prepare()
        self.assertFalse((self.run_claim.public / "helper-provenance.json").exists())


live = runpy.run_path(str(ROOT / "scripts/replay-live-receipts.py"))


class Names(unittest.TestCase):
    def test_each_bundle_gets_the_parameters_of_its_own_size(self):
        with tempfile.TemporaryDirectory() as cache:
            for k in (9, 10):
                Path(cache, f"bls_midnight_2p{k}").write_text(str(k))
            names = [live["bundle_names"]("call", Path("b"), {"k": k, "manifestSha256": "m"}, cache)
                     for k in (9, 10)]
        self.assertEqual([item["srs.call"] for item in names],
                         [hashlib.sha256(text).hexdigest() for text in (b"9", b"10")])
        self.assertEqual((names[0]["bundle.call"], names[0]["pin.call"]), ("b", "m"))


if __name__ == "__main__":
    unittest.main()
