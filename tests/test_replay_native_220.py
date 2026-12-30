"""Exercise the native row replay with small stand-in programs and receipts."""
import contextlib
import copy
import io
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import native_220_receipts as receipts  # noqa: E402  The script directory is not a package.

replay = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))
BUILD = replay["programs_for"]
gate = runpy.run_path(str(ROOT / "scripts/check-native-220.py"))
CIRCUIT, PLAN = "a" * 64, "b" * 64
GOOD = "test one ... ok\ntest result: ok. 1 passed; 0 failed\n"


def receipt(**extra):
    return {"artifacts": {"circuitSha256": CIRCUIT, "impactPlanSha256": PLAN}, **extra}


def live_receipt(**changes):
    transaction = {"blockHash": "c" * 64, "height": 2, "transactionId": "d" * 64, "outcome": "TxApplied"}
    return receipt(**{"target": replay["CURRENT"].name, "transactions": [transaction], **changes})


def review(**changes):
    """A complete row text, as the table holds it."""
    return {**dict.fromkeys(gate["FIELDS"], "text"), "id": "C-ADT-CELL-READ",
            "path": "lean-toolchain", "evidence": [], "dependencies": [], "status": "accepted",
            **changes}


def outcome(failures=(), **found):
    return {"failures": list(failures), "steps": ["one"], "receipts": found}


class Receipts(unittest.TestCase):
    def compare(self, value, emitted, name="tests/x-receipt.json"):
        return receipts.compare(name, value, emitted)

    def test_client_circuit_is_an_artifact_but_the_tool_is_not(self):
        for key in ("clientCircuit", "acyclic", "scriptedClient", "toolbox"):
            with self.subTest(key=key):
                receipt = {key: {"circuitSha256": PLAN}, "circuitToolSha256": PLAN,
                           "circuitCliSha256": PLAN, "impactPlanSha256": CIRCUIT}
                self.assertEqual(self.compare(receipt, {CIRCUIT: ["a", "b"]})["unmatched"],
                                 [key + ".circuitSha256"])

    def test_identical_needs_every_artifact(self):
        both = {CIRCUIT: ["x.lean", "x.zkir"], PLAN: ["x.lean", "x.impact.json"]}
        self.assertEqual(self.compare(receipt(), both)["state"], "identical")
        partial = self.compare(receipt(), {CIRCUIT: both[CIRCUIT]})
        self.assertEqual(partial["state"], "different")
        self.assertEqual(partial["unmatched"], ["artifacts.impactPlanSha256"])

    def test_live_receipt_needs_a_circuit_and_plan_for_each_bundle(self):
        both = {CIRCUIT: ["x.lean", "x.zkir"], PLAN: ["x.lean", "x.impact.json"]}
        one = {"zkirSha256": CIRCUIT, "blockHash": "0"}
        self.assertEqual(self.compare(one, both)["state"], "incomplete artifact digests")
        self.assertEqual(self.compare({"zkirSha256": CIRCUIT}, both)["state"], "identical")
        whole = live_receipt(bundleManifestSha256="c" * 64)
        self.assertEqual(self.compare(whole, both)["state"], "identical")
        whole["otherManifestSha256"] = "d" * 64
        self.assertEqual(self.compare(whole, both)["state"], "incomplete artifact digests")

    def test_matching_artifacts_need_a_current_successful_run(self):
        both = {CIRCUIT: ["x.lean", "x.zkir"], PLAN: ["x.lean", "x.impact.json"]}
        path = "docs/x-localnet-receipt.json"
        good = live_receipt()
        self.assertTrue(receipts.holds(self.compare(good, both, path)))
        for change in ({"transactions": []}, {"transactions": [{}]}, {"target": None},
                       {"target": "other"}, {"profile": "other"}, {"status": "failed"},
                       {"report": {"status": "needs evidence"}}, {"exactPredictedStateAccepted": False},
                       {"transactions": [{**good["transactions"][0], "outcome": "TxFailed"}]},
                       {"transactions": [{**good["transactions"][0], "outcome": "TxPartialSuccess"}]}):
            with self.subTest(change=change):
                self.assertFalse(receipts.holds(self.compare({**good, **change}, both, path)))
        for change in ({"target": "other"}, {"outcome": "failed"}):
            self.assertFalse(receipts.holds(receipts.compare("local.json", receipt(**change), both, "check")))

    def test_live_recipe_still_needs_transactions_after_removing_all_block_fields(self):
        both = {CIRCUIT: ["x.lean", "x.zkir"], PLAN: ["x.lean", "x.impact.json"]}
        path = "docs/development/native-composition-receipt.json"
        for value in (live_receipt(transactions=[]), receipt(target=replay["CURRENT"].name)):
            with self.subTest(value=value):
                self.assertFalse(receipts.holds(self.compare(value, both, path)))

    def test_entry_role_names_its_digest(self):
        entries = {"entries": [{"role": "circuit", "sha256": CIRCUIT},
                               {"role": "source", "sha256": PLAN}]}
        self.assertEqual(self.compare(entries, {})["unmatched"], ["entries.0.circuit.sha256"])

    def test_receipt_without_artifacts_is_not_a_match(self):
        self.assertEqual(self.compare({"result": "ok"}, {CIRCUIT: []})["state"],
                         "no artifact digest")

    def test_live_receipts_are_found_by_name_or_content(self):
        self.assertTrue(self.compare({}, {}, "docs/x-localnet-receipt.json")["live"])
        self.assertTrue(self.compare({"call": {"blockHash": "0"}}, {})["live"])
        self.assertFalse(self.compare(receipt(), {})["live"])


    def test_a_local_check_replaces_only_a_local_receipt(self):
        match = {"state": "different", "reproducedBy": "smoke"}
        self.assertTrue(receipts.holds({**match, "live": False}))
        self.assertFalse(receipts.holds({**match, "live": True}))


class States(unittest.TestCase):
    live = {"live": True, "state": "identical"}

    def test_three_states(self):
        state = replay["row_state"]
        self.assertEqual(state(outcome())["state"], receipts.REPLAYED)
        self.assertEqual(state(outcome(a=self.live))["state"], receipts.IDENTICAL)
        for wrong in ("different", "no artifact digest", "incomplete artifact digests"):
            stale = state(outcome(a=self.live, b={"live": True, "state": wrong}))
            self.assertEqual(stale["state"], receipts.STALE)
            self.assertIn("live run in b", stale["needs"][0])
        lost = {"live": True, "state": "different"}
        for receipt_match in (self.live, lost):
            failed = state(outcome([{"check": "row command"}], a=receipt_match))
            self.assertEqual(failed["state"], receipts.FAILED)

    def test_stale_dependency_blocks_transitively(self):
        rows = {k: {"row": {"dependencies": d}} for k, d in (("a", []), ("b", ["a"]), ("c", ["b"]))}
        states = {"a": {"state": receipts.STALE}, "b": {"state": receipts.REPLAYED},
                  "c": {"state": receipts.REPLAYED}}
        inventory = type("Inventory", (), {"rows": rows})
        replay["block_dependents"](inventory, states)
        self.assertEqual((states["b"]["blockedBy"], states["c"]["blockedBy"]), (["a"], ["b"]))

    def test_only_accepted_rows_get_new_hashes(self):
        old = {"revision": "old", "files": {"lean-toolchain": "old"}}
        for state, bound in (({"state": receipts.REPLAYED}, True),
                             ({"state": receipts.REPLAYED, "blockedBy": ["a"]}, False),
                             ({"state": receipts.STALE}, False),
                             ({"state": receipts.FAILED}, False)):
            row = review(result=copy.deepcopy(old))
            replay["bind_row"](row, state, "new", {})
            self.assertEqual(row["status"], "accepted" if bound else "needs evidence")
            self.assertEqual(row["result"] != old, bound)

    def test_a_reader_replaces_an_older_outcome_with_its_review_and_resolution(self):
        line = {"commit": "new", "reader": "a reader", "requiredWork": "shown by b"}
        old = {"revision": "old", "files": {"lean-toolchain": "old"}, "positive": "p", "negative": "n",
               "review": "earlier", "resolution": "earlier"}
        for negative, text in (("n", ("earlier", "earlier")), ("m", ("Read by a reader.", "shown by b"))):
            row = review(result=copy.deepcopy(old))
            outcome = {"positive": "p", "negative": negative}
            replay["bind_row"](row, {"state": receipts.REPLAYED}, "new", {}, line, outcome)
            result = row["result"]
            self.assertEqual((result["positive"], result["negative"]), ("p", negative))
            self.assertEqual((result["review"], result["resolution"]), text)
            self.assertEqual(result["acceptance"], line)

    def test_the_replay_lists_the_test_files_of_a_row(self):
        cited, unread = "runtime/tests/opaque_cells.rs", "runtime/tests/flat_record_cell.rs"
        row = review(evidence=[cited], result={
            "files": {name: "old" for name in ("lean-toolchain", cited, unread)}})
        reads = {"docs/x.json": "1", "docs/absent.json": None}
        replay["bind_row"](row, {"state": receipts.REPLAYED}, "new", reads)
        self.assertEqual(list(row["result"]["files"]), ["lean-toolchain", cited, replay["PROFILE"]])
        self.assertEqual(row["result"]["testFiles"], reads)

    def test_reads_of_a_row_are_what_its_tests_contain_or_opened(self):
        steps = {"a": {"kind": "test", "compiled": {"runtime/src/lib.rs": "0", "docs/a.json": "1"},
                       "opened": {"docs/b.json": None}}, "b": {"kind": "lean"}}
        with patch.dict(replay["step_reads"].__globals__, load_step=steps.get):
            self.assertEqual(replay["step_reads"](steps), {"docs/a.json": "1", "docs/b.json": None})

    def test_resume_rechecks_live_execution_inputs(self):
        result = {"ok": True, "inputs": "current", "reads": {}}
        completed = replay["skip_completed"]
        self.assertTrue(completed(result, "current", {"evidence": []}))
        for name in (*receipts.LIVE_RECIPES, receipts.COIN_RECORD):
            self.assertFalse(completed(result, "current", {"evidence": [name]}), name)

    def test_a_row_is_stale_when_a_file_that_its_test_opened_changes(self):
        with tempfile.TemporaryDirectory() as folder, \
                patch.dict(replay["is_current"].__globals__, ROOT=Path(folder)):
            receipt = Path(folder) / "x-receipt.json"
            receipt.write_text("one")
            row = {"inputs": "i", "reads": {receipt.name: receipts.digest_content(receipt)}}
            self.assertTrue(replay["is_current"](row, "i"))
            self.assertFalse(replay["is_current"](row, "other"))
            self.assertFalse(replay["is_current"](None, "i"))
            receipt.write_text("two")
            self.assertFalse(replay["is_current"](row, "i"))

    def test_rebind_needs_a_clean_checkout(self):
        with tempfile.TemporaryDirectory() as directory, \
                patch.dict(replay["committed_revision"].__globals__, ROOT=Path(directory)):
            git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid"]
            for command in (["init", "-q"], ["commit", "-q", "--allow-empty", "-m", "one"]):
                subprocess.run([*git, *command], cwd=directory, check=True)
            self.assertRegex(replay["committed_revision"](), "^[0-9a-f]{40}$")
            (Path(directory) / "new.lean").touch()
            with self.assertRaisesRegex(replay["ReplayError"], "local changes"):
                replay["committed_revision"]()
            self.assertRegex(replay["committed_revision"](["new.lean"]), "^[0-9a-f]{40}$")
            (Path(directory) / "other.lean").touch()
            with self.assertRaisesRegex(replay["ReplayError"], "other.lean"):
                replay["committed_revision"](["new.lean"])

    def test_a_rebind_starts_without_earlier_results(self):
        with tempfile.TemporaryDirectory() as folder:
            state, seen = Path(folder), []

            def run(_):
                found = replay["row_path"]("C-ROW").parents[1]
                self.assertEqual(os.environ["CARGO_TARGET_DIR"], str(found / "target"))
                seen.append((found, sorted(p.name for p in found.iterdir())))
                (found / "target").mkdir(exist_ok=True)  # Stands for the programs that Cargo built.
                return 75
            (state / "target").mkdir()
            rebind = replay["rebind"]
            for revision in ("one", "one", "two"):
                with patch.dict(os.environ), patch.dict(
                        rebind.__globals__, STATE=state, run=run,
                        committed_revision=lambda r=revision: r):
                    self.assertEqual(rebind(SimpleNamespace(reviews=None)), 75)
            self.assertEqual(seen, [(state / "rebind/one", []), (state / "rebind/one", ["target"]),
                                    (state / "rebind/two", [])])
            self.assertFalse((state / "rebind/one").exists())

    def test_rebind_summary_uses_the_written_rows(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / "docs/compatibility/native-220.md"
            path.parent.mkdir(parents=True)
            old = "The table currently lists 1 accepted row, 2 open rows and 0 paused rows."
            path.write_text(f"{old}\n\n{old}\n")
            with patch.dict(replay["write_table_summary"].__globals__, ROOT=root):
                replay["write_table_summary"]([
                    {"status": "needs evidence"}, {"status": "needs evidence"},
                    {"status": "paused"}])
            self.assertEqual(path.read_text().count(
                "The table currently lists 0 accepted rows, 2 open rows and 1 paused row."), 2)

    def test_a_correction_expires_only_with_a_fresh_reading(self):
        row = json.loads(gate["TABLE"].read_bytes())["rows"][0]
        key = row["id"]
        manifest = {"rows": {}, "corrections": {key: {}}}
        clear = replay["clear_completed_withdrawals"]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "withdrawals.json"
            path.write_text(json.dumps(manifest))
            clear([{**row, "status": "needs evidence"}], "new", path)
            self.assertEqual(json.loads(path.read_bytes()), manifest)
            row["status"] = "accepted"
            row["result"].update(revision="new", subjectSha256=gate["subject"](row))
            for review in [{}, {"commit": "old", "reader": "reader"}, {"commit": "new", "reader": ""}]:
                row["result"]["acceptance"] = review
                with self.assertRaisesRegex(replay["ReplayError"], "needs a new reader"):
                    clear([row], "new", path)
                self.assertEqual(json.loads(path.read_bytes()), manifest)
            row["result"]["acceptance"] = {"commit": "new", "reader": "reader"}
            clear([row], "new", path)
            self.assertEqual(json.loads(path.read_bytes())["corrections"], {})

    def test_rebind_clears_only_freshly_accepted_withdrawals(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "withdrawals.json"
            path.write_text(json.dumps({"version": 1, "baseRevision": "e" * 40,
                                        "rows": {"C-ADT-CELL-READ": {}, "C-ADT-CELL-WRITE": {}}}))
            native = json.loads(gate["TABLE"].read_bytes())["rows"]
            accepted = dict(native[0], status="accepted")
            accepted["result"] = dict(accepted["result"], revision="a" * 40)
            open_row = dict(native[1], status="needs evidence")
            replay["clear_completed_withdrawals"]([accepted, open_row], "a" * 40, path)
            self.assertEqual(json.loads(path.read_text())["rows"], {"C-ADT-CELL-WRITE": {}})
            self.assertEqual(json.loads(path.read_text())["resolved"], {"C-ADT-CELL-READ": {}})

    def test_a_rebind_with_a_failed_row_records_it_and_fails(self):
        rebind = replay["rebind"]
        table = {"rows": [{"id": "C-ADT-CELL-READ", "status": "needs evidence"}]}
        inventory = SimpleNamespace(records={}, rows={}, table=table, recipes={"receiptChecks": {}})
        for result in (0, 1):
            written, summaries = [], []
            with patch.dict(rebind.__globals__, committed_revision=lambda: "one",
                            fresh_state=lambda _: None, run=lambda _, r=result: r,
                            Inventory=lambda: inventory, all_states=lambda *_: ({}, {}),
                            write_json=lambda path, _: written.append(path),
                            write_table_summary=lambda rows: summaries.append(rows)), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(rebind(SimpleNamespace(reviews=None)), result)
            self.assertEqual(written, [replay["TABLE"], replay["STATUS"]])
            self.assertEqual(summaries, [table["rows"]])

    def test_rejected_program_needs_its_diagnostic(self):
        with tempfile.TemporaryDirectory() as directory, \
                patch.dict(replay["lean_outcome"].__globals__, STATE=Path(directory)):
            (Path(directory) / "log").write_text("tests/X.lean:1:2: error: wrong width\n")
            rejected = {"ok": False, "code": 1, "log": "log"}
            check = replay["lean_outcome"]
            self.assertTrue(check(rejected, {"errors": ["wrong width"]}))
            self.assertFalse(check(rejected, {"errors": ["other error"]}))
            self.assertFalse(check(rejected, {"errors": ["wrong width", "wrong width"]}))
            self.assertFalse(check(rejected, None))
            self.assertFalse(check({**rejected, "code": 0}, {"errors": ["wrong width"]}))


STAND_IN = r"""
#include <dirent.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void) {
  fclose(fopen(getenv("RUNS"), "a+"));
  FILE *runs = fopen(getenv("RUNS"), "a");
  fprintf(runs, "%s\n", getenv("MIDNIGHT_PP"));
  fclose(runs);
  for (char *name = strtok(getenv("OPENS"), ":"); name; name = strtok(NULL, ":")) {
    switch (name[0]) {
      case '>': open(name + 1, O_CREAT | O_WRONLY, 0600); break;
      case '@': opendir(name + 1); break;
      case '=': fopen(name + 1, "r"); break;
      default: open(name, O_RDONLY);
    }
  }
  fputs(getenv("PRINTS"), stdout);
  return atoi(getenv("CODE"));
}
"""


class Rebind(unittest.TestCase):
    """A rebind of two rows that were reviewed for an earlier target, in a folder of their own."""

    RECORD, SOURCE = "docs/compatibility/native-values.json", "Noctium/IR.lean"
    GOOD, BAD = "C-ADT-CELL-READ", "C-ADT-CELL-WRITE"
    COMMIT = "a" * 40

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        for name in (replay["PROFILE"], self.SOURCE):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / name, self.root / name)
        self.table = {"rows": [self.row(self.GOOD), self.row(self.BAD)]}
        observation = {"subjectSha256": "1" * 64, "positive": "yes", "negative": "no",
                       "passed": True, "suite": "host", "checks": ["one"]}
        self.record = {"revision": "0" * 40, "profileSha256": "2" * 64,
                       "sharedInputs": {self.SOURCE: "3" * 64}, "suites": {"host": {}},
                       "observations": {key: dict(observation) for key in (self.GOOD, self.BAD)}}
        self.outcomes = {self.GOOD: outcome(), self.BAD: outcome([{"check": "row command"}])}
        for name, value in ((self.RECORD, self.record), ("recipes.json", {
                "committed": {}, "receiptChecks": {}, "receiptSources": {}, "tests": {},
                "targets": {}, "scripts": {}}), ("table.json", self.table), ("none.json", {})):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text(json.dumps(value))

    def row(self, key):
        row = review(id=key, path=self.SOURCE, evidence=[self.SOURCE], result={
            "revision": "0" * 40, "subjectSha256": "1" * 64, "positive": "yes",
            "negative": "no", "review": "read",
            "record": self.RECORD, "resolution": "none", "files": {
                self.SOURCE: "3" * 64, self.RECORD: "3" * 64,
                "profiles/midnight-ledger-9-zkir-3.2.1-target.json": "4" * 64}})

        row["result"]["subjectSha256"] = gate["subject"](row)
        return row

    def patched(self, **changes):
        names = {"ROOT": self.root, "TABLE": self.root / "table.json",
                 "RECIPES": self.root / "recipes.json", "REJECTIONS": self.root / "none.json",
                 "STATUS": self.root / "status.json"}
        return patch.dict(replay["rebind"].__globals__, {**names, **changes})

    def rebind(self, reviews=None):
        printed = io.StringIO()
        with self.patched(committed_revision=lambda: self.COMMIT, fresh_state=lambda _: None,
                          run=lambda _: 1, shared_inputs=lambda: "", row_inputs=lambda *_: "",
                          is_current=lambda *_: True, row_outcome=lambda key: {
                              **self.outcomes[key], "fixtures": {}, "reads": {}}), \
                contextlib.redirect_stdout(printed):
            replay["rebind"](SimpleNamespace(reviews=reviews))
        self.printed = printed.getvalue()
        rows = json.loads((self.root / "table.json").read_text())["rows"]
        return {row["id"]: row for row in rows}, json.loads((self.root / self.RECORD).read_text())

    def test_rebind_only_clears_withdrawals_under_its_root(self):
        path = self.root / replay["WITHDRAWALS"]
        path.parent.mkdir(parents=True)
        path.write_text(json.dumps({"rows": {self.GOOD: {}, self.BAD: {}}}))
        self.rebind()
        self.assertEqual(json.loads(path.read_bytes())["rows"], {self.BAD: {}})

    def test_the_checker_accepts_a_rebound_row(self):
        rows, _ = self.rebind()
        with patch.dict(gate["check_result"].__globals__, ROOT=self.root):
            gate["check_result"](rows[self.GOOD])

    def test_only_a_row_that_passed_gets_new_digests(self):
        rows, record = self.rebind()
        good, bad = rows[self.GOOD], rows[self.BAD]
        self.assertEqual(good["result"]["subjectSha256"], gate["subject"](good))
        self.assertEqual(record["observations"][self.GOOD]["subjectSha256"], gate["subject"](good))
        self.assertEqual(bad["status"], "needs evidence")
        self.assertEqual(bad["result"], self.table["rows"][1]["result"])
        self.assertEqual(record["observations"][self.BAD],
                         {**self.record["observations"][self.BAD], "passed": False})
        self.assertEqual(record["profileSha256"], replay["digest_path"](ROOT / replay["PROFILE"]))

    def test_a_rebound_row_lists_evidence_and_paths_that_its_earlier_result_did_not(self):
        added, produced = "tests/Added.lean", "Noctium/Added.lean"
        for name in (added, produced):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            (self.root / name).write_text(name)
        row = self.table["rows"][0]
        row["evidence"], row["path"] = [self.SOURCE, added], f"{self.SOURCE} -> {produced}"
        (self.root / "table.json").write_text(json.dumps(self.table))
        rows, _ = self.rebind(self.reviews(self.line(self.GOOD)))
        files = rows[self.GOOD]["result"]["files"]
        self.assertEqual({name: files.get(name) for name in (added, produced)},
                         {name: replay["digest_path"](self.root / name)
                          for name in (added, produced)})
        with patch.dict(gate["check_result"].__globals__, ROOT=self.root):
            gate["check_result"](rows[self.GOOD])

    def test_a_row_binds_the_current_target_only(self):
        rows, _ = self.rebind()
        profiles = [n for n in rows[self.GOOD]["result"]["files"] if n.startswith("profiles/")]
        self.assertEqual(profiles, [replay["CURRENT"].profile_path])

    def write_rows(self, status, passed):
        rows = [{**self.row(key), "status": status} for key in (self.GOOD, self.BAD)]
        (self.root / "table.json").write_text(json.dumps({"rows": rows}))
        for observation in self.record["observations"].values():
            observation["passed"] = passed
        (self.root / self.RECORD).write_text(json.dumps(self.record))

    def open_row(self, key, **changes):
        next(row for row in self.table["rows"] if row["id"] == key).update(
            status="needs evidence", **changes)
        (self.root / "table.json").write_text(json.dumps(self.table))

    def reviews(self, *lines, header=replay["REVIEW_FIELDS"]):
        file = self.root / "reviews.tsv"
        file.write_text("".join("\t".join(line) + "\n" for line in (header, *lines)))
        return file

    def line(self, key, **changes):
        texts = {"id": key, "commit": self.COMMIT, "reader": "a reader", "success": "one shows it",
                 "boundary": "two shows it", "requiredWork": "the record shows it", **changes}
        return [texts[field] for field in replay["REVIEW_FIELDS"]]

    def state(self, key):
        return json.loads((self.root / "status.json").read_text())["rows"][key]

    def test_a_passing_replay_does_not_accept_an_open_row(self):
        self.open_row(self.GOOD)
        rows, record = self.rebind()
        self.assertEqual(rows[self.GOOD], self.table["rows"][0])
        self.assertEqual(record["observations"][self.GOOD],
                         {**self.record["observations"][self.GOOD], "passed": False})
        self.assertTrue(self.state(self.GOOD)["awaitsReader"])
        gate["check_replayed"](rows[self.GOOD], self.state(self.GOOD), self.COMMIT)
        with self.assertRaisesRegex(ValueError, "status disagrees"):
            gate["check_replayed"]({**rows[self.GOOD], "status": "accepted"},
                                   self.state(self.GOOD), self.COMMIT)

    def test_an_observation_passed_only_when_its_row_is_accepted(self):
        lines = [self.line(key) for key in (self.GOOD, self.BAD)]
        cases = (("one row fails", "accepted", (), [True, False]),
                 ("no reader", "needs evidence", (), [False, False]),
                 ("a reader reads both", "needs evidence", lines, [True, False]))
        for earlier in (True, False):
            for case, status, read, expected in cases:
                with self.subTest(earlier=earlier, case=case):
                    self.write_rows(status, earlier)
                    _, record = self.rebind(self.reviews(*read) if read else None)
                    self.assertEqual([record["observations"][key]["passed"]
                                      for key in (self.GOOD, self.BAD)], expected)

    def test_the_checker_refuses_an_accepted_row_that_did_not_pass(self):
        rows, record = self.rebind()
        record["observations"][self.GOOD]["passed"] = False
        (self.root / self.RECORD).write_text(json.dumps(record))
        row = rows[self.GOOD]
        row["result"]["files"][self.RECORD] = replay["digest_path"](self.root / self.RECORD)
        with patch.dict(gate["check_result"].__globals__, ROOT=self.root), \
                self.assertRaisesRegex(ValueError, "mismatched observation"):
            gate["check_result"](row)

    def test_a_row_that_depends_on_an_open_row_stays_open(self):
        self.outcomes[self.BAD] = outcome()
        self.table["rows"][1]["dependencies"] = [self.GOOD]
        self.open_row(self.GOOD)
        rows, record = self.rebind(self.reviews(self.line(self.BAD)))
        self.assertEqual(rows[self.BAD]["status"], "needs evidence")
        self.assertEqual(self.state(self.BAD)["blockedBy"], [self.GOOD])
        self.assertNotIn("awaitsReader", self.state(self.BAD))
        self.assertIs(record["observations"][self.BAD]["passed"], False)

    def test_a_changed_accepted_criterion_needs_a_reader_at_this_commit(self):
        row = self.table["rows"][0]
        row["success"] = "changed criterion"
        table = self.root / "table.json"
        table.write_text(json.dumps(self.table))
        rows, _ = self.rebind()
        self.assertEqual(rows[self.GOOD]["status"], "needs evidence")
        self.assertTrue(self.state(self.GOOD)["awaitsReader"])
        table.write_text(json.dumps(self.table))
        with self.assertRaisesRegex(replay["ReplayError"], "was read at"):
            self.rebind(self.reviews(self.line(self.GOOD, commit="b" * 40)))
        rows, _ = self.rebind(self.reviews(self.line(self.GOOD)))
        self.assertEqual(rows[self.GOOD]["status"], "accepted")
        self.assertEqual(rows[self.GOOD]["result"]["acceptance"]["commit"], self.COMMIT)

    def test_a_line_of_a_reader_accepts_an_open_row_that_passes(self):
        self.open_row(self.GOOD)
        self.open_row(self.BAD)
        rows, _ = self.rebind(self.reviews(self.line(self.GOOD), self.line(self.BAD)))
        self.assertEqual(rows[self.GOOD]["status"], "accepted")
        self.assertEqual(rows[self.GOOD]["result"]["acceptance"], {
            "commit": self.COMMIT, "reader": "a reader", "success": "one shows it",
            "boundary": "two shows it", "requiredWork": "the record shows it"})
        self.assertEqual(rows[self.BAD], self.table["rows"][1])

    def test_a_line_keeps_its_quotation_marks(self):
        self.open_row(self.GOOD)
        self.open_row(self.BAD)
        opened, quoted = '"one shows it', '"one" shows it'
        load = replay["load_reviews"]
        inventory = SimpleNamespace(rows={row["id"]: {"row": row} for row in self.table["rows"]})
        file = self.reviews(self.line(self.GOOD, success=opened, requiredWork=opened),
                            self.line(self.BAD, success=quoted))
        reviews = load(file, inventory, self.COMMIT)
        self.assertEqual({key: (line["success"], line["requiredWork"])
                          for key, line in reviews.items()},
                         {self.GOOD: (opened, opened),
                          self.BAD: (quoted, "the record shows it")})

    def test_a_faulty_line_stops_the_rebind(self):
        self.open_row(self.GOOD)
        good = self.line(self.GOOD)
        cases = [([self.line(self.GOOD, commit="b" * 40)], "was read at b{40}, not at a{40}"),
                 ([self.line(self.BAD)], f"{self.BAD} is not open"),
                 ([self.line("C-NONE")], "unknown or repeated row C-NONE"),
                 ([good, good], f"unknown or repeated row {self.GOOD}"),
                 ([good[:-1]], "needs a text in each"), ([[*good, "more"]], "needs a text in each")]
        cases += [([self.line(self.GOOD, **{field: " "})], "needs a text in each")
                  for field in replay["REVIEW_FIELDS"][2:]]
        for lines, message in cases:
            with self.subTest(message=message, lines=lines), \
                    self.assertRaisesRegex(replay["ReplayError"], message):
                self.rebind(self.reviews(*lines))
        with self.assertRaisesRegex(replay["ReplayError"], "must have the columns"):
            self.rebind(self.reviews(good, header=("id", "commit")))
        self.assertFalse((self.root / "status.json").exists())

    def test_uncited_receipt_is_neither_read_nor_renewed(self):
        name = "docs/unused-receipt.json"
        inventory = SimpleNamespace(recipes={"receiptChecks": {name: "one"}}, rows={})
        with self.patched():
            path = self.root / name
            path.write_text(json.dumps({"sourceSha256": {self.SOURCE: "old"}}))
            replay["refresh_receipts"](inventory, {})
            self.assertEqual(json.loads(path.read_text())["sourceSha256"][self.SOURCE], "old")
            path.unlink()
            replay["refresh_receipts"](inventory, {})

    def test_missing_row_record_names_the_row_and_path(self):
        with self.patched():
            (self.root / self.RECORD).unlink()
            with self.assertRaisesRegex(replay["ReplayError"], f"{self.GOOD} missing record {self.RECORD}"):
                replay["Inventory"]()
            del self.table["rows"][0]["result"]
            (self.root / "table.json").write_text(json.dumps(self.table))
            with self.assertRaisesRegex(replay["ReplayError"], f"{self.GOOD} missing result record"):
                replay["Inventory"]()

    def test_a_local_receipt_is_renewed_when_its_rows_pass(self):
        name = "docs/x-receipt.json"
        (self.root / name).write_text(json.dumps({"sourceSha256": {self.SOURCE: "old"}}))
        inventory = SimpleNamespace(recipes={"receiptChecks": {name: "one"}}, rows={
            self.GOOD: {"row": {"evidence": [name]}}})
        for state, digest in (({"state": receipts.STALE}, "old"),
                              ({"state": receipts.REPLAYED, "awaitsReader": True},
                               replay["digest_path"](ROOT / self.SOURCE))):
            with self.patched():
                replay["refresh_receipts"](inventory, {self.GOOD: state})
            receipt = json.loads((self.root / name).read_text())
            self.assertEqual(receipt["sourceSha256"], {self.SOURCE: digest})

    def test_a_new_row_text_is_named(self):
        self.rebind()
        self.assertIn(f"1 rows have a new text. Read their outcomes: {self.GOOD}\n", self.printed)
        self.rebind()
        self.assertNotIn("new text", self.printed)

    def test_a_missing_file_stops_the_run_before_the_first_check(self):
        (self.root / self.SOURCE).unlink()
        arguments = SimpleNamespace(rows=None, changed=None, budget=0, min_free=0)
        with self.patched(shared_inputs=lambda: self.fail("the run went on")), \
                self.assertRaisesRegex(replay["ReplayError"],
                                       f"do not exist:\n  {self.SOURCE}: {self.GOOD}, {self.BAD}"):
            replay["run"](arguments)

    def test_a_missing_receipt_source_stops_the_run(self):
        name = "docs/x-receipt.json"
        for row in self.table["rows"]:
            row["evidence"].append(name)
        (self.root / "table.json").write_text(json.dumps(self.table))
        recipes = json.loads((self.root / "recipes.json").read_text())
        recipes["receiptChecks"][name] = "one"
        (self.root / "recipes.json").write_text(json.dumps(recipes))
        (self.root / name).write_text(json.dumps({"sourceSha256": {"tests/gone.c": "5" * 64}}))
        with self.patched():
            inventory = replay["Inventory"]()
            with self.assertRaisesRegex(replay["ReplayError"], f"tests/gone.c: {self.GOOD}"):
                replay["require_bound_files"](inventory, [self.GOOD])


class Digests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)

    def test_a_path_without_a_file_has_no_digest(self):
        (self.root / "empty").mkdir()
        for name in ("absent.json", "empty"):
            with self.assertRaisesRegex(replay["ReplayError"], name):
                replay["digest_path"](self.root / name)
            self.assertIsNone(replay["tree_digest"](self.root / name))
            self.assertFalse(replay["is_stored"](self.root / name, None))
            self.assertFalse(replay["is_stored"](self.root / name, replay["digest_json"]([])))

    def test_a_missing_file_in_a_list_is_named(self):
        with patch.dict(replay["digest_files"].__globals__, ROOT=self.root), \
                self.assertRaisesRegex(replay["ReplayError"], "absent.json"):
            replay["digest_files"]([self.root / "absent.json"])

    def test_a_script_key_binds_the_text_of_a_literal_input(self):
        keys = {}
        runner = object.__new__(replay["Runner"])
        runner.compiler = runner.runtime = "0"
        for text in ("one", "two"):
            recipe = {"command": "true", "env": {"NOCTIUM_X": text}}
            runner.inventory = SimpleNamespace(recipes={"scripts": {"check": recipe}})
            with patch.dict(replay["Runner"].script.__globals__, load_step=lambda _: {"ok": True}):
                keys[text] = runner.script("check")
        self.assertNotEqual(keys["one"], keys["two"])


class Programs(unittest.TestCase):
    """Run a stand-in test program through the shared step store."""

    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        source, cls.program = Path(directory.name) / "program.c", Path(directory.name) / "program"
        source.write_text(STAND_IN)
        subprocess.run(["cc", "-o", str(cls.program), str(source)], check=True)

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        folder = Path(directory.name).resolve()
        self.root, self.state = folder / "root", folder / "root/build/state"
        (self.root / "runtime").mkdir(parents=True)
        self.state.mkdir(parents=True)
        self.journal = self.state / "journal"
        scope = replay["run_program"].__globals__
        values = {"ROOT": self.root, "STATE": self.state, "programs_for": self.programs_for}
        for change in (patch.dict(scope, values),
                       patch.dict(os.environ, NATIVE220_JOURNAL=str(self.journal),
                                  NATIVE220_PARAMETERS=str(self.state / "parameters"),
                                  NOCTIUM_CASE_DIR=str(self.state / "case"))):
            change.start()
            self.addCleanup(change.stop)
        (self.state / "case").mkdir()
        self.starts = {"noctium-runtime": "0"}

    def programs_for(self, _options, targets):
        return {targets[-1]: {"path": str(self.program), "sources": {"runtime/tests/x.rs": "0"},
                              "starts": self.starts,
                              "sha256": replay["digest_path"](self.program)}}

    def run_case(self, output, code=0, opens=""):
        case = {"PRINTS": output, "CODE": str(code), "OPENS": opens,
                "RUNS": str(self.state / "runs")}
        with patch.dict(os.environ, case):
            return replay["run_program"]("opaque_cells", ["case"], [], ["--test", "opaque_cells"])

    def runs(self):
        return len((self.state / "runs").read_text().splitlines())

    def test_a_program_gets_the_folder_of_the_pinned_parameters(self):
        self.run_case(GOOD)
        self.assertEqual((self.state / "runs").read_text(), f"{self.state / 'parameters'}\n")

    def test_pass_is_reused_until_an_input_changes(self):
        good = GOOD
        states = [self.run_case(good), self.run_case(good)]
        self.assertEqual([(s["ok"], s["reused"]) for s in states], [(True, False), (True, True)])
        self.assertEqual(self.runs(), 1)
        (self.state / "case/new.zkir").write_text("changed")
        self.assertFalse(self.run_case(good)["reused"])
        self.assertEqual(self.runs(), 2)

    def test_a_build_in_the_default_cargo_target_keeps_the_pass(self):
        target = self.root / "runtime/target"
        target.mkdir(parents=True)
        with patch.dict(os.environ, NOCTIUM_DEFAULT_CARGO_TARGET=str(target)):
            self.run_case(GOOD)
            (target / "built").write_text("new")
            self.assertTrue(self.run_case(GOOD)["reused"])

    def cargo_that_builds(self, source):
        """Give a cargo that copies the source of a started program to its place at every call."""
        program = self.state / "case-program"
        shutil.copy(self.program, program)
        (self.root / "runtime/tests").mkdir()
        (self.root / "runtime/tests/x.rs").touch()
        program.with_name("case-program.d").write_text("case-program: tests/x.rs\n\ntests/x.rs:\n")
        messages = [json.dumps({"executable": str(path), "profile": {"test": test},
                                "target": {"kind": ["bin"], "name": "opaque_cells"}})
                    for path, test in ((self.state / "started", False), (program, True))]
        cargo = self.state / "cargo"
        cargo.write_text("#!/bin/sh\n" + "\n".join([
            shlex.join(["cp", str(source), str(self.state / "started")]),
            shlex.join(["printf", r"%s\n", *messages])]) + "\n")
        cargo.chmod(0o755)
        return cargo

    def test_a_started_program_is_never_older_than_its_source(self):
        source = self.root / "started.rs"
        source.write_text("good")
        with patch.dict(replay["run_program"].__globals__, programs_for=BUILD), \
                patch.dict(os.environ, NATIVE220_CARGO=str(self.cargo_that_builds(source))):
            self.assertFalse(self.run_case(GOOD)["reused"])
            source.write_text("faulty")
            faulty = self.run_case("", code=101)
            self.assertEqual((faulty["ok"], faulty["reused"]), (False, False))
            source.write_text("good")
            self.assertTrue(self.run_case("", code=101)["reused"])
        self.assertEqual((self.state / "started").read_text(), "good")
        self.assertEqual(self.runs(), 2)

    def test_cargo_command_that_selects_nothing_fails(self):
        for output, code, passes, shown in (
                ("test result: ok. 0 passed; 0 failed; 2 ignored\n", 0, False, "NOT RUN opaque"),
                ("", 101, False, ""), (GOOD, 0, True, "")):
            with self.subTest(output=output), contextlib.redirect_stderr(io.StringIO()) as errors, \
                    patch.dict(os.environ, PRINTS=output, CODE=str(code), OPENS="",
                               RUNS=str(self.state / "runs")):
                self.assertEqual(
                    replay["cargo_test"](["test", "--test", "opaque_cells", "--", "case"]), passes)
                self.assertIn(shown, errors.getvalue())
                self.assertEqual("NOT RUN" in errors.getvalue(), bool(shown))

    def cargo(self, arguments, **steps):
        """Run the shim with recorded steps. Return its verdict and what it prints."""
        with patch.dict(replay["cargo_test"].__globals__,
                        run_program=lambda name, *_: {"target": name, **steps[name]}), \
                contextlib.redirect_stderr(io.StringIO()) as errors:
            return replay["cargo_test"](["test", *arguments]), errors.getvalue()

    def test_a_program_without_a_passing_test_is_not_hidden_by_another(self):
        good = {"code": 0, "passed": 1, "tests": {"one": "ok"}, "ok": True}
        crashed = {"code": 101, "passed": 0, "tests": {}, "ok": False}
        idle = {**crashed, "code": 0}
        both = ["--test", "one", "--test", "two"]
        self.assertEqual(self.cargo([*both, "case"], one=good, two=good), (True, ""))
        self.assertEqual(self.cargo([*both, "case"], one=good, two=crashed), (False, ""))
        self.assertEqual(self.cargo([*both, "case"], one=good, two=idle),
                         (False, "NOT RUN two: it executed no test for case\n"))
        self.assertEqual(self.cargo(both, one=good, two=idle),
                         (False, "NOT RUN two: it executed no test\n"))

    def test_each_filter_of_a_command_selects_a_test(self):
        step = {"code": 0, "passed": 2, "ok": True, "tests": {"m::first_case": "ok", "last": "ok"}}
        for words, lost in ((["first", "last"], None), (["first", "gone"], "gone"),
                            (["m::first_case", "last", "--exact"], None),
                            (["first_case", "last", "--exact"], "first_case"),
                            (["first", "--skip", "gone", "--test-threads", "1"], None)):
            with self.subTest(words=words):
                shown = f"NOT RUN {lost}: this filter selected no test\n" if lost else ""
                self.assertEqual(self.cargo(["--test", "one", "--", *words], one=step),
                                 (not lost, shown))

    def test_a_changed_file_that_the_test_opened_runs_it_again(self):
        receipt = self.root / "docs/x-receipt.json"
        receipt.parent.mkdir()
        receipt.write_text("one")
        (self.root / "README.md").write_text("one")
        opens = "../docs/x-receipt.json:../docs/absent.json:>../docs/made:../docs/made:" \
                "@../docs:=../README.md"
        step = self.run_case(GOOD, opens=opens)
        content = replay["receipts"].digest_content
        self.assertEqual(step["opened"], {"docs": content(receipt.parent), "docs/absent.json": None,
                                          "docs/x-receipt.json": content(receipt),
                                          "README.md": content(self.root / "README.md")})
        self.assertTrue(self.run_case(GOOD, opens=opens)["reused"])
        for change in (lambda: receipt.write_text("two"),
                       lambda: (self.root / "docs/absent.json").touch(),
                       lambda: (self.root / "docs/another").touch()):
            change()
            self.assertFalse(self.run_case(GOOD, opens=opens)["reused"])
            (self.root / "docs/absent.json").unlink(missing_ok=True)
            self.run_case(GOOD, opens=opens)
            self.assertTrue(self.run_case(GOOD, opens=opens)["reused"])

    def test_the_key_binds_input_variables_so_their_files_are_not_listed(self):
        kept = self.root / "build/experiments/kept"
        kept.mkdir(parents=True)
        (kept / "x.zkir").touch()
        (kept.parent / "other").touch()
        with patch.dict(os.environ, NOCTIUM_CASE_DIR=str(kept)):
            step = self.run_case(
                GOOD, opens=f"{kept}/x.zkir:{self.state}/case:../build/experiments/other")
        self.assertEqual(list(step["opened"]), ["build/experiments/other"])

    def test_a_run_without_a_recording_is_an_error(self):
        with patch.dict(replay["run_program"].__globals__, recording=lambda _: {}), \
                self.assertRaisesRegex(replay["ReplayError"], "did not record the files"):
            self.run_case(GOOD)
        self.assertFalse(self.run_case(GOOD)["reused"])

    def test_the_compiler_list_names_included_files(self):
        program = self.root / "runtime/target/one-1"
        program.parent.mkdir()
        (self.root / "a b.json").write_text("x")
        program.with_name("one-1.d").write_text(
            "target/one-1: tests/one.rs ../a\\ b.json /usr/x\n\ntests/one.rs:\n../a\\ b.json:\n"
            "/usr/x:\n")
        with self.assertRaisesRegex(replay["ReplayError"], "tests/one.rs is missing"):
            replay["compiled_files"](program)
        (self.root / "runtime/tests").mkdir(exist_ok=True)
        (self.root / "runtime/tests/one.rs").write_text("y")
        self.assertEqual(replay["compiled_files"](program), {
            "runtime/tests/one.rs": replay["sha256"](b"y"), "a b.json": replay["sha256"](b"x")})
        program.with_name("one-1.d").write_text("")
        with self.assertRaisesRegex(replay["ReplayError"], "lists no source"):
            replay["compiled_files"](program)

    def test_zero_tests_and_failures_do_not_count(self):
        empty = "test result: ok. 0 passed; 0 failed\n"
        self.assertFalse(self.run_case(empty)["ok"])
        failed = "test one ... FAILED\ntest result: FAILED. 0 passed; 1 failed\n"
        self.assertFalse(self.run_case(failed, 101)["ok"])
        self.run_case(failed, 101)
        self.assertEqual(self.runs(), 3, "failures must run again")


class ExternalInputs(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name).resolve()

    def compiler(self, name, program=b"program"):
        """Write a script and the program that it starts, and return the script."""
        script = self.directory / name / "compactc"
        script.parent.mkdir()
        script.write_bytes(b"script")
        if program is not None:
            script.with_name("compactc.bin").write_bytes(program)
        return script

    def item(self):
        digest = replay["sha256"]
        return {"path": "compactc", "sha256": digest(b"script"), "starts": {
            "file": "compactc.bin", "sha256": {sys.platform: digest(b"program"), "other": "0"}}}

    def test_the_program_that_a_script_starts_is_pinned_for_each_platform(self):
        good, pinned = self.compiler("good"), replay["is_pinned"]
        link = self.directory / "link"
        link.symlink_to(good)
        self.assertTrue(pinned(good, self.item()))
        self.assertTrue(pinned(link, self.item()))
        self.assertFalse(pinned(good, self.item(), "other"))
        self.assertFalse(pinned(good, self.item(), "unknown"))
        self.assertFalse(pinned(good, {**self.item(), "sha256": "0"}))
        self.assertFalse(pinned(self.compiler("changed", b"another"), self.item()))
        self.assertFalse(pinned(self.compiler("missing", None), self.item()))
        self.assertFalse(pinned(self.directory / "none", self.item()))

    def test_a_compiler_with_another_program_is_passed_over(self):
        changed, good = self.compiler("changed", b"another"), self.compiler("build")
        runner = SimpleNamespace(inventory=SimpleNamespace(
            recipes={"external": {"COMPACTC": self.item()}}))
        find = replay["Runner"].find_external
        with patch.dict(find.__globals__, DOWNLOADS=changed.parent, ROOT=self.directory), \
                patch.dict(os.environ, NOCTIUM_CHECKOUT=str(self.directory / "none")):
            self.assertEqual(find(runner), {"COMPACTC": str(good)})
            good.with_name("compactc.bin").write_bytes(b"another")
            self.assertEqual(find(runner), {})

    def test_missing_parameters_stop_before_the_first_build(self):
        runner = replay["Runner"]
        external = {f"K{k}_SRS": {"path": f"verified-params/bls_midnight_2p{k}", "sha256": "x"}
                    for k in (9, 13, 17)}
        inventory = SimpleNamespace(recipes={**json.loads(replay["RECIPES"].read_bytes()), "external": external})
        for recipe, degree in (({"assemble": "A.go"}, 9), ({"keys": {}}, 9),
                               ({"external": "K13_SRS"}, 13), ("${K17_SRS:?}", 17)):
            with self.subTest(recipe=recipe), patch.dict(os.environ, NOCTIUM_CHECKOUT=str(self.directory)), \
                    patch.dict(runner.__init__.__globals__, ROOT=self.directory, DOWNLOADS=self.directory,
                               replay_cache_digest=lambda: self.fail("runtime build inputs read before preflight")):
                with self.assertRaisesRegex(replay["ReplayError"], f"missing pinned parameters K{degree}_SRS") as error:
                    runner(inventory, self.directory, [recipe])
                self.assertIn(str(self.directory / "build" / external[f"K{degree}_SRS"]["path"]), str(error.exception))
                replay["require_parameters"]([recipe], external, {f"K{degree}_SRS": "verified"})
        replay["require_parameters"]([{"emit": "A.lean"}], external, {})

    def test_only_the_published_zkir_program_makes_keys(self):
        def published_program(path):
            if path.read_bytes() != b"published":
                raise ValueError(path)
            return path, {}

        program = self.directory / "published/zkir-v4"
        program.parent.mkdir()
        runner = SimpleNamespace(inventory=SimpleNamespace(recipes={"external": {}}))
        find = replay["Runner"].find_external
        published = {"PROGRAM": "zkir-v4", "published_program": published_program}
        with patch.dict(find.__globals__, DOWNLOADS=self.directory, ROOT=self.directory,
                        PUBLISHED=published), \
                patch.dict(os.environ, NOCTIUM_CHECKOUT=str(self.directory / "none")):
            for content, found in ((None, {}), (b"own build", {}),
                                   (b"published", {"ZKIR_V4": str(program)})):
                if content is not None:
                    program.write_bytes(content)
                self.assertEqual(find(runner), found)

    def test_the_recipes_pin_the_compact_compiler_program(self):
        item = json.loads(replay["RECIPES"].read_bytes())["external"]["COMPACTC"]
        self.assertEqual(item["starts"]["file"], "compactc.bin")
        self.assertEqual(set(item["starts"]["sha256"]), {"darwin", "linux"})


    def test_reference_output_belongs_to_the_compiler_program_and_the_runtime(self):
        class Key(Exception):
            pass

        def key(value):
            raise Key(json.dumps(value))
        oracle = replay["Runner"].oracle
        external = json.loads(replay["RECIPES"].read_bytes())["external"]

        def key_of(change):
            changed = copy.deepcopy(external)
            change(changed)
            runner = SimpleNamespace(inventory=SimpleNamespace(recipes={"external": changed}))
            with patch.dict(oracle.__globals__, digest_json=key, digest_files=lambda _: "",
                            compact_reads=lambda _: []), self.assertRaises(Key) as caught:
                oracle(runner, {"compact": "x.mjs"})
            return caught.exception.args
        first = key_of(lambda _: None)
        self.assertEqual(key_of(lambda _: None), first)
        for change in (lambda e: e["COMPACTC"]["starts"]["sha256"].update(linux="0"),
                       lambda e: e["COMPACTC"].update(sha256="0"),
                       lambda e: e["COMPACT_RUNTIME"].update(sha256="0")):
            self.assertNotEqual(key_of(change), first)
        with patch.dict(oracle.__globals__, COMPACT_FLAGS=["--skip-zk"]):
            self.assertNotEqual(key_of(lambda _: None), first)


class Commands(unittest.TestCase):
    def test_bundle_digests_come_from_the_bundles_of_this_run(self):
        with tempfile.TemporaryDirectory() as directory:
            for name in ("prior", "next"):
                (Path(directory) / name).mkdir()
                (Path(directory) / name / "manifest.json").write_text(name)
            runner = SimpleNamespace(part=lambda part: Path(directory) / part["assemble"])
            item = {"manifestsOf": {"a": {"assemble": "prior"}, "b": {"assemble": "next"}}}
            self.assertEqual(
                json.loads(replay["Runner"].value(runner, item, "")),
                {"a": replay["sha256"](b"prior"), "b": replay["sha256"](b"next")})

    def test_a_bundle_needs_its_recorded_plan_circuit_and_verifier_key(self):
        part = {"assemble": "A.one", "source": "tests/A.lean", "roles": []}
        name = "tests/A.lean#A.one"
        files = {"circuit": b"c", "verifierKey": b"v", "plan": b"p", "abi": b"a"}
        good = {role: replay["sha256"](files[role]) for role in ("plan", "circuit", "verifierKey")}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for role, content in files.items():
                (root / role).write_bytes(content)
            (root / "manifest.json").write_text(json.dumps(
                {"entries": [{"role": role, "path": role} for role in files]}))
            runner = SimpleNamespace(assembled=lambda _: root)
            resolve = replay["Runner"].part
            with patch.dict(resolve.__globals__, BUNDLE_DIGESTS=root / "digests.json"):
                (root / "digests.json").write_text(json.dumps({name: good}))
                self.assertEqual(resolve(runner, part), root)
                for role in good:
                    (root / "digests.json").write_text(json.dumps({name: {**good, role: "0" * 64}}))
                    with self.assertRaises(replay["ReplayError"]) as refused:
                        resolve(runner, part)
                    self.assertEqual(str(refused.exception), f"key bundle {name}: {role} was "
                                                             f"{'0' * 64}, is {good[role]}")
                (root / "digests.json").write_text("{}")
                with self.assertRaisesRegex(replay["ReplayError"], "plan was never recorded"):
                    resolve(runner, part)

    def test_only_an_update_records_bundle_digests(self):
        part = {"assemble": "A.one", "source": "tests/A.lean", "roles": []}
        with tempfile.TemporaryDirectory() as directory:
            root, command = Path(directory), replay["bundles"]
            (root / "digests.json").write_text('{"tests/Old.lean#Old.one": {}}')
            (root / "recipes.json").write_text(json.dumps({"tree": {"": part}}))
            (root / "suites.json").write_text(json.dumps({"manifestsOf": {"a": [part]}}))
            with patch.dict(command.__globals__, STATE=root, BUNDLE_DIGESTS=root / "digests.json",
                            RECIPES=root / "recipes.json", SUITES=root / "suites.json",
                            Inventory=lambda: None, bundle_digests=lambda _: {"circuit": "c"},
                            Runner=lambda *_: SimpleNamespace(assembled=lambda _: root)), \
                    contextlib.redirect_stdout(io.StringIO()) as printed:
                before = (root / "digests.json").read_text()
                self.assertEqual(command(SimpleNamespace(update=False)), 1)
                self.assertEqual((root / "digests.json").read_text(), before)
                self.assertIn("tests/Old.lean#Old.one: was {}, is None", printed.getvalue())
                self.assertEqual(command(SimpleNamespace(update=True)), 0)
                self.assertEqual(json.loads((root / "digests.json").read_text()),
                                 {"tests/A.lean#A.one": {"circuit": "c"}})
                self.assertEqual(command(SimpleNamespace(update=False)), 0)

    def test_equal_circuits_keep_a_key_file_for_each_entrypoint(self):
        with tempfile.TemporaryDirectory() as directory:
            state = Path(directory)
            tool = state / "tool"
            tool.write_text('#!/bin/sh\necho key > "$3"\necho key > "$4"\n')
            tool.chmod(0o755)
            runner = SimpleNamespace(value=lambda item, _: {"ZKIR_V4": tool}[item["external"]],
                                     parameters=lambda: "", environment={})
            make = replay["Runner"].native_keys
            step = {"files": {"A.one.zkir": CIRCUIT, "A.two.zkir": CIRCUIT}}
            with patch.dict(make.__globals__, STATE=state, emit=lambda *_: (step, state)):
                for entry in ("A.one", "A.two", "A.one"):
                    keys = make(runner, {"emit": "a.lean", "roles": []}, entry)
                    self.assertTrue((keys / f"{entry}.prover").is_file())
                    self.assertTrue((keys / f"{entry}.verifier").is_file())

    def test_a_row_runs_the_checks_that_reproduce_its_receipts(self):
        inventory = replay["Inventory"]()
        key, name = "C-ADT-LIST-ITERATOR", "packaged_swift_snapshot_pages"
        self.assertNotIn(name, inventory.rows[key]["observation"]["checks"])
        self.assertNotIn(name, inventory.checks(key))
        self.assertIn("deep_opaque_bytes_list", inventory.programs(key))
        self.assertNotIn(name, inventory.recipes_for(key)["scripts"])
        page_test = "sdk/swift/Tests/NoctiumTests/DeepOpaqueBytesListPageTests.swift"
        self.assertNotIn(page_test, replay["row_reads"](inventory, key))
        self.assertIn(ROOT / page_test,
                      replay["script_reads"](inventory.recipes["scripts"][name]))
        self.assertIn(ROOT / "tests/swift-snapshot-pages.sh",
                      replay["script_reads"](inventory.recipes["scripts"][name]))
        self.assertTrue(all(any(ROOT.glob(pattern)) for recipe in
                            inventory.recipes["scripts"].values()
                            for pattern in recipe.get("reads", [])))
        digests = []
        for check in ("a_check_without_a_recipe", "another_check_without_a_recipe"):
            for receipt_name in inventory.rows[key]["row"]["evidence"]:
                inventory.recipes["receiptChecks"][receipt_name] = check
            digests.append(replay["row_inputs"](inventory, key, "shared"))
        self.assertNotEqual(*digests)

    def test_two_variables_in_one_name_stand_for_any_text(self):
        with tempfile.NamedTemporaryFile("w", suffix=".sh") as script:
            script.write('lean "proofs/$stem$part.lean" "tests/$stem$part"\n')
            script.flush()
            self.assertIn(ROOT / "proofs/EitherKeyRules.lean", replay["shell_reads"](Path(script.name)))

    def test_a_script_is_bound_to_the_files_it_names(self):
        reads = replay["command_reads"]
        pages = "sdk/swift/Tests/NoctiumTests/Fixtures/NestedFieldBoolMap/compact.json"
        for how, script, file in (
                ("bare word", "tests/scalars/bounded-history.sh",
                 "scripts/proofs/BoundedScalarsHistoryReplay.lean"),
                ("loop variable", "tests/scalars/bounded-history.sh",
                 "proofs/BoundedScalarsReconstruction.lean"),
                ("assigned variable", "tests/swift-snapshot-pages.sh", pages),
                ("another script", "scripts/check-source.sh", "examples/Disclosure.lean"),
                ("import", "scripts/proofs/BoundedScalarsHistoryReplay.lean",
                 "proofs/BoundedScalarsObservedHistory.lean"),
                ("program", "scripts/check-native-220.py", "docs/compatibility/native-220.json")):
            with self.subTest(how):
                self.assertIn(ROOT / file, reads(f"run {script} {{output}}"))
        inputs = reads("bash tests/disclosure-cli.sh")
        self.assertEqual([p for p in inputs if ".lake" in p.relative_to(ROOT).parts], [])

    def failures(self, step, folder, passes=True):
        """Replay a row that has one command and one named check."""
        row = replay["RowReplay"].__new__(replay["RowReplay"])
        row.runner = SimpleNamespace(scratch=Path(folder))
        row.inventory = SimpleNamespace(checks=lambda _: ["reproduces"], lean_sources=lambda _: [])
        row.command = lambda _: ("memo", step)
        row.emissions = lambda _: ({}, {}, [])
        row.receipts = lambda *_: {}
        row.named_check = lambda *_: (["step"], passes)
        with patch.dict(row.replay.__func__.__globals__, STATE=Path(folder),
                        load_step=lambda _: step):
            return row.replay("X")["failures"]

    def test_a_failed_receipt_check_fails_the_row(self):
        step = {"kind": "command", "ok": True, "steps": [], "log": "x"}
        with tempfile.TemporaryDirectory() as folder:
            self.assertEqual(self.failures(step, folder, passes=False),
                             [{"check": "reproduces", "log": "x"}])

    def test_a_failed_command_names_the_filter_that_selected_nothing(self):
        step = {"kind": "command", "ok": False, "steps": [], "log": "x"}
        with tempfile.TemporaryDirectory() as folder:
            log = Path(folder) / "x"
            log.write_text("running 0 tests\nNOT RUN gone: this filter selected no test\n")
            self.assertEqual(self.failures(step, folder), [
                {"check": "row command", "log": "x",
                 "notRun": ["gone: this filter selected no test"]}])
            log.write_text("error: another reason\n")
            self.assertEqual(self.failures(step, folder), [{"check": "row command", "log": "x"}])

    def test_a_script_runs_again_when_a_listed_file_changes(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "page.swift").write_text("one")
            recipe = {"command": "true", "reads": ["*.swift"]}
            runner = SimpleNamespace(inventory=SimpleNamespace(
                recipes={"scripts": {"check": recipe}}), compiler="c", runtime="r")
            script = replay["Runner"].script
            with patch.dict(script.__globals__, ROOT=root, load_step=lambda _: {"ok": True}):
                first = script(runner, "check")
                self.assertEqual(script(runner, "check"), first)
                (root / "page.swift").write_text("two")
                self.assertNotEqual(script(runner, "check"), first)

    def test_a_reused_pass_keeps_its_own_log(self):
        """A later red run of the same command must not overwrite the log of a stored pass."""
        shell = replay["Runner"].shell
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            runner = SimpleNamespace(scratch=root, external={}, environment=dict(os.environ))
            with patch.dict(shell.__globals__, STATE=root, ROOT=root):
                (root / "logs").mkdir()
                logs = []
                for key, text, ok in (("a", "good", True), ("b", "faulty", False)):
                    (root / "source").write_text(text)
                    step = shell(runner, key, "cat source; grep -q good source")
                    self.assertEqual(step["ok"], ok)
                    logs.append(root / step["log"])
            self.assertEqual([log.read_text() for log in logs], ["good", "faulty"])

    def test_generated_inputs_follow_the_runtime_they_link(self):
        generated = replay["Runner"].generated
        with tempfile.TemporaryDirectory() as folder:
            def shell(_key, command, _):
                Path(command.split()[-1]).mkdir()
                return {"ok": True, "log": "x"}
            made = {}
            for runtime in ("one", "two"):
                runner = SimpleNamespace(compiler="c", runtime=runtime, shell=shell)
                with patch.dict(generated.__globals__, STATE=Path(folder)):
                    made[runtime] = generated(runner, "make {output}")
                    self.assertEqual(generated(runner, "make {output}"), made[runtime])
        self.assertNotEqual(made["one"], made["two"])

    def test_a_witness_bundle_carries_its_binding_and_control(self):
        class Found(Exception):
            pass

        def found(value):
            raise Found(value[4].keys())
        assemble = replay["Runner"].assembled
        runner = SimpleNamespace(native_keys=lambda *_: ROOT, runtime="r")
        part = {"assemble": "A.one", "source": "tests/ShieldedReceive.lean", "roles": []}
        roles = {}
        compiler = SimpleNamespace(digest="c" * 64, header=ROOT / "runtime/include/noctium_native.h")

        def identify(root, source, profile, toolchain, *contracts):
            self.assertEqual(contracts, ("tests/Other.lean",))
            return compiler

        for witness in (True, False):
            with patch.dict(assemble.__globals__, committed_compiler=identify,
                            emit=lambda *_: ({}, ROOT), digest_json=found,
                            digest_path=lambda _: "d"), self.assertRaises(Found) as caught:
                assemble(runner, {**part, "witness": witness, "contracts": ["tests/Other.lean"]})
            [roles[witness]] = caught.exception.args
        self.assertEqual(roles[True] - roles[False], {"witnessBinding", "witnessControl"})

    def test_the_bundler_makes_the_keys_from_the_pinned_parameters(self):
        assemble = replay["Runner"].assembled
        with tempfile.TemporaryDirectory() as directory:
            state = Path(directory)
            cargo = state / "cargo"
            cargo.write_text('#!/bin/sh\nfor bundle; do :; done\nmkdir "$bundle"\n'
                             'echo "$MIDNIGHT_PP" > "$bundle/parameters"\n')
            cargo.chmod(0o755)
            runner = SimpleNamespace(runtime="r", environment={"PATH": os.environ["PATH"]},
                                     parameters=lambda: "/pinned")
            compiler = SimpleNamespace(digest="d" * 64,
                                       header=ROOT / "runtime/include/noctium_native.h")
            part = {"assemble": "A.one", "source": "tests/ShieldedReceive.lean", "roles": []}
            with patch.dict(assemble.__globals__, STATE=state, emit=lambda *_: ({}, ROOT),
                            digest_json=lambda _: "key", digest_path=lambda _: "d",
                            real_tool=lambda _: str(cargo),
                            committed_compiler=lambda *_: compiler):
                bundle = assemble(runner, part)
            self.assertEqual((bundle / "parameters").read_text(), "/pinned\n")
            recipe = json.loads((bundle.parent / "recipe.json").read_text())
        self.assertEqual((recipe["schemaVersion"], recipe["compilerDigest"]), (2, "d" * 64))
        self.assertEqual({item["role"] for item in recipe["files"]},
                         {"source", "circuit", "plan", "metadata", "abi", "profile", "toolchain"})

    def test_sibling_modules_compile_by_repository_path(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "tests").mkdir()
            (root / "tests/A.lean").write_text("import B\n")
            (root / "tests/B.lean").touch()
            (root / "lake").write_text(f'#!/bin/sh\necho "$5" >> {root}/log\n')
            (root / "lake").chmod(0o755)
            command = replay["lean_command"]
            with patch.dict(command.__wrapped__.__globals__, ROOT=root, STATE=root), \
                    patch.dict(os.environ, NATIVE220_LAKE=str(root / "lake")), \
                    command("tests/A.lean"):
                self.assertEqual((root / "log").read_text(), "tests/B.lean\n")

    def test_localnet_modules_need_the_localnet_feature(self):
        locations = replay["test_locations"]()
        name = "a_node_behind_the_replayed_snapshot_is_refused"
        self.assertEqual(locations[name], [("--lib", False, True)])

    def test_cargo_filters_and_flags(self):
        options, targets, rest = replay["parse_cargo"](
            "+1.100.0 test --locked --test cells name -- --ignored".split())
        self.assertEqual((options, targets, rest), (
            ["--locked"], ["--test", "cells"], ["name", "--ignored"]))

    def test_recorded_command_runs_through_the_shims(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("lake", "cargo", "rm", "mktemp"):
                replay["write_shim"](root / name)
            (root / "kept").touch()
            environment = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}",
                           "TMPDIR": directory, "NATIVE220_MKTEMP": shutil.which("mktemp")}
            result = subprocess.run(
                ["bash", "-c", f'rm -r {root}/kept; mktemp -d "$PWD/x.XXXX"; cargo +1.100.0 build'],
                env=environment, capture_output=True, text=True, check=False, timeout=60)
            self.assertTrue((root / "kept").exists())
            self.assertEqual(Path(result.stdout.strip()).parent, root)
            self.assertIn("unsupported cargo command", result.stderr)
            self.assertEqual(result.returncode, 1)

    def test_a_recorded_command_gets_the_folder_of_the_pinned_parameters(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            (root / "pinned").touch()
            runner = object.__new__(replay["Runner"])
            runner.scratch, runner.compiler, runner.runtime = root, "c", "r"
            runner.external = {"K7_SRS": str(root / "pinned"), "ZKIR_V4": "/zkir"}
            with patch.dict(os.environ, NATIVE220_PARAMETERS="/of/an/earlier/run",
                            NATIVE220_LAKE="/lake", NATIVE220_CARGO="/cargo"):
                folder = Path(runner.shim_environment()["NATIVE220_PARAMETERS"])
            self.assertEqual({path.name: path.resolve() for path in folder.iterdir()},
                             {"bls_midnight_2p7": root / "pinned"})

    def test_compile_command_without_a_target_uses_the_current_profile(self):
        shim, asked = replay["lake_shim"], []
        command = "env lean --run NoctiumMain.lean compile tests/A.lean --emit ledger".split()

        def emit(source, roles):
            asked.append((source, roles))
            return {"ok": True}, emitted

        with tempfile.TemporaryDirectory() as directory, \
                patch.dict(shim.__globals__, ROOT=Path(directory), emit=emit), \
                patch.dict(os.environ):
            os.environ.pop("LEAN_PATH", None)
            emitted = Path(directory) / "emitted"
            emitted.mkdir()
            (emitted / "noctium.json").write_text("{}")
            for name, target in (("default", []), ("named", ["--target", replay["PROFILE"]])):
                output = Path(directory) / name
                self.assertTrue(shim([*command, *target, "--output", str(output)]))
                self.assertEqual((output / "noctium.json").read_text(), "{}")
            with self.assertRaisesRegex(replay["ReplayError"], "unsupported target old.json"):
                shim([*command, "--target", "old.json", "--output", str(Path(directory) / "old")])
        self.assertEqual(asked, [("tests/A.lean", ["ledger"])] * 2)

    def test_changed_files_select_affected_rows(self):
        inventory = replay["Inventory"]()

        def selected(*changed):
            arguments = type("Arguments", (), {"rows": None, "changed": list(changed)})
            with patch.dict(replay["select_rows"].__globals__, row_outcome=outcomes.get):
                return replay["select_rows"](inventory, arguments)
        outcomes = {key: {"reads": {}} for key in inventory.rows}
        outcomes["C-ADT-CELL-READ"] = {"reads": {"docs/development/x-receipt.json": "0"}}

        for shared in ("Noctium/IR.lean", "Noctium/ArtifactRole.lean", "Main.lean"):
            self.assertEqual(len(selected(shared)), 220)
        self.assertIn("C-ADT-COUNTER-INCREMENT", selected("tests/compact/counter-amounts.mjs"))
        self.assertEqual(len(selected("runtime/src/lib.rs")), 220)
        cells = selected("tests/OpaqueCells.lean")
        self.assertIn("C-ADT-CELL-READ", cells)
        self.assertLess(len(cells), 30)
        self.assertEqual(selected("README.md"), [])
        self.assertEqual(selected("docs/development/x-receipt.json"), ["C-ADT-CELL-READ"])
        del outcomes["C-ADT-CELL-READ"]  # Nobody knows yet what the tests of this row read.
        self.assertEqual(selected("README.md"), ["C-ADT-CELL-READ"])

    def test_outcome_depends_on_command_and_recipe_inputs(self):
        inventory = replay["Inventory"]()
        key = "C-EVENT-EMIT"
        reads = replay["row_reads"](inventory, key)
        self.assertLessEqual({"contracts/EventAssertionRollback.lean", "tests/test_event_receipts.py",
                              "scripts/check-standard-helper-event-delivery.py"}, reads)
        before = replay["row_inputs"](inventory, key, "shared")
        self.assertEqual(replay["row_inputs"](inventory, key, "shared"), before)
        self.assertNotEqual(replay["row_inputs"](inventory, key, "other"), before)
        inventory.recipes["commands"][key] = "true"
        self.assertNotEqual(replay["row_inputs"](inventory, key, "shared"), before)

    def test_live_row_reads_the_allowed_partial_outcomes(self):
        reads = replay["row_reads"](replay["Inventory"](), "C-ADT-KERNEL-CHECKPOINT")
        self.assertIn("docs/compatibility/native-live-recipes.json", reads)

    def test_a_row_with_a_key_bundle_depends_on_the_recorded_digests(self):
        inventory, name = replay["Inventory"](), "docs/compatibility/key-bundle-digests.json"
        reads = {key: replay["row_reads"](inventory, key) for key in inventory.rows}
        bound = {key for key in reads if name in reads[key]}
        self.assertLessEqual({"C-ARTIFACT-ZKIR", "C-SDK-MAINTENANCE"}, bound)
        self.assertNotIn("C-ADT-CELL-READ", bound)
        inputs = replay["row_inputs"]
        before = inputs(inventory, "C-ARTIFACT-ZKIR", "shared")
        unchanged = inputs(inventory, "C-ADT-CELL-READ", "shared")
        with tempfile.TemporaryDirectory(dir=ROOT) as directory:
            digests = Path(directory) / "digests.json"
            digests.write_text('{"tests/A.lean#A.one": {}}')
            with patch.dict(inputs.__globals__, BUNDLE_DIGESTS=digests):
                self.assertNotEqual(inputs(inventory, "C-ARTIFACT-ZKIR", "shared"), before)
                self.assertEqual(inputs(inventory, "C-ADT-CELL-READ", "shared"), unchanged)

    def test_stored_outcomes_belong_to_one_target(self):
        shared = replay["shared_inputs"]
        with patch.dict(shared.__globals__, compiler_digest=lambda: "", replay_cache_digest=lambda: ""):
            before = shared()
            self.assertEqual(shared(), before)
            with patch.dict(shared.__globals__, BUILD_OPTIONS=["--features", "other"]):
                self.assertNotEqual(shared(), before)

    def test_only_experiment_output_is_cleared(self):
        with tempfile.TemporaryDirectory() as directory, \
                patch.dict(replay["clear_output"].__globals__, ROOT=Path(directory)):
            old = Path(directory) / "build/experiments/scope/old.zkir"
            kept = Path(directory) / "docs/kept.md"
            for path in (old, kept):
                path.parent.mkdir(parents=True)
                path.touch()
            replay["clear_output"](old.parent)
            self.assertFalse(old.exists())
            with self.assertRaisesRegex(replay["ReplayError"], "already holds files"):
                replay["clear_output"](kept.parent)
            self.assertTrue(kept.exists())

    def test_each_row_has_one_command_with_inputs_that_the_runner_sets(self):
        inventory = replay["Inventory"]()
        given = {*inventory.recipes["external"], "ZKIR_V4", "PWD"}
        for key, entry in inventory.rows.items():
            with self.subTest(row=key):
                command = inventory.command(key)
                self.assertNotIn("replay", entry["observation"])
                self.assertNotIn("--target", command)
                self.assertNotIn("git rev-parse", command)
                used = set(re.findall(r"\$\{?([A-Za-z_]\w*)", command))
                self.assertLessEqual(used - set(re.findall(r"\b(\w+)=", command)), given)

    def test_a_command_sets_the_inputs_of_each_ignored_test_that_it_runs(self):
        inventory = replay["Inventory"]()
        recipes = inventory.recipes
        for key in inventory.rows:
            for call in re.split(r"&&|;", inventory.command(key)):
                if "cargo " not in call or "ignored" not in call:
                    continue
                variables, call = call.split("cargo ", 1)
                program = re.search(r"--test (\w+)", call)
                target = recipes["targets"].get(program[1] if program else "--lib", {})
                named = [word.split("::")[-1] for word in call.split()]
                with self.subTest(row=key, call=call.strip()):
                    self.assertFalse(set(named) & recipes["scripts"].keys())
                    own = [recipes["tests"][name] for name in named if name in recipes["tests"]]
                    for recipe in own or [target]:
                        inputs = recipe.get("env", {})
                        self.assertTrue(not inputs or any(f"{n}=" in variables for n in inputs),
                                        f"sets none of {sorted(inputs)}")

    def test_replay_includes_new_lean_evidence_and_retained_programs_once(self):
        inventory = replay["Inventory"]()
        key = "C-LANG-TUPLE"
        row = inventory.rows[key]["row"]
        valid = "tests/OrdinaryTupleInputs.lean"
        invalid = "tests/OrdinaryTupleInputsInvalid.lean"
        retained = "tests/Disclosure.lean"
        row["result"]["files"] = {valid: "old", retained: "old"}
        row["evidence"] = [valid, invalid, "runtime/tests/native_counter.rs"]
        self.assertEqual(inventory.lean_sources(key), sorted([valid, invalid, retained]))
        self.assertEqual(inventory.rejections[invalid]["errors"], ["tuple index 2 is out of bounds"])

    def test_open_rows_select_current_checks_without_editing_archived_outcomes(self):
        inventory = replay["Inventory"]()
        replacements = {
            "C-ADT-MAP-INSERTCOIN": "binary_keys_use_the_exact_compact_atom",
            "C-STDLIB-SERIALIZE": "p256_wire_roles_refuse_at_scalar_modulus_and_bind_outputs",
            "C-STDLIB-DESERIALIZE": "p256_wire_roles_refuse_at_scalar_modulus_and_bind_outputs",
        }
        self.assertEqual(set(inventory.recipes["replayChecks"]), set(replacements))
        for key, current in replacements.items():
            entry = inventory.rows[key]
            archived = json.loads((ROOT / entry["record"]).read_bytes())["observations"][key]
            self.assertEqual(inventory.records[entry["record"]]["observations"][key], archived)
            self.assertIn(current, inventory.checks(key))
            old = ("a_contract_with_an_opaque_byte_key_is_not_deployed" if key.startswith("C-ADT-")
                   else "p256_wire_roles_reduce_at_scalar_modulus_and_bind_outputs")
            expected = [current if check == old else check for check in archived["checks"]]
            if key == "C-ADT-MAP-INSERTCOIN":
                needed = "typed_coin_keys_require_an_existing_parent_and_an_unused_leaf"
                if needed not in expected:
                    expected.append(needed)
            self.assertEqual(entry["observation"]["checks"], expected)

    def test_every_recorded_check_has_a_recipe(self):
        inventory = replay["Inventory"]()
        recipes = inventory.recipes
        for key, entry in inventory.rows.items():
            for name in entry["observation"]["checks"]:
                function = name.split("::")[-1]
                if name in recipes["scripts"] or function in inventory.command(key):
                    continue
                with self.subTest(row=key, check=name):
                    (target, ignored, _), = inventory.locations[function]
                    self.assertTrue(not ignored or name in recipes["tests"]
                                    or target in recipes["targets"])


class Emission(unittest.TestCase):
    """Check compiler cache keys."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        for name, text in {"Noctium/Used.lean": "", "Noctium/Other.lean": "",
                           "Noctium.lean": "import Noctium.Used\n", "profiles/p.json": "{}",
                           "lean-toolchain": "", "lake-manifest.json": "",
                           "tests/C.lean": "import contracts.C\n", "contracts/C.lean": "import Noctium\n",
                           "library/Noctium.olean.hash": "1", "library/Noctium/Used.olean.hash": "1",
                           "library/Noctium/Other.olean.hash": "1"}.items():
            self.write(name, text)
        self.build("one")
        settings = {"ROOT": self.root, "STATE": self.root / "state",
                    "COMPILER": self.root / "compiler", "LIBRARY": self.root / "library",
                    "lean_command": lambda _: contextlib.nullcontext([])}
        for change in (patch.dict(replay["emit"].__globals__, settings), patch.dict(os.environ)):
            change.start()
            self.addCleanup(change.stop)
        os.environ.pop("NATIVE220_COMPILER", None)
        for cached in ("lean_closure", "library_modules"):
            replay[cached].cache_clear()
            self.addCleanup(replay[cached].cache_clear)

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def build(self, output, status=0):
        self.write("compiler", "#!/bin/sh\nfor last; do :; done\necho run >> runs\nmkdir -p \"$last\"\n"
                               f"echo {output} > \"$last/C.zkir\"\nexit {status}\n")
        (self.root / "compiler").chmod(0o755)

    def emitted(self):
        step, output = replay["emit"]("tests/C.lean", [])
        runs = (self.root / "runs").read_text().count("run")
        return (output / "C.zkir").read_text().strip(), step["ok"], runs

    def test_output_of_an_older_build_is_not_reused(self):
        self.assertEqual(self.emitted(), ("one", True, 1))
        self.assertEqual(self.emitted(), ("one", True, 1))
        self.write("Noctium/Used.lean", "-- changed\n")
        self.assertEqual(self.emitted(), ("one", True, 2))
        self.build("two")
        self.assertEqual(self.emitted(), ("two", True, 3))

    def test_a_rebuilt_library_module_and_a_target_count(self):
        self.emitted()
        self.write("library/Noctium/Other.olean.hash", "2")
        self.assertEqual(self.emitted()[2], 1)
        self.write("library/Noctium/Used.olean.hash", "2")
        self.assertEqual(self.emitted()[2], 2)
        self.write("profiles/p.json", "{ }")
        self.assertEqual(self.emitted()[2], 3)

    def test_an_unbuilt_import_is_an_error(self):
        (self.root / "library/Noctium/Used.olean.hash").unlink()
        for check in (lambda: self.emitted(), lambda: replay["lean_check"]("tests/C.lean")):
            with self.assertRaisesRegex(replay["ReplayError"], "Noctium.Used, which is not built"):
                check()

    def test_a_failure_is_an_error_and_is_not_reused(self):
        self.build("bad", status=1)
        origin = {self.root / "C.zkir": {"source": "tests/C.lean", "roles": []}}
        for runs in (1, 2):
            with self.assertRaisesRegex(replay["ReplayError"], "C.lean did not compile"):
                replay["compare_artifacts"](origin)
            self.assertEqual((self.root / "runs").read_text().count("run"), runs)

    def test_a_program_that_writes_a_fixture_is_run(self):
        self.write("bin/lean", "#!/bin/sh\nmkdir -p \"$3\" && echo \"$1 $2\" > \"$3/A.zkir\"\n")
        (self.root / "bin/lean").chmod(0o755)
        os.environ["PATH"] = f"{self.root / 'bin'}:{os.environ['PATH']}"
        fixture = self.root / "A.zkir"
        origin = {fixture: {"program": "tests/C.lean"}}
        fixture.write_text("--run tests/C.lean\n")
        self.assertEqual(replay["compare_artifacts"](origin), (1, {}))
        fixture.write_text("junk")
        self.assertEqual(list(replay["compare_artifacts"](origin)[1]), [fixture])

    def test_a_build_names_the_compiler_for_later_steps(self):
        calls = []

        def finish(command, *_, **__):
            calls.append(command)
            return 0, "", 0
        with patch.dict(replay["emit"].__globals__, run_logged=finish, real_tool=str):
            replay["build_compiler"]({"tests/C.lean"})
            first = os.environ["NATIVE220_COMPILER"]
            self.build("two")
            replay["build_compiler"]({"tests/C.lean"})
        self.assertNotEqual(first, os.environ["NATIVE220_COMPILER"])
        self.assertEqual(calls[0], ["lake", "build", "noctium", "+Noctium", "+Noctium.Cli", "+Noctium.Used"])


class CommittedArtifacts(unittest.TestCase):
    """A check may read a committed circuit only while the compiler still emits it."""

    def compare(self, origin, content=b"current", name="C.go.zkir", compiled=None):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / name
            path.write_bytes(content)
            runner = replay["Runner"].__new__(replay["Runner"])
            runner.inventory = SimpleNamespace(committed=lambda _: {path: origin})
            runner.external = {}
            if compiled is not None:
                compiler = Path(folder) / "compactc"
                compiler.write_text("#!/bin/sh\n[ \"$1 $2\" = '--feature-ledger-10 --skip-zk' ] || exit 1\n"
                                    f"mkdir -p \"$4/zkir\" && printf {compiled} > \"$4/zkir/go.zkir\"\n")
                compiler.chmod(0o755)
                runner.external = {"COMPACTC": str(compiler)}
            emitted = {"ok": True, "files": {"C.go.zkir": replay["sha256"](b"current")}}
            calls = []
            with patch.dict(runner.committed_inputs.__func__.__globals__, ROOT=Path(folder),
                            emit=lambda *a: calls.append(a) or (emitted, Path(folder))):
                return runner.committed_inputs("check"), calls

    def test_an_artifact_must_equal_the_current_output(self):
        origin = {"source": "tests/C.lean", "roles": ["ledger"]}
        self.assertEqual(self.compare(origin),
                         (1, [("tests/C.lean", ["ledger"], None)]))
        with self.assertRaisesRegex(replay["ReplayError"],
                                    "check reads files that differ .* output: C.go.zkir"):
            self.compare(origin, b"older")

    def test_generated_bindings_are_checked_at_their_emitted_paths(self):
        origins = replay["committed_origins"](json.loads(replay["RECIPES"].read_bytes())["committed"])
        bindings = [path for path in replay["fixture_files"]() if path.suffix in (".rs", ".ts")]
        self.assertEqual(len(bindings), 3)
        for path in bindings:
            language = "rust" if path.suffix == ".rs" else "typescript"
            name = f"bindings/{language}/{path.name}"
            calls = []
            def generate(source, roles, arguments):
                calls.append(arguments)
                return {"ok": True, "files": {name: replay["digest_path"](path)}}, ROOT

            with self.subTest(path=path), patch.dict(replay["emit"].__globals__, emission=generate):
                self.assertEqual(replay["compare_artifacts"]({path: origins[path]}), (1, {}))
                self.assertEqual(calls[0][-3:], ["--bindings", language, "--output"])

    def test_a_renamed_artifact_is_compared(self):
        origin = {"source": "tests/C.lean", "roles": []}
        with self.assertRaisesRegex(replay["ReplayError"], "circuit.zkir"):
            self.compare(origin, name="circuit.zkir")
        self.assertEqual(self.compare(origin | {"as": "C.go.zkir"}, name="circuit.zkir"),
                         (1, [("tests/C.lean", [], None)]))

    def test_an_exception_must_keep_its_digest(self):
        origin = {"reason": "written by hand", "sha256": replay["sha256"](b"current")}
        self.assertEqual(self.compare(origin), (0, []))
        with self.assertRaisesRegex(replay["ReplayError"], "differ .* output: C.go.zkir"):
            self.compare(origin, b"junk")
        with self.assertRaisesRegex(replay["ReplayError"], "differ .* output: C.go.zkir"):
            self.compare({"reason": "no digest"})

    def test_a_compact_circuit_must_equal_the_output_of_the_pinned_compiler(self):
        origin = {"compact": "C.compact", "as": "go.zkir", "sha256": replay["sha256"](b"current")}
        self.assertEqual(self.compare(origin, compiled="current"), (1, []))
        with self.assertRaisesRegex(replay["ReplayError"], "C.go.zkir needs the pinned Compact"):
            self.compare(origin)
        for content, compiled in ((b"current", "newer"), (b"older", "current")):
            with self.subTest(content=content, compiled=compiled), \
                    self.assertRaisesRegex(replay["ReplayError"], "differ .* output: C.go.zkir"):
                self.compare(origin, content, compiled=compiled)

    def test_two_recipes_cannot_name_one_file(self):
        with self.assertRaisesRegex(replay["ReplayError"], "two recipes name c/A.zkir"):
            replay["committed_origins"]({"c": {"files": ["A.zkir"]}, "c/A.zkir": {}})

    def test_the_recipes_cover_every_artifact_that_a_check_reads(self):
        inventory = replay["Inventory"]()
        found = {}
        for key in inventory.rows:
            found |= inventory.committed_recipes(key)
        self.assertGreater(len([f for f, o in found.items() if "source" in o]), 90)
        self.assertLessEqual(replay["fixture_files"](), inventory.origins.keys())
        for path, origin in inventory.origins.items():
            with self.subTest(path=path):
                self.assertTrue(path.is_file())
                self.assertEqual(1, len(origin.keys() & {"source", "program", "compact",
                                                                  "reason"}))
                self.assertTrue((ROOT / (origin.get("source") or origin.get("program")
                                         or origin.get("compact") or ".")).exists())

    def test_the_command_updates_every_stale_artifact(self):
        with tempfile.TemporaryDirectory() as folder:
            root, output = Path(folder), Path(folder) / "output"
            for name in ("output/A.go.zkir", "output/B.go.zkir", "c/A.go.zkir", "c/B.go.zkir",
                         "c/hand.zkir", "c/notes.md"):
                (root / name).parent.mkdir(exist_ok=True)
                (root / name).write_bytes(b"older" if name == "c/B.go.zkir" else b"current")
            files = {p.name: replay["digest_path"](p) for p in output.iterdir()}
            recipes = root / "recipes.json"
            source = {"source": "tests/C.lean", "roles": []}
            both = source | {"files": ["A.go.zkir", "B.go.zkir"]}
            hand = {"c/hand.zkir": {"reason": "x", "sha256": files["A.go.zkir"]}}
            pinned = {"COMPACTC": {"path": "absent", "sha256": ""}}

            def write_recipes(committed):
                recipes.write_text(json.dumps({"committed": committed, "external": pinned}))
            write_recipes({"c": both, **hand})
            command, built = replay["committed"], []

            def compile_source(*_):
                self.assertEqual(built[-1:], [{"tests/C.lean"}])
                return {"ok": True, "files": files}, output

            def outcome(update=False):
                with contextlib.redirect_stdout(io.StringIO()) as printed:
                    return command(SimpleNamespace(update=update)), printed.getvalue()
            subprocess.run(["git", "init", "-q", folder], check=True)
            subprocess.run(["git", "add", "c"], cwd=folder, check=True)
            with patch.dict(command.__globals__, ROOT=root, RECIPES=recipes,
                            emit=compile_source, build_compiler=built.append):
                for update, code, message in (
                        (False, 1, "differs: c/B.go.zkir\n2 committed"),
                        (True, 0, "updated: c/B.go.zkir\n2 committed"),
                        (False, 0, "2 committed files compared with current output, 1 exceptions "
                                   "checked by digest, 0 differed, 0 to correct")):
                    found, printed = outcome(update)
                    self.assertEqual(found, code)
                    self.assertIn(message, printed)
                self.assertEqual((root / "c/B.go.zkir").read_bytes(), b"current")
                (root / "c/B.go.zkir").unlink()
                self.assertEqual(outcome()[0], 1)
                self.assertIn("missing: c/B.go.zkir", outcome()[1])
                self.assertEqual(outcome(update=True)[0], 0)
                (root / "c/hand.zkir").write_bytes(b"junk")
                code, printed = outcome(update=True)
                self.assertEqual((code, (root / "c/hand.zkir").read_bytes()), (1, b"junk"))
                self.assertIn("differs: c/hand.zkir", printed)
                (root / "c/hand.zkir").write_bytes(b"current")
                write_recipes({"c/A.go.zkir": source, **hand})
                self.assertEqual(outcome(update=True)[0], 1)
                self.assertIn("no recipe: c/B.go.zkir\n1 committed", outcome()[1])
                write_recipes(hand)
                with self.assertRaisesRegex(replay["ReplayError"], "no committed .* compared"):
                    command(SimpleNamespace(update=False))

    def test_an_unknown_artifact_is_an_error(self):
        inventory = replay["Inventory"]()
        check = "typed_witness_hash_to_curve_matches_compact"
        found = inventory.committed(check)
        self.assertTrue(found)
        inventory.origins = {}
        with self.assertRaisesRegex(replay["ReplayError"], "no recipe names the source of"):
            inventory.committed(check)

    def test_the_search_finds_every_way_to_name_an_artifact(self):
        with tempfile.TemporaryDirectory() as folder:
            tests = Path(folder) / "runtime/tests"
            names = ("a/321/A.zkir", "c/321/noctium.json", "a/320/A.zkir", "b/B-320.impact.json", "b/B-321.impact.json",
                     "c/321/C.impact.json", "c/321/C.state", "c/321/C.witness.control.json",
                     "d/plan.json", "e/321/E.zkir")
            for name in names:
                path = tests / "fixtures" / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            swift = Path(folder) / "sdk/Fixtures/Map/F.zkir"
            swift.parent.mkdir(parents=True)
            swift.touch()
            (tests / "deep").mkdir()
            (tests / "deep/x.rs").write_text('include_bytes!("../fixtures/e/321/E.zkir")')
            source = tests / "x.rs"
            source.write_text("""
                const A: &[u8] = include_bytes!("fixtures/a/321/A.zkir");
                const O: &[u8] = include_bytes!("fixtures/a/320/A.zkir");
                fn read(name: &str) { std::fs::read(format!("tests/fixtures/b/{name}")) }
                const C: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/c/321");
                const D: &str = include_str!("fixtures/d/plan.json");
                const F: &[u8] = include_bytes!("../../sdk/Fixtures/Map/F.zkir");
            """)
            search = replay["committed_artifacts"]
            with patch.dict(search.__wrapped__.__globals__, ROOT=Path(folder)):
                self.assertEqual([p.name for p in search(source)],
                                 ["A.zkir", "B-321.impact.json", "C.impact.json",
                                  "C.witness.control.json", "noctium.json", "plan.json", "F.zkir"])
                self.assertEqual([p.name for p in search(tests / "deep/x.rs")], ["E.zkir"])
                lost = tests / "lost.rs"
                lost.write_text('include_bytes!("elsewhere/A.zkir")')
                with self.assertRaisesRegex(replay["ReplayError"], "lost.rs includes artifacts"):
                    search(lost)

    def test_shared_helpers_are_searched(self):
        found = {str(p.relative_to(ROOT)) for p in
                 replay["Inventory"]().committed("a_deployment_with_any_file_of_a_weaker_circuit_is_refused")}
        self.assertIn("runtime/tests/fixtures/unsigned/plan.json", found)

    def test_every_check_is_compared_before_it_can_pass(self):
        compared = []

        def stale(name):
            compared.append(name)
            raise replay["ReplayError"]("stale")
        runner = replay["Runner"].__new__(replay["Runner"])
        runner.committed_inputs = stale
        runner.inventory = SimpleNamespace(
            locations={"one": [("t", False, False)]}, recipes={"tests": {}, "targets": {},
                                                               "scripts": {}},
            has_inputs=lambda _: False)
        with self.assertRaisesRegex(replay["ReplayError"], "stale"):
            runner.named_test("one")
        row = replay["RowReplay"].__new__(replay["RowReplay"])
        row.runner, row.inventory = runner, runner.inventory
        with self.assertRaisesRegex(replay["ReplayError"], "stale"):
            row.named_check("one", {"one"})
        self.assertEqual(compared, ["one", "one"])

    def test_a_check_with_inputs_does_not_rest_on_the_row_command(self):
        row = replay["RowReplay"].__new__(replay["RowReplay"])
        row.inventory = SimpleNamespace(recipes={"scripts": {}}, has_inputs=lambda _: True)
        row.runner = SimpleNamespace(named_test=lambda _: (["ran"], {"ok": False}))
        self.assertEqual(row.named_check("one", {"one"}), (["ran"], False))

    def test_a_row_depends_on_the_source_of_its_committed_artifacts(self):
        inventory = replay["Inventory"]()
        for key in inventory.rows:
            recipes = inventory.committed_recipes(key)
            sources = {o[kind] for o in recipes.values() for kind in ("source", "compact")
                       if kind in o}
            with self.subTest(row=key):
                self.assertLessEqual(sources | set(recipes), replay["row_reads"](inventory, key))
        key = next(k for k in inventory.rows if any(
            "/native-counter/" in f for f in inventory.committed_recipes(k)))
        path = next(p for p in inventory.origins if "/native-counter/" in str(p)
                    and str(p.relative_to(ROOT)) in inventory.committed_recipes(key))
        with patch.dict(inventory.origins, {path: {"compact": "tests/compact/Caller.compact"}}):
            self.assertIn("tests/compact/Caller.compact", replay["row_reads"](inventory, key))
        before = replay["row_inputs"](inventory, key, "shared")
        inventory.recipes["committed"]["runtime/tests/fixtures/native-counter/321"]["roles"] = []
        self.assertNotEqual(before, replay["row_inputs"](inventory, key, "shared"))


class Gate(unittest.TestCase):
    """The checker rejects a status that the recorded replay does not support."""

    REVISION = "a" * 40
    NAME = "docs/x-localnet-receipt.json"

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        live = live_receipt()
        (self.root / "docs").mkdir()
        (self.root / self.NAME).write_text(json.dumps(live))
        root = patch.dict(gate["check_replayed"].__globals__, ROOT=self.root)
        root.start()
        self.addCleanup(root.stop)
        match = receipts.compare(self.NAME, live, {
            CIRCUIT: ["x.lean", "x.zkir"], PLAN: ["x.lean", "x.impact.json"]})
        self.row = review(evidence=[self.NAME], result={"revision": self.REVISION})
        self.state = {"state": receipts.IDENTICAL, "receipts": {self.NAME: match}}
        self.record = {"version": 1, "revision": self.REVISION,
                       "rows": {self.row["id"]: self.state}}

    def check(self, message, row=None, state=None):
        with self.assertRaisesRegex(ValueError, message):
            gate["check_replayed"](row or self.row, state or self.state, self.record["revision"])

    def test_status_must_follow_the_replay(self):
        gate["check_replayed"](self.row, self.state, self.record["revision"])
        self.check("status disagrees", state={**self.state, "state": receipts.STALE})
        self.check("status disagrees", state={**self.state, "blockedBy": ["C-ADT-CELL-READ"]})
        self.check("status disagrees", row={**self.row, "status": "needs evidence"})
        self.check("whether it relies", state={**self.state, "state": receipts.REPLAYED})

    def test_a_row_must_list_the_current_files_that_its_tests_read(self):
        check = gate["check_test_files"]
        with tempfile.TemporaryDirectory() as folder, \
                patch.dict(check.__globals__, ROOT=Path(folder)):
            (Path(folder) / "data.json").write_text("one")
            files = {"data.json": replay["sha256"](b"one"), "absent.json": None}
            check("X", files)
            check("X", {})
            with self.assertRaisesRegex(ValueError, "does not list the files"):
                check("X", None)
            (Path(folder) / "absent.json").touch()
            with self.assertRaisesRegex(ValueError, "stale test file absent.json"):
                check("X", files)
            (Path(folder) / "absent.json").unlink()
            (Path(folder) / "data.json").write_text("two")
            with self.assertRaisesRegex(ValueError, "stale test file data.json"):
                check("X", files)

    def test_receipt_claims_are_recomputed(self):
        name = self.NAME
        unmatched = receipts.compare(name, receipts.load(self.root, name), {})
        self.assertFalse(receipts.holds(unmatched))
        self.check(f"receipt {name} has {unmatched['state']}", state={
            **self.state, "receipts": {**self.state["receipts"], name: unmatched}})
        lost = copy.deepcopy(self.state)
        lost["receipts"][name]["matched"].popitem()
        self.check("misreports", state=lost)
        self.state["receipts"].pop(name)
        self.check("receipts missing")

    def test_revision_and_membership(self):
        row = {**self.row, "result": {**self.row["result"], "revision": "0" * 40}}
        self.check("different revisions", row=row)
        gate["check_replay"]([self.row], self.record)
        self.record["rows"].clear()
        with self.assertRaisesRegex(ValueError, "does not cover"):
            gate["check_replay"]([self.row], self.record)


if __name__ == "__main__":
    unittest.main()
