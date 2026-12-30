import json
from pathlib import Path
import re
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from code_rules import native_rows as NATIVE_ROWS
from code_rules import replay_withdrawals as REPLAY_WITHDRAWALS
from code_rules import run_records as RUNS
from code_rules import withdrawn_rows as WITHDRAWALS

ROOT = Path(__file__).resolve().parents[1]


class NativeWithdrawals(unittest.TestCase):
    def test_previous_withdrawals_survive_exactly_in_rows_or_resolved(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            path = root / WITHDRAWALS.MANIFEST
            path.parent.mkdir(parents=True)
            table = root / RUNS.TABLE
            table.parent.mkdir(parents=True)
            table.write_text('{"rows":[]}')
            manifest = WITHDRAWALS.load(ROOT)
            entry = next(iter(manifest["rows"].values()))
            manifest.update(rows={"A": entry}, resolved={"B": entry}, corrections={}, domainWithdrawals={})
            path.write_text(json.dumps(manifest))
            for args in (["init", "-b", "main"], ["add", "."], ["commit", "-m", "base"]):
                subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.invalid",
                                *args], cwd=root, check=True, capture_output=True)

            def findings():
                return [hit.text for hit in RUNS.relabelled_hits(root, "main")
                        if hit.path == WITHDRAWALS.MANIFEST]

            base = subprocess.check_output(["git", "rev-parse", "main"], cwd=root, text=True).strip()
            manifest["acceptedBaseRevisions"] = sorted([*manifest["acceptedBaseRevisions"], base])
            manifest["resolved"]["A"] = manifest["rows"].pop("A")
            path.write_text(json.dumps(manifest))
            self.assertEqual(list(RUNS.relabelled_hits(root, "main")), [])
            for key in ("A", "B"):
                for replacement in (None, dict(entry, baseResultSha256="0" * 64),
                                    dict(entry, baseSubjectSha256="1" * 64)):
                    with self.subTest(key=key, replacement=replacement):
                        current = manifest["resolved"].copy()
                        if replacement is None:
                            del current[key]
                        else:
                            current[key] = replacement
                        path.write_text(json.dumps(dict(manifest, resolved=current)))
                        self.assertEqual(findings(), [f"{key}: missing or changed withdrawal"])
            path.unlink()
            self.assertEqual(findings(), ["A: missing or changed withdrawal", "B: missing or changed withdrawal"])

    def test_domain_and_correction_keys_cannot_disappear(self):
        previous = WITHDRAWALS.load(ROOT)
        for section in ("corrections", "domainWithdrawals"):
            entries = previous[section].copy()
            key, _ = entries.popitem()
            current = {**previous, section: entries}
            self.assertEqual(list(WITHDRAWALS.history_problems(previous, current)),
                             [f"{key}: missing {section} entry"])

    def test_only_the_exact_open_correction_keeps_its_old_result(self):
        old = {"id": "A", "status": "accepted", "success": "old", "result": {"revision": "old"}}
        row = {**old, "status": "needs evidence", "success": "new"}
        observed = {"passed": True, "positive": "old"}
        seen = {"passed": False, "positive": "new"}
        recipes = {"commands": {"A": "run"}}
        digest = WITHDRAWALS.text_digest
        item = {"baseSha256": digest(old, observed, recipes), "correctedSha256": digest(row, seen, recipes)}
        manifest = {"baseRevision": "base", "corrections": {"A": item}}

        def matches(before=old, after=row, observation=seen, commands=recipes):
            return WITHDRAWALS.correction_matches(manifest, "base", before, observed, recipes,
                                                  after, observation, commands)

        self.assertTrue(matches())
        self.assertFalse(matches(before={**old, "success": "other"}))
        self.assertFalse(matches(before={k: v for k, v in old.items() if k != "result"}))
        self.assertFalse(matches(after={**row, "success": "other"}))
        self.assertFalse(matches(after={**row, "result": {"revision": "new"}}))
        self.assertFalse(matches(after={**row, "status": "accepted"}))
        self.assertFalse(matches(observation={**seen, "positive": "other"}))
        self.assertFalse(matches(observation={**seen, "passed": True}))
        self.assertFalse(matches(commands={"commands": {"A": "other"}}))
        self.assertFalse(matches(commands={**recipes, "replayChecks": {"A": ["other"]}}))

    def test_map_correction_requires_both_domain_pins(self):
        key = "C-ADT-MAP-INSERTCOIN"
        old = {"id": key, "status": "needs evidence", "domain": "old", "result": {"revision": "old"}}
        row = {**old, "domain": "current"}
        seen = {"passed": False}
        recipes = {"commands": {key: "run"}}
        digest = WITHDRAWALS.text_digest
        item = {"baseSha256": digest(old, seen, recipes), "correctedSha256": digest(row, seen, recipes)}
        pins = {"unverifiedRowSha256": WITHDRAWALS.result_digest(old),
                "correctedRowSha256": WITHDRAWALS.result_digest(row)}
        manifest = {"baseRevision": "base", "corrections": {key: item}, "domainWithdrawals": {key: pins}}

        def matches():
            return WITHDRAWALS.correction_matches(manifest, "base", old, seen, recipes, row, seen, recipes)

        self.assertTrue(matches())
        for field in pins:
            original = pins[field]
            pins[field] = "0" * 64
            self.assertFalse(matches())
            pins[field] = original

    def test_an_open_domain_only_changes_the_named_check(self):
        row = {"id": "C-ADT-MAP-INSERTCOIN", "status": "needs evidence", "domain": "old"}
        manifest = {"domainWithdrawals": {row["id"]: {"publishedRowSha256": WITHDRAWALS.result_digest(row)}}}
        def allowed(command):
            return WITHDRAWALS.domain_withdrawal(
                manifest, WITHDRAWALS.HOST_BASE, row, row,
                "test a_contract_with_an_opaque_byte_key_is_not_deployed", command)
        self.assertTrue(allowed("test binary_keys_use_the_exact_compact_atom"))
        self.assertFalse(allowed("test binary_keys_use_the_exact_compact_atom extra"))

    def test_withdrawal_list_names_the_exact_base_and_rows(self):
        manifest = WITHDRAWALS.load(ROOT)
        self.assertEqual(manifest["baseRevision"], "e0b05ec3f14a6146d2fbb1123acf2f2bcc82ec7b")
        self.assertEqual(manifest["acceptedBaseRevisions"],
                         [WITHDRAWALS.MERGED_BASE, "b71952b888f4c54958cf90e662497869383a73ec",
                          "f06ae8c13d3495653ae08eeed4f8b4d13ddc1628"])
        original = manifest["rows"] | manifest.get("resolved", {})
        e0_rows = {key: row for key, row in original.items() if "baseRevision" not in row}
        b719_rows = {key: row for key, row in original.items() if "baseRevision" in row}
        self.assertEqual(len(e0_rows), 173)
        self.assertEqual({row["baseStatus"] for row in e0_rows.values()}, {"accepted"})
        self.assertEqual({row["withdrawnStatus"] for row in e0_rows.values()},
                         {"needs evidence"})
        self.assertEqual(set(b719_rows), {
            "C-ARTIFACT-HOST", "C-STDLIB-CONTRACTADDRESS", "C-STDLIB-PUBLICADDRESS",
            "C-STDLIB-SHIELDEDBURNADDRESS", "C-STDLIB-USERADDRESS",
        })
        self.assertEqual({row["baseRevision"] for row in b719_rows.values()},
                         {"b71952b888f4c54958cf90e662497869383a73ec"})
        self.assertEqual(
            {(row["baseStatus"], row["withdrawnStatus"]) for row in b719_rows.values()},
            {("accepted", "needs evidence"), ("needs evidence", "paused")},
        )

    def test_exact_historical_credit_losses_match_approved_bases(self):
        manifest = WITHDRAWALS.load(ROOT)
        current_rows = json.loads((ROOT / "docs/compatibility/native-220.json").read_bytes())["rows"]
        current_rows = {row["id"]: row for row in current_rows}
        for revision in (manifest["baseRevision"], *manifest["acceptedBaseRevisions"]):
            baseline = dict(current_rows)
            for key, entry in manifest["rows"].items():
                if not WITHDRAWALS.merged(revision, manifest) and entry.get("baseRevision", revision) == revision:
                    baseline[key] = {**current_rows[key], "status": entry["baseStatus"]}
            self.assertEqual(WITHDRAWALS.problems(revision, baseline, current_rows, manifest), [])

    def test_quick_checkout_includes_native_run_ancestors(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        parts = re.split(r"\n  quick-\w+:\n", workflow.split("\n  quick:\n")[0])[1:]
        self.assertEqual(len(parts), 4)
        self.assertIn("      - &history\n", parts[0].split("      - run:", 1)[0])
        self.assertIn("          fetch-depth: 0\n", parts[0].split("      - run:", 1)[0])
        for part in parts[1:]:
            self.assertIn("      - *history\n", part.split("      - run:", 1)[0])

    def test_quick_rehearsal_uses_the_merged_base(self):
        quick = runpy.run_path(str(ROOT / "scripts/rehearse-quick.py"))
        self.assertIs(quick["main_base"], WITHDRAWALS.main_base)

    def test_quick_job_keeps_its_full_history(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        job = workflow[workflow.index("\n  quick-rules:\n"):workflow.index("\n  review-workflow:\n")]
        self.assertNotRegex(job, r"git fetch|--depth")

    def test_merged_base_requires_a_new_withdrawal(self):
        manifest = WITHDRAWALS.load(ROOT)
        base = "f06ae8c13d3495653ae08eeed4f8b4d13ddc1628"
        manifest["rows"] = {}
        old = {"status": "accepted", "result": {"revision": "old"}}
        for current in ({}, {"A": {**old, "status": "needs evidence"}},
                        {"A": {"status": "needs evidence", "result": {"revision": "new"}}}):
            self.assertIn("A: credit loss has no withdrawal entry",
                          WITHDRAWALS.problems(base, {"A": old}, current, manifest))
        self.assertTrue(WITHDRAWALS.problems("f" * 40, {}, {}, manifest))

    def test_merged_correction_pins_the_previous_open_text(self):
        base = "f06ae8c13d3495653ae08eeed4f8b4d13ddc1628"
        old = {"id": "A", "status": "needs evidence", "success": "before", "result": {"revision": "old"}}
        row = {**old, "success": "after"}
        seen, recipes = {"passed": False}, {"commands": {}}
        item = {"mergedSha256": WITHDRAWALS.text_digest(old, seen, recipes),
                "correctedSha256": WITHDRAWALS.text_digest(row, seen, recipes)}
        manifest = {"baseRevision": "original", "acceptedBaseRevisions": [base], "corrections": {"A": item}}
        matches = WITHDRAWALS.correction_matches
        self.assertTrue(matches(manifest, base, old, seen, recipes, row, seen, recipes))
        self.assertFalse(matches(manifest, base, row, seen, recipes, row, seen, recipes))
        self.assertFalse(matches(manifest, base, old, seen, recipes, row, {**seen, "passed": True}, recipes))
        current = WITHDRAWALS.MERGED_BASE
        manifest["acceptedBaseRevisions"].append(current)
        self.assertTrue(matches(manifest, current, row, seen, recipes, row, seen, recipes))
        self.assertFalse(matches(manifest, current, old, seen, recipes, row, seen, recipes))

    def test_merged_replay_does_not_repeat_a_stale_reason(self):
        manifest = WITHDRAWALS.load(ROOT)
        rows = {key: {"needs": [REPLAY_WITHDRAWALS.STALE_REASON]} for key in manifest["rows"]}
        mask = REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals
        self.assertEqual(mask(WITHDRAWALS.MERGED_BASE, rows, rows, manifest), (rows, []))

    def test_host_split_preserves_the_old_result_and_replay(self):
        base = WITHDRAWALS.HOST_BASE
        rows = json.loads((ROOT / "docs/compatibility/native-220.json").read_bytes())["rows"]
        report = json.loads((ROOT / "docs/compatibility/native-220-replay.json").read_bytes())
        replay = report["rows"]
        previous = "4cac5a9a2ce1a6e9a1902846b63cc2e3f0c5e5ee"
        reviewed = REPLAY_WITHDRAWALS.reviewed_replays(rows, report["revision"], previous)
        still_open = REPLAY_WITHDRAWALS.open_replays(rows, report, previous)
        old = {}
        for row in rows:
            key = row["id"]
            if key not in WITHDRAWALS.HOST_SPLITS:
                continue
            if key in reviewed:
                self.assertNotIn("blockedBy", replay[key])
                self.assertNotIn("awaitsReader", replay[key])
                if key != "C-STDLIB-SHIELDEDBURNADDRESS":
                    self.assertIn("history", replay[key])
                old[key] = replay[key].get("history", {})
                continue
            paused = row.get("pausedHosts", {})
            files = {**row["result"]["files"], **paused.get("files", {})}
            previous = {**row, "result": {**row["result"], "files": files},
                        "evidence": row["evidence"] + paused.get("evidence", [])}
            self.assertTrue(WITHDRAWALS.host_split(base, previous, row))
            self.assertFalse(WITHDRAWALS.host_split(base, previous, {**row, "domain": "changed"}))
            self.assertFalse(WITHDRAWALS.host_split(base, {**previous, "result": {}}, row))
            old[key] = replay[key].get("history", {k: v for k, v in replay[key].items() if k != "blockedBy"})
        self.assertEqual(len(old), 8)
        manifest = {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {}}
        mask = REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals
        self.assertEqual(mask(base, old, replay, manifest, reviewed, still_open)[1], [])
        for key in old.keys() - (reviewed & {"C-STDLIB-SHIELDEDBURNADDRESS"}):
            edited = {**replay, key: {**replay[key], "history": {"steps": -1}}}
            self.assertEqual(len(mask(base, old, edited, manifest, reviewed, still_open)[1]), 1)

    def test_an_open_row_may_only_lose_its_pass_and_move_to_the_repeated_coin_record(self):
        folder, record = "docs/compatibility", "docs/compatibility/native-values.json"
        published, repeated = WITHDRAWALS.PUBLISHED_COINS, WITHDRAWALS.REPEATED_COINS
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / folder).mkdir(parents=True)

            def git(*words):
                command = ["git", "-c", "user.name=a", "-c", "user.email=a@example.invalid", *words]
                return subprocess.run(command, cwd=root, check=True, capture_output=True,
                                      text=True).stdout.strip()

            def hits(row, seen, base):
                (root / folder / "native-220.json").write_text(json.dumps({"rows": [row]}))
                (root / folder / "native-220-recipes.json").write_text(json.dumps({"commands": {"A": "run"}}))
                (root / record).write_text(json.dumps({"revision": "2" * 40, "observations": {"A": seen}}))
                return [hit.text for hit in NATIVE_ROWS.native_row_hits(root, base)] if base else []

            result = {"revision": "1" * 40, "record": record, "positive": "yes", "negative": "no"}
            row = {"id": "A", "status": "needs evidence", "evidence": [published], "result": result}
            seen = {"checks": ["check"], "positive": "yes", "negative": "no", "passed": True}
            hits(row, seen, None)
            git("init", "-q")
            git("add", ".")
            git("commit", "-qm", "base")
            base = git("rev-parse", "HEAD")
            moved, failed = {**row, "evidence": [repeated]}, {**seen, "passed": False}
            for new_row, new_seen in ((row, failed), (moved, seen), (moved, failed)):
                self.assertEqual(hits(new_row, new_seen, base), [])
            for new_row, new_seen in ((row, {**failed, "positive": "more"}), ({**moved, "domain": "more"}, failed),
                                      ({**row, "evidence": ["other"]}, failed), ({**moved, "status": "accepted"}, seen),
                                      (moved, {**failed, "checks": ["other"]})):
                self.assertTrue(hits(new_row, new_seen, base))
            hits(row, failed, base)
            git("commit", "-qam", "open")
            self.assertTrue(hits(row, seen, git("rev-parse", "HEAD")))

    def test_an_open_row_shows_its_new_replay_without_credit(self):
        rows = [{"id": "A", "status": "needs evidence"}]
        select, mask = REPLAY_WITHDRAWALS.open_replays, REPLAY_WITHDRAWALS.mask_approved_replay_withdrawals
        fresh = {"state": "replayed on current source", "steps": 3, "receipts": {}, "awaitsReader": True}
        replay = {"revision": "new", "rows": {"A": fresh}}
        self.assertEqual(select(rows, replay, "old"), {"A"})
        self.assertEqual(select(rows, replay, "new"), set())
        self.assertEqual(select([{**rows[0], "status": "accepted"}], replay, "old"), set())
        for change in ({"steps": 0}, {"awaitsReader": None}):
            row = {k: v for k, v in (fresh | change).items() if v is not None}
            self.assertEqual(select(rows, {**replay, "rows": {"A": row}}, "old"), set())
        base = "a" * 40
        manifest = {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {"A": {}}}
        old = {"A": {"state": "replayed on current source", "steps": 1, "receipts": {}}}
        self.assertEqual(mask(base, old, replay["rows"], manifest, set(), {"A"}), (old, []))
        self.assertEqual(len(mask(base, old, replay["rows"], manifest)[1]), 1)
        host = "C-ADT-LIST-ITERATOR"
        manifest = {"baseRevision": WITHDRAWALS.HOST_BASE, "acceptedBaseRevisions": [], "rows": {}}
        kept, lost = fresh | {"history": old["A"]}, fresh
        for row, found in ((kept, 7), (lost, 8)):
            self.assertEqual(len(mask(WITHDRAWALS.HOST_BASE, {host: old["A"]}, {host: row},
                                      manifest, set(), {host})[1]), found)

    def test_a_coin_row_may_name_the_repeated_record_only_while_open(self):
        old, new = WITHDRAWALS.PUBLISHED_COINS, WITHDRAWALS.REPEATED_COINS
        row = {"id": "A", "status": "needs evidence", "domain": "old", "evidence": ["x", new]}
        self.assertEqual(WITHDRAWALS.published_row(row), {**row, "evidence": ["x", old]})
        accepted = {**row, "status": "accepted"}
        self.assertEqual(WITHDRAWALS.published_row(accepted), accepted)

    def test_a_replayed_host_keeps_its_history_and_needs_new_review(self):
        key = "C-ADT-COUNTER-READ"
        result = {"revision": "now", "acceptance": {"commit": "now"}}
        rows = [{"id": key, "status": "accepted", "result": result}]
        select = REPLAY_WITHDRAWALS.reviewed_replays
        self.assertEqual(select(rows, "now", "now"), set())
        self.assertEqual(select(rows, "now", "old"), {key})
        result["acceptance"]["commit"] = "old"
        self.assertEqual(select(rows, "now", "old"), set())

    def test_only_a_listed_unchanged_result_can_lose_credit(self):
        base = "a" * 40
        result = {"subjectSha256": "b" * 64, "revision": "c" * 40}
        old = {"status": "accepted", "result": result}
        withdrawn = {"status": "needs evidence", "result": result}
        entry = {
            "baseStatus": "accepted",
            "withdrawnStatus": "needs evidence",
            "baseSubjectSha256": result["subjectSha256"],
            "baseResultSha256": WITHDRAWALS.result_digest(result),
        }
        published = "b71952b888f4c54958cf90e662497869383a73ec"
        manifest = {"baseRevision": base, "acceptedBaseRevisions": [published], "rows": {"A": entry}}
        self.assertEqual(WITHDRAWALS.problems(base, {"A": old}, {"A": withdrawn}, manifest), [])

        self.assertEqual(
            WITHDRAWALS.problems(base, {"A": old}, {"A": withdrawn},
                                 {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {}}),
            ["A: credit loss has no withdrawal entry"],
        )
        changed = {"status": "needs evidence", "result": {**result, "negative": "changed"}}
        self.assertIn("A: withdrawal requires its old result to stay unchanged",
                      WITHDRAWALS.problems(base, {"A": old}, {"A": changed}, manifest))
        gained = {"status": "accepted", "result": result}
        self.assertEqual(
            WITHDRAWALS.problems(base, {"A": withdrawn}, {"A": gained},
                                 {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {}}),
            ["A: status gains credit without a new result"],
        )
        new_result = {**result, "revision": "d" * 40}
        rerun = {"status": "accepted", "result": new_result}
        self.assertEqual(
            WITHDRAWALS.problems(base, {"A": withdrawn}, {"A": rerun},
                                 {"baseRevision": base, "acceptedBaseRevisions": [], "rows": {}}),
            [],
        )
        self.assertEqual(WITHDRAWALS.problems(published, {"A": old}, {"A": withdrawn}, manifest), [])
        self.assertEqual(WITHDRAWALS.problems("e" * 40, {"A": old}, {"A": withdrawn}, manifest),
                         [f"withdrawn rows require an approved base, found {'e' * 40}"])

    def test_historical_entry_does_not_authorize_a_loss_on_another_base(self):
        base = "a" * 40
        other = "d" * 40
        result = {"subjectSha256": "b" * 64, "revision": "c" * 40}
        old = {"status": "accepted", "result": result}
        withdrawn = {"status": "needs evidence", "result": result}
        entry = {
            "baseRevision": other,
            "baseStatus": "accepted",
            "withdrawnStatus": "needs evidence",
            "baseSubjectSha256": result["subjectSha256"],
            "baseResultSha256": WITHDRAWALS.result_digest(result),
        }
        manifest = {"baseRevision": base, "acceptedBaseRevisions": [other], "rows": {"A": entry}}
        self.assertEqual(
            WITHDRAWALS.problems(base, {"A": old}, {"A": withdrawn}, manifest),
            ["A: credit loss has no withdrawal entry"],
        )

    def test_the_two_shared_branches_carry_the_withdrawal_checks(self):
        accepted = {"rows": [{"id": "A", "status": "accepted", "result": {"revision": "old"}}]}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def git(*args):
                return subprocess.check_output(
                    ["git", "-c", "user.name=test", "-c", "user.email=test@example.invalid", *args],
                    cwd=root, text=True).strip()

            def commit(message):
                git("add", ".")
                git("commit", "--allow-empty", "-qm", message)
                return git("rev-parse", "HEAD")

            def approved(base):
                return base in WITHDRAWALS.load(root, base)["acceptedBaseRevisions"]

            def rows(revision):
                return {row["id"]: row for row in json.loads(git("show", f"{revision}:table.json"))["rows"]}

            path = root / WITHDRAWALS.MANIFEST
            path.parent.mkdir(parents=True)
            path.write_bytes((ROOT / WITHDRAWALS.MANIFEST).read_bytes())
            table = root / "table.json"
            table.write_text(json.dumps(accepted))
            git("init", "-q")
            anchor = commit("anchor")
            main = commit("main")
            git("update-ref", "refs/remotes/origin/main", main)
            table.write_text(json.dumps(accepted).replace('"accepted"', '"needs evidence"'))
            following = commit("a loss of credit slips into next")
            branch = commit("branch")
            commit("change")
            with patch.object(WITHDRAWALS, "MERGED_BASE", anchor):
                self.assertTrue(approved(main))
                self.assertFalse(approved(following), "without origin/next only main counts")
                git("update-ref", "refs/remotes/origin/next", following)
                self.assertTrue(approved(main))
                self.assertTrue(approved(following))
                self.assertFalse(approved(branch), "the same content on another branch does not count")
                self.assertFalse(approved(anchor), "an older commit of a shared branch does not count")
                later = git("commit-tree", "HEAD^{tree}", "-p", following, "-m", "next goes on")
                git("update-ref", "refs/remotes/origin/next", later)
                self.assertTrue(approved(following))
                self.assertFalse(approved(later))
                manifest = WITHDRAWALS.load(root, main)
                manifest["rows"] = {}
                self.assertEqual(WITHDRAWALS.problems(main, rows(main), rows("HEAD"), manifest),
                                 ["A: credit loss has no withdrawal entry"])
                git("update-ref", "refs/remotes/origin/next",
                    git("commit-tree", "HEAD^{tree}", "-m", "unrelated"))
                with self.assertRaisesRegex(subprocess.CalledProcessError, "merge-base.*returned non-zero exit status 1"):
                    WITHDRAWALS.shared_bases(root)
                git("update-ref", "refs/remotes/origin/next", anchor)
                with patch.object(WITHDRAWALS, "MERGED_BASE", main):
                    with self.assertRaisesRegex(subprocess.CalledProcessError, "merge-base.*returned non-zero exit status 1"):
                        WITHDRAWALS.shared_bases(root)

    def test_only_a_shared_main_descendant_carries_the_withdrawal_checks(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def git(*args):
                return subprocess.check_output(
                    ["git", "-c", "user.name=test", "-c", "user.email=test@example.invalid", *args],
                    cwd=root, text=True).strip()

            path = root / WITHDRAWALS.MANIFEST
            path.parent.mkdir(parents=True)
            path.write_bytes((ROOT / WITHDRAWALS.MANIFEST).read_bytes())
            git("init", "-q")
            git("add", ".")
            git("commit", "-qm", "anchor")
            anchor = git("rev-parse", "HEAD")
            git("commit", "--allow-empty", "-qm", "next main")
            shared = git("rev-parse", "HEAD")
            git("commit", "--allow-empty", "-qm", "branch")
            branch = git("rev-parse", "HEAD")
            remote = "refs/remotes/origin/main"
            git("update-ref", remote, git("commit-tree", "HEAD^{tree}", "-p", shared, "-m", "main"))
            with patch.object(WITHDRAWALS, "MERGED_BASE", anchor):
                self.assertEqual(WITHDRAWALS.main_base(root), shared)
                manifest = WITHDRAWALS.load(root, shared)
                self.assertIn(shared, manifest["acceptedBaseRevisions"])
                self.assertNotIn(branch, WITHDRAWALS.load(root, branch)["acceptedBaseRevisions"])
                manifest["rows"] = {}
                old = {"A": {"status": "accepted", "result": {"revision": "old"}}}
                self.assertEqual(WITHDRAWALS.problems(shared, old, {}, manifest),
                                 ["A: credit loss has no withdrawal entry"])
                git("update-ref", remote, git("commit-tree", "HEAD^{tree}", "-m", "unrelated"))
                with self.assertRaisesRegex(subprocess.CalledProcessError, "merge-base.*returned non-zero exit status 1"):
                    WITHDRAWALS.main_base(root)
                git("update-ref", remote, anchor)
                with patch.object(WITHDRAWALS, "MERGED_BASE", shared):
                    with self.assertRaisesRegex(subprocess.CalledProcessError, "merge-base.*returned non-zero exit status 1"):
                        WITHDRAWALS.main_base(root)
