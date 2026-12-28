from contextlib import redirect_stdout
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


class EvidenceRefresh(unittest.TestCase):
    def test_skipped_deployment_cannot_launch_the_claim_writer(self):
        graph = {"R9d-deployment": node(), "R9d-Private-claim": node("R9d-deployment", light=True)}
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="same"):
            state = Path(tmp)
            scheduler = RUN["Refresh"](graph, graph, "source", state, False, None)
            scheduler.settle("R9d-deployment", ("SKIP", "same session", "-"))
            scheduler.upstream["R9d-deployment"] = "key"
            with patch.dict(SCOPE, STATE=state):
                scheduler.advance()
                self.assertNotIn("R9d-Private-claim", scheduler.ready)
                self.assertEqual(scheduler.results["R9d-Private-claim"][0], "BLOCKED")
                self.assertIn("rerun R9d-deployment", scheduler.results["R9d-Private-claim"][1])
                with self.assertRaisesRegex(ValueError, "rerun R9d-deployment"):
                    RUN["step_command"]("R9d-Private-claim", graph["R9d-Private-claim"], state,
                                        state, scheduler.board)
                self.assertFalse(list(state.iterdir()))

    def test_claim_writer_rechecks_the_deployment_under_lock(self):
        with tempfile.TemporaryDirectory() as tmp:
            state = Path(tmp).resolve()
            parent = state / "R9d-deployment.attempt"
            parent.mkdir()
            alias = state / "R9d-deployment.current"
            alias.symlink_to(parent.name)
            board = RUN["Board"]()
            replay = "R9d-Private-claim"
            step = node("R9d-deployment", light=True)
            board.start(replay, step, RUN["git"]("rev-parse", "HEAD"))
            paths = json.loads(RUN["GRAPH"].read_bytes())["R9d-deployment"]["outputs"]
            passed = dict(work=parent.name, open=[], outputs=RUN["paths_digest"](paths))
            board.writer_passes["R9d-deployment"] = passed
            with patch.dict(SCOPE, STATE=state, changed=set), board.lock:
                RUN["step_command"](replay, step, state, state, board)
                for bad in (dict(passed, work="other"), dict(passed, open=["missing"]),
                            dict(passed, outputs="changed"), None):
                    if bad:
                        board.writer_passes["R9d-deployment"] = bad
                    else:
                        del board.writer_passes["R9d-deployment"]
                    with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "rerun R9d-deployment"):
                        RUN["accept"](replay, step, "key", state, 1, (), board, board.head)

    def test_foundation_rejects_a_missing_pass_and_a_crossed_compiler(self):
        import review_foundation_profiles as profiles
        board = RUN["Board"]()
        with self.assertRaisesRegex(ValueError, "passed R9d-Bounded from this round"):
            RUN["step_command"]("R6-a", node(), ROOT, ROOT, board)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            state = root / "state"
            work = state / "R9d-Bounded.attempt"
            work.mkdir(parents=True)
            (state / "R9d-Bounded.current").symlink_to(work.name)
            log = work / "step.log"
            log.write_bytes(b"completed R9d-Bounded\n")
            (root / "scripts").mkdir()
            (root / "scripts/evidence-graph.json").write_text('{"R9d-Bounded":{"outputs":["receipt"]}}')
            receipt = root / profiles.RECEIPT
            receipt.parent.mkdir(parents=True)
            receipt.write_text(json.dumps({"compilerRevision": "a" * 40}))
            passed = dict(work=work.name, inputs="key", outputs="outputs", log=profiles.evidence.digest(log.read_bytes()),
                          open=[], proofHead="a" * 40)
            saved = dict(passed, log=str(log.relative_to(state)), sha256=passed["log"], session=RUN["digest"]("session"))
            checkpoint = state / "R9d-Bounded.json"
            checkpoint.write_text(json.dumps(saved))
            with patch.object(profiles, "ROOT", root), patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="session"), \
                    patch.dict(profiles.REFRESH, STATE=state, paths_digest=lambda paths: "outputs"):
                self.assertEqual(profiles.bounded_pass(passed)[0]["compilerRevision"], "a" * 40)
                for field in ("inputs", "outputs", "log", "proofHead"):
                    with self.assertRaisesRegex(ValueError, "wrong current R9d-Bounded"):
                        profiles.bounded_pass({**passed, field: "stale"})
                receipt.write_text(json.dumps({"compilerRevision": "b" * 40}))
                with self.assertRaisesRegex(ValueError, "wrong funded compiler revision"):
                    profiles.bounded_pass(passed)

    def test_foundation_permits_only_the_exact_funded_fields_to_vary(self):
        import review_foundation_profiles as profiles

        def body(block, revision, digest, pin, claim="open"):
            report = {"roles": [{"provenance": {"relatedEvidenceSha256": {"fundedReceipt": digest}}}],
                      "gates": [{"name": "funded-receipt-reference", "status": claim,
                                 "evidence": f"at block {block} from compiler revision {revision}."}]}
            receipt = {"inclusionHeight": block, "compilerRevision": revision}
            return profiles.bounded_body(report, receipt, pin)

        first = body(1, "a", "f", "f")
        self.assertEqual(first, body(7, "b", "g", "g"))
        self.assertNotEqual(first, body(7, "b", "g", "g", "checked"))
        with self.assertRaisesRegex(ValueError, "wrong BoundedScalars funded receipt"):
            body(7, "b", "g", "f")

    def test_foundation_pair_is_reviewed_before_both_offline_checks(self):
        import review_foundation_profiles as profiles
        graph = json.loads(RUN["GRAPH"].read_bytes())
        step = graph["R6-a"]
        self.assertEqual(step["outputs"], [profiles.HOLDER])
        self.assertTrue(step["exclusive"] and step["review"])
        self.assertIn("R9d-Bounded", step["after"])
        self.assertEqual(step["products"], ["profiles", "completeness"])
        replay = (ROOT / "scripts/proofs/replay-foundation-source-profile.sh").read_text()
        self.assertLess(replay.index("scripts/review_foundation_profiles.py"), replay.index("tests/check-retained-proof-profiles.py"))
        accept = (ROOT / "scripts/refresh-evidence.py").read_text().split("def accept(")[1].split("def execute(")[0]
        self.assertLess(accept.index("verify_profiles(work, start_head, allowed, board.writer_passes["), accept.index('git("commit"'))
        self.assertEqual(set(json.loads((ROOT / profiles.HOLDER).read_bytes())), {
            f"{operation}.{extension}" for operation in ("PrivateClaim.claim", "BoundedScalars.apply")
            for extension in ("json", "md")})

    def test_foundation_record_substitution_is_refused_under_lock(self):
        import review_foundation_profiles as profiles
        with tempfile.TemporaryDirectory() as folder:
            work = Path(folder)
            request = dict(revision="head", session="fresh", proposed="x", run="attempt", receipt="receipt",
                           support={"strict-completeness.json": profiles.evidence.digest(b"complete")})
            decision = dict(request, decision="approved", reviewer="reader")
            approval = work / "approval.json"
            holder = work / profiles.HOLDER
            holder.parent.mkdir(parents=True)
            holder.write_bytes(b"{}\n")
            (work / "completeness").write_bytes(b"complete")
            with patch.object(profiles, "ROOT", work), patch.object(
                    profiles, "proposal", return_value=(b"previous", holder.read_bytes(), request)):
                def check():
                    profiles.verify_result(work, "head", [profiles.HOLDER], {})

                with self.assertRaisesRegex(ValueError, "missing or invalid"):
                    check()
                for key in decision:
                    approval.write_text(json.dumps({**decision, key: ""}))
                    with self.assertRaisesRegex(ValueError, "approve this Foundation"):
                        check()
                approval.write_text(json.dumps(decision))
                check()
                for path in (holder, work / "completeness"):
                    old = path.read_bytes()
                    path.write_bytes(old + b" ")
                    with self.assertRaisesRegex(ValueError, "changed before commit"):
                        check()
                    path.write_bytes(old)
                check()

    def test_private_claim_profile_requests_the_checked_report(self):
        body = (ROOT / "scripts/evidence-steps.sh").read_text().split("  R6-i5)\n", 1)[1].split(";;", 1)[0]
        command, = [shlex.split(line) for line in body.splitlines() if "check-private-claim-audit" in line]
        self.assertEqual(command, ["capture", "private-report", "proof", "check-private-claim-audit",
                                   "--report", "--check-negatives", "--proof-profile-output-dir", "$work/private"])

    def test_rebuild_uses_the_clean_restart_inventory_and_changes_its_key(self):
        graph = json.loads((ROOT / "scripts/evidence-graph.json").read_bytes())
        rebuild = graph["R8-rebuild"]
        self.assertEqual(rebuild["products"], ["rebuild", "quotation"])
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            source = root / "source"
            source.write_bytes(b"first")
            replies = {("ls-files", "-z"): "source\0", ("rev-parse", "HEAD"): "1" * 40,
                       ("rev-parse", "HEAD^{tree}"): "2" * 40}
            with patch.dict(SCOPE, ROOT=root, git=lambda *args: replies[args]):
                def key():
                    value = RUN["restart_source"]()
                    self.assertEqual(value.split(":")[:2], ["1" * 40, "2" * 40])
                    with patch.dict(os.environ, NOCTIUM_SDK_RESTART=value):
                        return RUN["fingerprint"](rebuild, "source", dict.fromkeys(rebuild["after"], "upstream"))

                before = key()
                source.write_bytes(b"second")
                self.assertNotEqual(before, key())
                source.unlink()
                source.symlink_to("elsewhere")
                with self.assertRaisesRegex(ValueError, "unqualified restart source"):
                    key()

    def test_profile_overrides_stop_refresh_before_reading_the_graph(self):
        for name, value in (("CARGO_PROFILE_DEV_OPT_LEVEL", "0"), ("CARGO_PROFILE_TEST_OPT_LEVEL", "0"),
                            ("CARGO_PROFILE_RELEASE_LTO", "false"), ("CARGO_PROFILE_WASM_CODEGEN_UNITS", "4"),
                            ("CARGO_PROFILE_DEV_DEBUG", "2"), ("CARGO_INCREMENTAL", "1"),
                            ("CARGO_BUILD_INCREMENTAL", "true"), ("RUSTFLAGS", "-C opt-level=0"),
                            ("CARGO_ENCODED_RUSTFLAGS", "-C\x1fopt-level=0"),
                            ("CARGO_BUILD_RUSTFLAGS", "-Cdebug-assertions=no"),
                            ("CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTFLAGS", "-Copt-level=0")):
            with self.subTest(name=name), patch.dict(os.environ, {name: value}, clear=True), \
                    patch.object(sys, "argv", ["refresh-evidence.py"]), \
                    patch.object(Path, "read_bytes", side_effect=AssertionError("read graph before profile")):
                with self.assertRaisesRegex(ValueError, name):
                    RUN["main"]()

    def test_standalone_measurements_and_records_share_the_profile_guard(self):
        import compiler_identity
        import record_pins
        import run_identity
        from cargo_target import use_checkout_target

        name = "CARGO_PROFILE_TEST_OPT_LEVEL"
        defaults = {"CARGO_INCREMENTAL": "0", "CARGO_PROFILE_DEV_DEBUG": "0",
                    "CARGO_PROFILE_TEST_DEBUG": "0", "CARGO_BUILD_JOBS": "2"}
        use_checkout_target(ROOT, defaults)
        with patch.dict(os.environ, {name: "0"}):
            with self.assertRaisesRegex(ValueError, name):
                use_checkout_target(ROOT)
            with self.assertRaisesRegex(ValueError, name):
                compiler_identity.committed_compiler(ROOT)
            with self.assertRaisesRegex(ValueError, name):
                compiler_identity.bundled_compiler(ROOT, {})
            with self.assertRaisesRegex(ValueError, name):
                run_identity.committed_head(ROOT)
            with self.assertRaisesRegex(ValueError, name):
                run_identity.checkout(ROOT)
            with tempfile.TemporaryDirectory() as folder, self.assertRaisesRegex(ValueError, name):
                record_pins.save("bounded", {}, Path(folder))
            for script in ("replay-inspect-payment-cost.sh", "replay-bounded-scalars-cost.sh"):
                with self.subTest(script=script), tempfile.TemporaryDirectory() as empty:
                    env = os.environ | {"NOCTIUM_ZKIR_BUILD_DIR": empty}
                    env.pop("NOCTIUM_BOUNDED_SCALARS_PROOF_SRS", None)
                    args = [empty] if "bounded" in script else []
                    result = subprocess.run(["bash", ROOT / "scripts/proofs" / script, *args],
                                            env=env, text=True, capture_output=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(name, result.stderr)

    def test_a_replay_with_differences_never_counts_as_equal(self):
        step = RUN["DRIVER"].read_text().split("  R1)")[1].split(";;")[0]
        pattern = re.search(r"measure '([^']+)' replay committed", step)[1]
        for differed, failed, code in ((0, 0, 0), (10, 0, 1), (0, 10, 1), (3, 0, 1)):
            line = f"9 committed files compared, 1 exceptions checked by digest, {differed} differed, {failed} to correct\n"
            with self.subTest(line=line):
                found = subprocess.run(["grep", "-Eq", pattern], input=line, text=True)
                self.assertEqual(found.returncode, code)

    def test_live_program_sources_and_observer_imports(self):
        import live_inputs
        graph = json.loads(RUN["GRAPH"].read_bytes())
        recipes = json.loads((ROOT / "docs/compatibility/native-live-recipes.json").read_bytes())
        guide = (ROOT / "docs/development/live-receipt-inputs.md").read_text()
        targets = [live_inputs.program(recipes[name]) for name in graph["R9b"]["outputs"]
                   if name != live_inputs.LIVE_PIN]
        for target in set(targets):
            self.assertIn(f"| `{target}` | {targets.count(target)} |", guide)
        paths = live_inputs.driver_files(ROOT, {})
        for name in ("localnet/partial-call.mjs", "localnet/call-entries.mjs", "replay-native-220.py",
                     "midnight_targets.py", "compiler_identity.py", "zkir/published_tool.py"):
            self.assertIn(ROOT / "scripts" / name, paths)

    def test_only_exclusive_r4_gets_twelve_jobs(self):
        board = RUN["Board"]()
        flag = "NOCTIUM_R4_ALONE"
        for name, alone, busy, enabled in (("R4", True, False, True), ("R4", False, False, False),
                                           ("R4", True, True, False), ("R5", True, False, False)):
            board.running = {"R2": {}} if busy else {name: {}}
            with patch.dict(RUN["os"].environ, {flag: "1"}):
                _, env = RUN["step_command"](name, node(exclusive=alone), ROOT, ROOT, board)
            self.assertEqual(env.get(flag), "1" if enabled else None)

    def test_live_step_never_schedules_the_pin_or_loses_a_receipt(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        node = graph["R9b"]
        command, env = RUN["step_command"]("R9b", node, ROOT, ROOT, RUN["Board"]())
        self.assertNotIn(RUN["LIVE_PIN"], command)
        self.assertEqual(command[7:], [p for p in node["outputs"] if p != RUN["LIVE_PIN"]])
        self.assertIn('--ledger-helper "$helpers/ledger.py"', RUN["DRIVER"].read_text())
        node["outputs"].remove(command[-1])
        with self.assertRaisesRegex(ValueError, "every active live receipt"):
            RUN["validate"](graph, graph.keys())

    def test_indexer_reads_the_current_helper_receipt(self):
        import live_inputs
        recipes = json.loads((ROOT / "docs/compatibility/native-live-recipes.json").read_bytes())
        name, = [key for key, value in recipes.items() if value.get("indexer")]
        reference = live_inputs.INDEXER_REFERENCE
        driver = (ROOT / "scripts/localnet/check-standard-helper-events-indexer.mjs").read_text()
        self.assertIn(f"const reference = '{reference}'", driver)
        self.assertIn(reference, live_inputs.run_files(ROOT, recipes[name], {}))
        self.assertNotIn(reference, live_inputs.run_files(ROOT, recipes[reference], {}))
        self.assertLess(live_inputs.run_order(reference), live_inputs.run_order(name))

    def test_live_compiled_records_require_their_producer(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        graph["R9b"]["after"].remove("R7-c2")
        with self.assertRaisesRegex(ValueError, "R9b .* reads .* before R7-c"):
            RUN["validate"](graph, graph.keys())

    def test_capture_keeps_stdout_separate_from_command_outputs(self):
        shell = RUN["DRIVER"].read_text().replace("\\\n", " ")
        for line in shell.splitlines():
            if line.lstrip().startswith("capture "):
                _, name, *args = shlex.split(line)
                self.assertNotIn(f"$work/{name}", [arg.removeprefix("--output-dir=") for arg in args], line)

    def test_deployment_guide_names_the_checked_helpers(self):
        step = RUN["DRIVER"].read_text().split("  R9d-deployment)")[1].split(";;")[0]
        pins = re.findall(r'[0-9a-f]{64} "\$helpers/batch19/([^"]+)"', step)
        self.assertEqual(len(pins), 2)
        guide = (ROOT / "docs/development/evidence-refresh.md").read_text()
        self.assertIn(f"checks two local helper digests before use, `{pins[0]}` and `{pins[1]}`", guide)

    def test_graph_drivers_and_coverage(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        shell = RUN["DRIVER"].read_text()
        drivers = re.findall(r"^  (R[\w-]+)\)", shell, re.M)
        order = RUN["validate"](graph, set(drivers))
        self.assertEqual(len(order), len(drivers))
        self.assertEqual(len(order), 77)
        self.assertEqual(sum(len(s["outputs"]) for s in graph.values()), 734)
        self.assertIn("R9d-Private-claim", graph["R6-a"]["after"])
        self.assertEqual(graph["R9d-Private-claim"]["outputs"], [
            "docs/development/private-claim-rust-offline.json", "docs/compatibility/zkir-feature-matrix.json",
            "scripts/record-pins/claim-workload.json"])
        self.assertEqual(graph["R11"]["prepare"], ["docs/compatibility/native-220.json"])
        self.assertIn("scripts/record-pins/compact-register.json", graph["R11"]["outputs"])
        for name, step in graph.items():
            for parent in step["after"]:
                self.assertLess(order.index(parent), order.index(name))
        self.assertEqual(graph["R5"]["after"], ["R4"])
        for producer, consumer in (("R6-deployment", "R6-i0"), ("R6-i0", "R6-records"),
                                   ("R6-records", "R6-i"), ("R6-i", "R9d-Initializer"), ("R6-i", "R9d-Pairs")):
            self.assertIn(producer, graph[consumer]["after"])
        self.assertEqual(set(graph["R4"]["after"]), {"R1", "R1a", "R2", "R3"})
        for name in ("scripts/check-lean.sh", "--features localnet --example native_client",
                     "tests/project-dishonest.py", "tests/test_guide_examples.py"):
            self.assertIn(name, shell.split("  R4)")[1].split("  R5)")[0])
        self.assertLess(order.index("R9b"), order.index("R9d-Standard"))
        self.assertLess(order.index("R12-list"), order.index("R12"))
        self.assertLess(order.index("R15"), order.index("R12"))
        self.assertEqual(graph["R9c-local"]["products"], ["raw-claims-localnet-receipt.json"])
        self.assertIn("R9c-local", graph["R11"]["after"])
        for script in ("raw-claims", "counter", "runtime"):
            self.assertIn(f"node scripts/localnet10/{script}.mjs", shell)
        self.assertEqual(graph["R9c"]["port"], 29944)
        self.assertEqual(graph["R9b"]["port"], 41944)
        self.assertFalse(set(graph) & {"R9d-Native", "R11a", "R7-c1"})
        subprocess.run(["bash", "-n", RUN["DRIVER"]], check=True)

    def test_traced_commands_match_the_export_inventory(self):
        from proof_replay import LIST, OWNERS, command_for
        inventory = json.loads((ROOT / LIST).read_bytes())["replays"]
        self.assertEqual(set(inventory) - OWNERS.keys(), {
            "observer-historical", "sdk-terminal-persistence", "foundation-source-profile"})
        driver = RUN["DRIVER"].read_text()
        work = Path("work")
        for name, (step, _) in OWNERS.items():
            with self.subTest(name=name):
                body = driver.split(f"  {step})\n")[1].split(";;")[0]
                self.assertIn(f"    traced {name} ", body)
                line = next(line for line in body.splitlines() if line.startswith(f"    traced {name} "))
                args = shlex.split(line.split(" >")[0].replace("$P", "scripts/proofs").replace("$work", str(work)))
                self.assertEqual(args[2:], command_for(name, inventory[name], work))

    def test_scalar_replay_waits_for_proof_inputs(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        parents = set(graph["R8"]["after"])
        for name in reversed(RUN["dependency_order"](graph)):
            if name in parents:
                parents.update(graph[name]["after"])
        self.assertTrue({"R6-a", "R6-f", "R9d-deployment"} <= parents, parents)

    def test_k9_comparison_uses_the_staged_bundle_and_srs(self):
        step = RUN["DRIVER"].read_text().split("  R13c)")[1].split(";;")[0]
        stage = 'proof stage_scalar_fixture "$NOCTIUM_REPLAY_FIXTURE" "$work/k9"'
        compare = next(line for line in step.splitlines() if "proof replay-typescript-rust-k7" in line)
        self.assertLess(step.index(stage), step.index(compare))
        self.assertTrue(compare.endswith(' "$work/k9"'))

    def test_staged_node_replay_has_both_native_libraries(self):
        name = "R9d-Staged-upgrade"
        graph = json.loads(RUN["GRAPH"].read_bytes())
        step = RUN["DRIVER"].read_text().split(f"  {name})")[1].split(";;")[0]
        setup = step.split("    stage sdk-staged-upgrade --live")[0]
        for key in ("SDK_RUNTIME", "SDK_RUNTIME_SHA256"):
            self.assertIn(key, graph[name]["requires"])
        self.assertIn('"$SDK_RUNTIME_SHA256" "$SDK_RUNTIME" | shasum -a 256 --check', setup)
        self.assertIn('export NOCTIUM_REPLAY_RUNTIME="$SDK_RUNTIME"', setup)
        self.assertIn('export NOCTIUM_REPLAY_ADDON="$work/noctium_node.node"', setup)
        self.assertIn('bash sdk/node/build.sh "$NOCTIUM_REPLAY_ADDON"', setup)

    def test_every_sdk_consumer_checks_the_archive_before_use(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        shell = RUN["DRIVER"].read_text()
        check, = (block for block in shell.split('case "$step" in')
                  if "require_input SDK_ARCHIVE SDK_ARCHIVE_SHA256" in block)
        consumers = {"R8", "R9d-ScalarWitness", "R9d-Staged-upgrade", "R9d-Counters",
                     "R9d-All", "R13a", "R13c", "R14"}
        self.assertEqual(set(check.split(")")[0].strip().split("|")), consumers)
        for name in consumers:
            self.assertTrue({"SDK_ARCHIVE", "SDK_ARCHIVE_SHA256"} <= set(graph[name]["requires"]))
        self.assertIn('"$SDK_ARCHIVE_SHA256" "$SDK_ARCHIVE" | shasum -a 256 --check', check)
        self.assertIn('proof replay-sdk-hosts --host rust --host node --archive "$SDK_ARCHIVE"', shell)
        self.assertIn("archive/node_modules/@noctium/sdk/web", graph["R13a"]["products"])
        self.assertIn('cmp "$SDK_ARCHIVE" "$work/../R13a.current/archive/sdk.tgz"', shell)

    def test_r13c_refreshes_both_helper_proofs_with_another_verifier(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        step = RUN["DRIVER"].read_text().split("  R13c)")[1].split(";;")[0]
        self.assertIn("NOCTIUM_PROOF_SERVER", graph["R13c"]["requires"])
        self.assertEqual(graph["R13c"]["outputs"], ["tests/helpers/helper-prove-evidence.json"])
        ordered = ['require_input NOCTIUM_PROOF_SERVER', 'compile tests/HelperSource.lean',
                   'for name in helperDirect helperComposed', 'build/zkir/bin/zkir compile',
                   'node tests/helpers/qualify.mjs "$work/helpers" prove "$NOCTIUM_TYPED_WITNESS_BUNDLE/keys/entrypoint.verifier"',
                   'cp "$work/helpers/helper-prove-evidence.json" "$1"']
        positions = [step.index(item) for item in ordered]
        self.assertEqual(positions, sorted(positions))

    def test_a_review_never_credits_a_pending_record(self):
        gate = runpy.run_path(str(ROOT / "scripts/review-evidence.py"))
        review = {"records": {"fresh": [], "waiting": [], "without-build": []},
                  "open": {"records": {"without-build": "R10"}}, "pending": {"waiting": {"step": "R5"}}}
        self.assertEqual(gate["credited"](review), {"fresh"})

    def test_all_retained_records_have_owners_and_an_exact_review(self):
        gate = runpy.run_path(str(ROOT / "scripts/review-evidence.py"))
        groups = json.loads(gate["KEEP"].read_bytes())
        graph = json.loads(RUN["GRAPH"].read_bytes())
        owners = gate["assignments"](groups, graph)
        self.assertEqual(len(owners), 1337)
        self.assertEqual(owners["docs/guide/limits.md"], "R16-review")
        with self.assertRaisesRegex(ValueError, "distinct KEEP entries"):
            gate["assignments"]({**groups, "page": [p for p in groups["page"] if p != "docs/guide/limits.md"]}, graph)
        self.assertEqual(owners["docs/guide/owner.md"], "R16-review")
        self.assertEqual(len(groups["port"]), 652)
        self.assertEqual(graph["R16-pending"]["after"], ["R13", "R12"])
        self.assertEqual(graph["R16-pending"]["outputs"][0], "docs/compatibility/pending-evidence.json")
        for name in ("R16-quick", "R16-review"):
            self.assertEqual(graph[name]["after"], ["R16-site"])
        self.assertEqual(graph["R16-site"]["after"], ["R16-pending"])
        self.assertEqual(graph["R16-site"]["outputs"], ["site/native-counts.json", "site/reviewed.json"])
        self.assertIn("KEEP_REVIEW", graph["R16-review"]["review_inputs"])
        self.assertIn("scripts/check-live-record-runs.py", RUN["DRIVER"].read_text())
        self.assertIn("scripts/rehearse-quick.py", RUN["DRIVER"].read_text())
        graph["R1"]["outputs"].pop()
        with self.assertRaisesRegex(ValueError, "missing refresh owner"):
            gate["assignments"](groups, graph)
        expected = {"revision": "one", "records": {"a": ["input", "R16-review", "hash"]}}
        review = dict(expected, reviewer="reader", decision="approved")
        gate["verify"](expected, review)
        for change in (dict(revision="two"), dict(records={}), dict(reviewer=" "), dict(decision="pending")):
            with self.assertRaisesRegex(ValueError, "review must approve"):
                gate["verify"](expected, review | change)

    def test_quick_rehearsal_includes_each_workflow_command(self):
        quick = runpy.run_path(str(ROOT / "scripts/rehearse-quick.py"))
        steps = quick["quick_steps"](ROOT)
        self.assertEqual(len(steps), 20)
        workflow = (ROOT / ".github/workflows/ci.yml").read_text().split("  review-workflow:")[0]
        self.assertEqual(len(steps), workflow.count("        run:"))
        for step in steps:
            command = quick["offline"](step["run"])
            self.assertNotIn("git fetch", command)
            self.assertNotIn("pipx install", command)
            self.assertNotIn("rustup toolchain install", command)
            subprocess.run(["bash", "-n", "-c", command], check=True)

    def test_linux_quick_runs_the_same_job_and_returns_its_failure(self):
        quick = runpy.run_path(str(ROOT / "scripts/rehearse-quick.py"))
        launcher = ROOT / "scripts/rehearse-quick-linux.sh"
        with tempfile.TemporaryDirectory() as folder, patch.object(subprocess, "call", return_value=7) as call:
            self.assertEqual(quick["main"](["--linux", folder]), 7)
            call.assert_called_once_with(["bash", launcher, Path(folder).resolve()])
        script = launcher.read_text()
        self.assertIn("python3 -B scripts/rehearse-quick.py /logs", script)
        self.assertIn("--network none", script)
        subprocess.run(["bash", "-n", launcher], check=True)

    def test_unknown_cycles_overlaps_and_paused_inputs(self):
        validate = RUN["validate"]
        for graph, reason in zip(({"R1": node("R2")}, {"R1": node("R1")},
                      {"R1": node(outputs=["README.md", "README.md"])},
                      {"R1": node(outputs=["sdk/swift/Package.swift"])},
                      {"R1": node(outputs=["../README.md"])}),
                                 ["invalid dependency", "cycle", "duplicate output", "paused", "unsafe"], strict=True):
            with self.subTest(graph=graph), self.assertRaisesRegex(ValueError, reason):
                validate(graph, set(graph))
        with self.assertRaisesRegex(ValueError, "unmatched steps"):
            validate({"R1": node()}, set())

    def test_a_step_that_is_not_run_orders_its_dependents_and_keeps_them_open(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        self.assertEqual({k for k, v in graph.items() if "not_run" in v}, {"R10", "R13"})
        for name in ("R10", "R13"):
            reason = graph[name]["not_run"]
            self.assertEqual(reason, "no second builder; short GitHub runs only")
            trial = {name: node(not_run=reason), "R1": node(name), "R2": node("R1"), "R3": node()}
            with tempfile.TemporaryDirectory() as tmp:
                calls, progress = [], Path(tmp) / "progress"

                def run(step, *args):
                    calls.append(step)
                    return "PASS", "log", 1

                with patch.dict(SCOPE, STATE=Path(tmp), changed=set, run_step=run), \
                        patch.dict("os.environ", NOCTIUM_REFRESH_PROGRESS=str(progress)), \
                        redirect_stdout(io.StringIO()) as out:
                    self.assertEqual(RUN["schedule"](trial, trial, "a", Path(tmp), False), 1)
                self.assertEqual(set(calls), {"R1", "R2", "R3"})
                self.assertIn(name + "\tNOT_RUN", out.getvalue())
                for step in ("R1", "R2"):
                    self.assertRegex(out.getvalue(), rf"{step}\tPASS\t1\tlog; stays open: {name}\n")
                    self.assertRegex(progress.read_text(), rf" {step} PASS 1 open:{name}\n")
                self.assertRegex(out.getvalue(), r"R3\tPASS\t1\tlog\n")
                self.assertFalse((Path(tmp) / f"{name}.json").exists())

    def test_a_step_that_is_not_run_cannot_be_recorded_as_passed(self):
        step = node(not_run="no builder")
        with tempfile.TemporaryDirectory() as tmp, patch.dict(SCOPE, STATE=Path(tmp), changed=set):
            with self.assertRaisesRegex(ValueError, "cannot pass"):
                RUN["run_step"]("R10", step, Path(tmp), "key")
            self.assertEqual(list(Path(tmp).iterdir()), [])
            (Path(tmp) / "R10.json").write_text("{}")
            graph = {"R10": step, "R1": node("R10")}
            with patch.dict(SCOPE, run_step=lambda *args: self.fail("ran after a false pass")), \
                    redirect_stdout(io.StringIO()) as out:
                self.assertEqual(RUN["schedule"](graph, graph, "a", Path(tmp), False), 1)
            self.assertIn("R10\tFAILED", out.getvalue())
            self.assertIn("R1\tBLOCKED", out.getvalue())
        with self.assertRaisesRegex(ValueError, "needs a reason"):
            RUN["validate"]({"R10": node(not_run=" ")}, {"R10"})

    def test_a_checkpoint_names_the_checks_that_stay_open(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            driver = folder / "task.sh"
            driver.write_text("echo completed R1\n")
            with patch.dict(SCOPE, STATE=folder, DRIVER=driver, changed=set):
                self.assertEqual(RUN["run_step"]("R1", node(light=True), folder, "a", ["R10"])[0], "PASS")
            self.assertEqual(json.loads((folder / "R1.json").read_bytes())["open"], ["R10"])

    def test_a_review_cannot_accept_a_record_of_a_step_that_is_not_run(self):
        gate = runpy.run_path(str(ROOT / "scripts/review-evidence.py"))
        graph = json.loads(RUN["GRAPH"].read_bytes())
        owners = gate["assignments"](json.loads(gate["KEEP"].read_bytes()), graph)
        still_open = gate["open_evidence"](owners, graph)
        self.assertEqual(set(still_open["records"]),
                         {*graph["R10"]["outputs"], *graph["R13"]["outputs"]})
        paused = "docs/development/private-claim-hosts-all-2026-12-26.json"
        self.assertEqual(still_open["pausedHosts"][paused], "not renewed")
        self.assertTrue(all(paused not in node["outputs"] for node in graph.values()))
        self.assertEqual(still_open["steps"]["R12"], ["R10"])
        self.assertEqual(still_open["steps"]["R16-review"], ["R10", "R13"])
        with patch.dict(gate["inventory"].__globals__, assignments=lambda *args: owners):
            listed = gate["inventory"](ROOT, {}, graph, "one")
        self.assertEqual(listed["open"], still_open)
        expected = {"revision": "one", "records": {}, "open": still_open}
        review = dict(expected, reviewer="reader", decision="approved")
        gate["verify"](expected, review)
        without = {k: v for k, v in review.items() if k != "open"}
        for change in (without, dict(review, open={}),
                       dict(review, open=dict(still_open, records={})),
                       dict(review, open=dict(still_open, steps={}))):
            with self.assertRaisesRegex(ValueError, "open check"):
                gate["verify"](expected, change)

    def test_fresh_runs_do_not_reuse(self):
        driver = RUN["DRIVER"].read_text()
        coins = (ROOT / "scripts/localnet10/coins.mjs").read_text()
        self.assertIn("mode === 'fresh' ? { reason: 'fresh run required' } : readiness('inspect'", coins)
        self.assertNotIn("--reuse", driver)
        self.assertNotIn("run reused", driver)
        self.assertIn("node scripts/localnet10/coins.mjs fresh", driver)

    def test_snapshot_producer_owns_its_compiled_inputs_before_the_global_comparison(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        export = runpy.run_path(str(ROOT / "scripts/regenerate-snapshot-fixtures.py"))
        self.assertIn("R2", graph["R1"]["after"])
        self.assertIn("lake build noctium", RUN["DRIVER"].read_text().split("  R2)")[1].split("  R3)")[0])
        for path in export["compiler_origins"]():
            self.assertIn(str(path.relative_to(ROOT)), graph["R2"]["outputs"])

    def test_each_step_builds_the_examples_it_starts(self):
        for step in re.split(r"^  (?=R[\w-]+\)$)", RUN["DRIVER"].read_text(), flags=re.M)[1:]:
            for example in re.findall(r"debug/examples/(\w+)", step):
                with self.subTest(step=step.splitlines()[0], example=example):
                    self.assertRegex(step.split("debug/examples/")[0], rf"cargo .* --example {example}\n")

    def test_the_guarded_bundle_gets_its_zkir_build(self):
        driver = RUN["DRIVER"].read_text()
        self.assertLess(driver.index('export NOCTIUM_ZKIR_BUILD_DIR="$PWD/build/zkir"'), driver.index('case "$step" in'))

    def test_a_step_owns_the_pins_of_its_records(self):
        pins = runpy.run_path(str(ROOT / "scripts/record_pins.py"))
        graph = json.loads(RUN["GRAPH"].read_bytes())
        owner = {output: step for step, node in graph.items() for output in node["outputs"]}
        files = {str(path.relative_to(ROOT)) for path in (ROOT / pins["PINS"]).iterdir()}
        self.assertEqual(files, {name for name in owner if name.startswith(pins["PINS"])})
        for name, records in pins["OWNERS"].items():
            step = owner[f"{pins['PINS']}/{name}.json"]
            self.assertEqual({owner[record] for record in records}, {step})
            self.assertRegex(RUN["DRIVER"].read_text(), rf'record_pins write {name}\b|    pinned="?{name}"?\n')

    def test_a_step_compares_no_new_record_with_the_pin_of_the_last_run(self):
        driver = RUN["DRIVER"].read_text()
        for write, *checks in (("record_pins write ticket-pair", "replay-ticket-pair --check", "replay-ticket-pair --audit"),
                               ("record_pins write layout-migration", "replay-layout-migration --check"),
                               ("record-claim-pins", 'current.py --raw "$work/run"', 'restored.py --raw "$work/run"')):
            for check in checks:
                self.assertLess(driver.index(write), driver.index(check))
        self.assertIn('--call "$work/sdk-pair-witness-call.json"', driver)

    def test_builder_decisions_keep_the_real_dependents_open(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        waiting = RUN["open_checks"](graph, RUN["validate"](graph, set(graph)))
        self.assertEqual({k: v for k, v in waiting.items() if v}, {
            "R12-list": ["R10"], "R15": ["R10"], "R12": ["R10"], "R13": ["R10"],
            "R16-pending": ["R10", "R13"], "R16-site": ["R10", "R13"], "R16-review": ["R10", "R13"], "R16-quick": ["R10", "R13"]})

    def test_an_earlier_refresh_has_a_different_checkpoint_key(self):
        with patch.dict("os.environ", NOCTIUM_REFRESH_SESSION="first"):
            earlier = RUN["fingerprint"](node(), "same", {})
        with patch.dict("os.environ", NOCTIUM_REFRESH_SESSION="second"):
            self.assertNotEqual(earlier, RUN["fingerprint"](node(), "same", {}))

    def test_preflight_failure_stops_before_scheduling(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(SCOPE, STATE=Path(tmp), changed=lambda: set(),
                schedule=lambda *args: self.fail("scheduled after a failed preflight")), \
                patch.object(sys, "argv", ["refresh", "--base", "HEAD^"]):
            original = subprocess.run

            def refuse(command, **options):
                if "scripts/native_preflight.py" in command:
                    self.assertEqual(command[-2:], ["--base", "HEAD^"])
                    self.assertTrue(options["check"])
                    raise subprocess.CalledProcessError(1, command)
                return original(command, **options)

            with patch.object(subprocess, "run", refuse), self.assertRaisesRegex(
                    subprocess.CalledProcessError, r"scripts/native_preflight\.py.*exit status 1"):
                RUN["main"]()

    def test_plan_has_no_side_effects(self):
        with tempfile.TemporaryDirectory() as tmp:
            state = Path(tmp) / "unused"
            with patch.dict(SCOPE, STATE=state), patch.object(sys, "argv", ["refresh", "--plan"]), \
                    patch.dict(SCOPE, run_step=lambda *args: self.fail("ran a producer")), \
                    redirect_stdout(io.StringIO()) as output:
                self.assertEqual(RUN["main"](), 0)
            self.assertFalse(state.exists())
            self.assertIn("R9b\tPLAN\t5117", output.getvalue())
            self.assertIn("review required", output.getvalue())
            self.assertIn("no completed check", output.getvalue())

    def test_checkpoint_refuses_changed_log_output_or_input(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            file = directory / "R1.json"
            check = RUN["reason"]
            self.assertTrue(check(file, "input", "out"))
            file.write_text("{")
            self.assertTrue(check(file, "input", "out"))
            work = directory / "attempt"
            work.mkdir()
            (directory / "R1.current").symlink_to(work.name)
            log = work / "step.log"
            log.write_text("completed R1")
            RUN["save"](file, dict(inputs="input", outputs="out", log="attempt/step.log",
                                   sha256=RUN["sha"](log.read_bytes())))
            self.assertFalse(check(file, "input", "out"))
            self.assertTrue(check(file, "changed", "out"))
            self.assertTrue(check(file, "input", "changed"))
            log.write_text("other")
            self.assertTrue(check(file, "input", "out"))
            log.unlink()
            self.assertTrue(check(file, "input", "out"))

    def test_rejects_undeclared_intermediate_writes(self):
        with self.assertRaisesRegex(ValueError, "unapproved preparation"):
            RUN["validate"]({"R1": node(prepare=["README.md"])}, {"R1"})

    def test_resume_requires_the_same_compiler_executable(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            driver = folder / "task.sh"
            driver.write_text("echo binary > compiler\necho completed R1\n")
            step = node(light=True, tools=["compiler"])
            with patch.dict(SCOPE, ROOT=folder, STATE=folder, DRIVER=driver, changed=set, git=lambda *a: "head"):
                self.assertEqual(RUN["run_step"]("R1", step, folder, "a")[0], "PASS")
                args = (folder / "R1.json", "a", RUN["digest"]([]), (), step["tools"])
                self.assertFalse(RUN["reason"](*args))
                (folder / "compiler").write_text("changed")
                self.assertTrue(RUN["reason"](*args))
                (folder / "compiler").unlink()
                self.assertTrue(RUN["reason"](*args))

    def test_products_are_rechecked_on_resume(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            driver = folder / "task.sh"
            driver.write_text('echo bytes > "$2/report"\necho completed R1\n')
            step = node(light=True, products=["report"])
            with patch.dict(SCOPE, STATE=folder, DRIVER=driver, changed=set):
                self.assertEqual(RUN["run_step"]("R1", step, folder, "a")[0], "PASS")
                args = (folder / "R1.json", "a", RUN["digest"]([]), step["products"])
                self.assertFalse(RUN["reason"](*args))
                report = folder / "R1.current/report"
                report.write_text("tampered")
                self.assertTrue(RUN["reason"](*args))
                report.unlink()
                self.assertTrue(RUN["reason"](*args))

    def test_failed_output_is_quarantined_without_touching_other_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=folder, text=True).strip()
            git("init", "-q")
            (folder / "record").write_text("baseline")
            git("add", "record")
            git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "test")
            driver = folder / "task.sh"
            driver.write_text("echo partial > record\necho keep > unrelated\nexit 1\n")
            with patch.dict(SCOPE, ROOT=folder, STATE=folder, DRIVER=driver, git=git):
                step = node(light=True, outputs=["record"])
                status, log, _ = RUN["run_step"]("R1", step, folder, "a")
                self.assertEqual(status, "FAILED")
                self.assertEqual((folder / "record").read_text(), "baseline")
                self.assertEqual((folder / "unrelated").read_text(), "keep\n")
                self.assertEqual((Path(log).parent / "partial/record").read_text(), "partial\n")

    def test_failure_blocks_descendants_but_not_other_work(self):
        graph = {"R1": node(light=True), "R2": node("R1"), "R3": node(light=True)}
        calls = []

        def run(name, *args):
            calls.append(name)
            return ("FAILED" if name == "R1" else "PASS", "log", 1)

        with tempfile.TemporaryDirectory() as tmp, patch.dict(
                SCOPE, STATE=Path(tmp), changed=set, run_step=run), redirect_stdout(io.StringIO()) as out:
            self.assertEqual(RUN["schedule"](graph, graph, "a", Path(tmp), False), 1)
        self.assertEqual(set(calls), {"R1", "R3"})
        self.assertIn("R2\tBLOCKED", out.getvalue())

    def test_gates_require_a_named_completion_and_protect_interrupted_runs(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            driver = folder / "task.sh"
            driver.write_text("exit 0\n")
            with patch.dict(SCOPE, STATE=folder, DRIVER=driver, changed=set):
                execute = RUN["run_step"]
                self.assertEqual(execute("R1", node(light=True), folder, "a")[0], "FAILED")
                driver.write_text("echo completed R1\n")
                self.assertEqual(execute("R1", node(light=True), folder, "a")[0], "PASS")
                self.assertFalse(RUN["reason"](folder/"R1.json", "a", RUN["digest"]([])))
                (folder / "R2.pending").write_text("in progress")
                self.assertEqual(execute("R2", node(port=39944), folder, "b")[0], "REVIEW")


    def test_wrong_pin_writer(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        pin = "scripts/record-pins/elaboration.json"
        graph["R6-a1"]["outputs"].remove(pin)
        graph["R6-a"]["outputs"].append(pin)
        with self.assertRaisesRegex(ValueError, "wrong writer"):
            RUN["validate"](graph, set(graph))

    def test_undeclared_product(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        graph["R6-deployment"]["outputs"].remove("docs/development/sdk-deployment-corpus.json")
        with self.assertRaisesRegex(ValueError, "undeclared outputs"):
            RUN["validate"](graph, set(graph))

    def test_producer_and_reader_converge(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            state = root / "state"
            state.mkdir()
            driver = root / "driver.sh"
            driver.write_text('if [[ "$1" == R6-a1 ]]; then printf "{}\\n" > "$4"\n'
                              'python3 -B - "$4" "$5" "$6" <<\'PY\'\n'
                              'import hashlib,json,sys,pathlib\n'
                              'a,b,p=sys.argv[1:]\n'
                              'pathlib.Path(p).write_text(json.dumps({n:hashlib.sha256(pathlib.Path(n).read_bytes()).hexdigest() for n in (a,b)}))\n'
                              'PY\nfi\necho completed "$1"\n')
            names = json.loads(RUN["GRAPH"].read_bytes())["R6-a1"]["outputs"]
            graph = {"R6-a1": node(light=True, outputs=names), "reader": node("R6-a1", light=True)}
            for name in names:
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text("{}")
            def git(*args):
                return "\n".join([*names, "driver.sh"]) if args[0] == "ls-files" else "head"
            with patch.dict(SCOPE, ROOT=root, STATE=state, DRIVER=driver, changed=set, git=git):
                for expected in ("PASS", "SKIP"):
                    with redirect_stdout(io.StringIO()) as log:
                        self.assertEqual(RUN["schedule"](graph, graph, RUN["sources"](graph), root, False), 0)
                    for step in graph:
                        self.assertIn(f"{step}\t{expected}\t", log.getvalue())
                (root / names[0]).write_text('{"changed":true}')
                with self.assertRaisesRegex(ValueError, "products differ"):
                    RUN["verify_products"]("R6-a1", root)


if __name__ == "__main__":
    unittest.main()
