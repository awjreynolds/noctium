"""Negative controls for a freshly replayed SDK operation report."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import patch

checker = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))


class Profile(unittest.TestCase):
    def test_join(self):
        result = checker["check"](profile, record, recovery)
        self.assertIs(result["releaseApproved"], False)
        self.assertEqual(result["scope"], "development-replay")

    def test_crossed_run(self):
        with self.assertRaisesRegex(ValueError, "recovery projection"):
            checker["check"](profile, record, record)
        with self.assertRaisesRegex(ValueError, "wrong localnet outcome"):
            checker["compare"](json.loads(profile), json.loads(recovery))

    def test_live_profile(self):
        rows = json.loads(recovery)
        result = checker["check_live"](directory, rows)
        self.assertEqual(result["localnetProjectionSha256"], checker["RECOVERY_PIN"])
        self.assertIs(result["releaseApproved"], False)
        rows[0]["browserFinalizedHeight"] = "12"
        self.assertNotEqual(result, checker["check_live"](directory, rows))
        for field, value in (("privateCommitsPerCall", True), ("extra", "unreviewed"),
                             ("browserFinalizedHeight", "0"), ("nodeFinalizedHeight", "08"),
                             ("nodeFinalizedHeight", str(2**64)), ("droppedAcknowledgement", True)):
            changed = deepcopy(rows)
            changed[0][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                checker["check_live"](directory, changed)
        for changed in (rows[:1], rows[::-1], rows + rows):
            with self.assertRaises(ValueError):
                checker["check_live"](directory, changed)

    def current_build(self, summary):
        from replay_corpus import EDITION, REPLAY_WORKERS, REPLAY_BROWSER_ADAPTER, REPLAY_NODE_ADAPTER
        from replay_graph import LIVE_GRAPH_OUTPUTS, LIVE_GRAPH_SDK, LIVE_GRAPH_SOURCES

        previous = summary["buildSha256"]
        build = {k: v for k, v in previous.items() if not k.startswith("web/") and k != "nodeContractRequest"}
        build.update(REPLAY_WORKERS, nodeAdapter=REPLAY_NODE_ADAPTER, browserAdapter=REPLAY_BROWSER_ADAPTER)
        build["scalarDevelopmentEdition"] = EDITION["FINALITY_RECORD_PIN"]
        build.update(LIVE_GRAPH_SOURCES)
        build.update(LIVE_GRAPH_OUTPUTS)
        build["installedFiles"].update(LIVE_GRAPH_SDK)
        build["installedFiles"]["node/transaction.mjs"] = REPLAY_NODE_ADAPTER
        build["transactionHost"] = LIVE_GRAPH_SDK["typescript/dist/transaction-host.js"]
        return build

    @staticmethod
    def synthetic_followups(summary):
        from replay_corpus import FINALITY
        result = {}
        for scenario, hosts in summary["publicReceipts"].items():
            result[scenario] = {}
            for name, pair in hosts.items():
                call = pair["call"]
                height = str(int(call["finalizedHeight"]) + 1)
                def digest(label):
                    return hashlib.sha256(f"fixture/{scenario}/{name}/{label}".encode()).hexdigest()
                result[scenario][name] = dict(
                    call, transactionId=digest("tx"), extrinsicHash=digest("extrinsic"),
                    height=height, finalizedHeight=height, blockHash=digest("block"),
                    finalizedHash=digest("block"), contractStateSha256=FINALITY["SECOND_CALL_STATE"],
                )
        return result

    def test_followup_receipts_cover_distinct_chains(self):
        from replay_corpus import followup_fields
        summary = json.loads(checker["head_report"]("target-reuse"))
        with self.assertRaises(ValueError):
            followup_fields(summary)
        receipts = summary["followupReceipts"] = self.synthetic_followups(summary)
        self.assertEqual(followup_fields(summary), {"followupReceipts": receipts})
        for key in ("transactionId", "extrinsicHash"):
            crossed = deepcopy(summary)
            crossed["followupReceipts"]["normal"]["node"][key] = receipts["dropped"]["browser"][key]
            with self.subTest(key=key), self.assertRaises(ValueError):
                followup_fields(crossed)
        for change in ("missing", "crossed", "extra", "genesis", "private"):
            crossed = deepcopy(summary)
            rows = crossed["followupReceipts"]["normal"]
            if change == "missing":
                del rows["node"]
            elif change == "crossed":
                rows["node"] = rows["browser"]
            elif change == "extra":
                rows["extra"] = rows["node"]
            elif change == "genesis":
                from replay_corpus import FINALITY
                rows["node"].update(blockHash=FINALITY["GENESIS"], finalizedHash=FINALITY["GENESIS"])
            else:
                rows["browser"]["private"] = "private-marker"
            with self.subTest(change=change), self.assertRaises(ValueError):
                followup_fields(crossed)

    def test_live_publication_matches_receipts_and_excludes_extra_fields(self):
        from replay_corpus import STAGED_REFUSAL_WORKERS, RETAINED_TARGET_WORKERS
        from replay_graph import LIVE_GRAPH_OUTPUTS
        summary = json.loads(checker["head_report"]("recovery-dispatch"))
        previous = summary["buildSha256"]
        standalone = previous["nodeContractRequest"]
        build = summary["buildSha256"] = self.current_build(summary)
        summary.update(stagedWitnessRefusedOnBothHosts=True, stagedWitnessCancelledOnBothHosts=True,
                       recoveredTargetReusedOnBothHosts=True, followupCommittedOnBothHosts=True,
                       followupReceipts=self.synthetic_followups(summary))
        rows = checker["replay_rows"](summary["finalizedHeads"])
        verify = checker["check_publication"]
        stale = deepcopy(summary)
        stale["buildSha256"]["web/app.js"] = previous["web/app.js"]
        with self.assertRaisesRegex(ValueError, "unexpected live SDK application graph"):
            verify(directory, stale, rows)
        verify(directory, summary, rows)
        crash = dict(summary, nodeTerminatedAfterAcceptance=True)
        verify(directory, crash, rows, terminated=True)
        with self.assertRaisesRegex(ValueError, "unexpected live SDK summary"):
            verify(directory, crash, rows)
        with self.assertRaisesRegex(ValueError, "unexpected live SDK summary"):
            verify(directory, summary, rows, terminated=True)
        for bad in (False, 1, "true", None):
            with self.subTest(terminated=bad), self.assertRaisesRegex(ValueError, "unexpected live SDK summary"):
                verify(directory, dict(summary, nodeTerminatedAfterAcceptance=bad), rows, terminated=True)
        for suffix in ("js", "d.ts"):
            member = "typescript/dist/transaction-host." + suffix
            changed = deepcopy(summary)
            changed["buildSha256"]["installedFiles"][member] = "0" * 64
            if suffix == "js":
                changed["buildSha256"]["transactionHost"] = "0" * 64
            with self.subTest(member=member), self.assertRaisesRegex(ValueError, "unexpected live SDK application graph"):
                verify(directory, changed, rows)
            del changed["buildSha256"]["installedFiles"][member]
            with self.subTest(missing=member), self.assertRaisesRegex(ValueError, "invalid SDK archive"):
                verify(directory, changed, rows)
        for workers in (STAGED_REFUSAL_WORKERS, RETAINED_TARGET_WORKERS):
            for worker, pin in workers.items():
                stale = deepcopy(summary)
                stale["buildSha256"][worker] = pin
                with self.subTest(worker=worker), self.assertRaisesRegex(ValueError, "unexpected SDK replay worker"):
                    verify(directory, stale, rows)
        stale = deepcopy(summary)
        stale["buildSha256"]["nodeContractRequest"] = standalone
        with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
            verify(directory, stale, rows)
        for adapter in ("nodeAdapter", "browserAdapter"):
            stale = deepcopy(summary)
            stale["buildSha256"][adapter] = "0" * 64
            if adapter == "nodeAdapter":
                stale["buildSha256"]["installedFiles"]["node/transaction.mjs"] = "0" * 64
            with self.subTest(adapter=adapter), self.assertRaisesRegex(ValueError, "unexpected .*adapter"):
                verify(directory, stale, rows)
        for name in LIVE_GRAPH_OUTPUTS:
            changed = deepcopy(summary)
            changed["buildSha256"][name] = "0" * 64
            with self.subTest(output=name), self.assertRaisesRegex(ValueError, "unexpected live SDK application graph"):
                verify(directory, changed, rows)
        renamed = deepcopy(summary)
        chunk = next(name for name in LIVE_GRAPH_OUTPUTS if name.startswith("web/chunk-"))
        renamed["buildSha256"]["web/chunk-01234567.js"] = renamed["buildSha256"].pop(chunk)
        with self.assertRaisesRegex(ValueError, "unexpected live SDK application graph"):
            verify(directory, renamed, rows)
        for field, value in (("private", "private-marker"), ("releaseApproved", 0),
                             ("localnetProjectionSha256", "0" * 64),
                             ("stagedWitnessRefusedOnBothHosts", 1),
                             ("stagedWitnessCancelledOnBothHosts", 1),
                             ("stagedWitnessCancelledOnBothHosts", False),
                             ("recoveredTargetReusedOnBothHosts", 1),
                             ("recoveredTargetReusedOnBothHosts", False),
                             ("followupCommittedOnBothHosts", 1),
                             ("lostTerminalPersistAcknowledgementRecoveredOnBothHosts", 1)):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "unexpected live SDK summary"):
                verify(directory, {**summary, field: value}, rows)
        crossed_worker = deepcopy(summary)
        crossed_worker["buildSha256"]["nodeWorker"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "unexpected SDK replay worker"):
            verify(directory, crossed_worker, rows)
        for field in ("preparedCancellationDurableOnBothHosts", "stagedWitnessCancelledOnBothHosts",
                      "recoveredTargetReusedOnBothHosts", "followupCommittedOnBothHosts"):
            excluded = dict(summary)
            del excluded[field]
            with self.subTest(missing=field), self.assertRaisesRegex(ValueError, "unexpected live SDK summary"):
                verify(directory, excluded, rows)
        changed = deepcopy(rows)
        changed[0]["nodeFinalizedHeight"] = "100"
        checker["check_live"](directory, changed)
        with self.assertRaisesRegex(ValueError, "scenario differs from audited receipts"):
            verify(directory, summary, changed)

    def test_head_advancement(self):
        rows = checker["replay_rows"]
        heads = {"normal": {"node": ["7", "8", "9"], "browser": ["6", "6", "10"]},
                 "dropped": {"node": ["5", None, "5"], "browser": ["8", None, "9"]}}
        self.assertEqual(rows(heads)[0]["browserFinalizedHeight"], "6")
        for host in ("node", "browser"):
            for scenario, values in (("normal", ["8", "8", "8"]), ("normal", ["8", "7", "9"]),
                                     ("dropped", ["8", "8", "9"]), ("dropped", ["9", None, "8"])):
                changed = deepcopy(heads)
                changed[scenario][host] = values
                with self.subTest(host=host, values=values), self.assertRaises(ValueError):
                    rows(changed)

    def test_audited_public_corpus(self):
        from replay_corpus import retained_fields
        original = json.loads(checker["head_report"]("audit"))
        retained_fields(original)
        for path, value in (
            (("protocolVersions", "abiVersion"), True),
            (("toolVersions", "node"), "unknown"),
            (("buildSha256", "receiptAuditor"), "0" * 64),
            (("buildSha256", "scalarDevelopmentEdition"), "0" * 64),
            (("buildSha256", "sdkBoundaryReport"), "0" * 64),
            (("buildSha256", "nodeWorker"), "0" * 64),
            (("buildSha256", "nodeContractRequest"), "0" * 64),
            (("buildSha256", "wasm"), "0" * 64),
            (("buildSha256", "installedFiles", "web/transaction.mjs"), "0" * 64),
            (("publicReceipts", "normal", "node", "call", "extra"), "unexpected"),
            (("startHeads", "normal", "browser", "height"), "999"),
        ):
            changed = deepcopy(original)
            target = changed
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                retained_fields(changed)
        # The whole-record pin also rejects a well-shaped replacement for a historical hash.
        original["buildSha256"]["nativeRuntime"] = "1" * 64
        retained_fields(original)
        raw = (json.dumps(original, indent=2, sort_keys=True) + "\n").encode()
        with self.assertRaisesRegex(ValueError, "unreviewed SDK qualification"):
            checker["check_qualification"](directory, raw, "audit")

    def test_delayed_replay_scope(self):
        from replay_corpus import retained_fields
        old = json.loads(checker["head_report"]("audit"))
        for field in ("sdkSupplementSha256", "staleJournalRevisionRejectedOnBothHosts"):
            with self.subTest(unearned=field), self.assertRaises(ValueError):
                retained_fields({**old, field: True})
        with self.assertRaises(ValueError):
            retained_fields(old, delayed=True)
        new = json.loads(checker["head_report"]("delayed"))
        retained_fields(new, delayed=True)
        with self.assertRaises(ValueError):
            retained_fields(new)
        for label in ("nodeWorker", "browserWorker"):
            changed = deepcopy(new)
            changed["buildSha256"][label] = old["buildSha256"][label]
            with self.subTest(worker=label), self.assertRaises(ValueError):
                retained_fields(changed, delayed=True)
        for result in (False, 1, "true", None):
            with self.subTest(result=result), self.assertRaises(ValueError):
                retained_fields(dict(new, staleJournalRevisionRejectedOnBothHosts=result), delayed=True)
        with self.assertRaises(ValueError):
            retained_fields(dict(new, sdkSupplementSha256=new["buildSha256"]["sdkBoundaryReport"]), delayed=True)

    def test_progress_interruptions(self):
        from replay_corpus import progress_fields, retained_fields
        current = json.loads(checker["head_report"]("progress"))
        previous = json.loads(checker["head_report"]("delayed"))
        progress_fields(current)
        with self.assertRaises(ValueError):
            progress_fields(previous)
        with self.assertRaises(ValueError):
            retained_fields(current, delayed=True)
        for key in ("preparedProgressInterruptedOnBothHosts", "committedProgressInterruptedOnBothHosts",
                    "staleJournalRevisionRejectedOnBothHosts"):
            changed = deepcopy(current)
            del changed[key]
            with self.subTest(missing=key), self.assertRaises(ValueError):
                progress_fields(changed)
            for bad in (False, 1, "true", None):
                with self.subTest(field=key, value=bad), self.assertRaises(ValueError):
                    progress_fields({**current, key: bad})
        for key in ("archive", "nodeWorker", "browserWorker", "browserAdapter", "transactionCore", "installedFiles"):
            changed = deepcopy(current)
            changed["buildSha256"][key] = previous["buildSha256"][key]
            with self.subTest(crossed=key), self.assertRaises(ValueError):
                progress_fields(changed)
        with self.assertRaises(ValueError):
            progress_fields(dict(current, sdkSupplementSha256=previous["sdkSupplementSha256"]))
        # Even a caller who recalculates the outer digest must not elevate an integer to a boolean.
        for key in ("crossedApprovalsRefusedOnBothHosts", "stalePrivateRevisionRejectedOnBothHosts",
                    "preparedCancellationDurableOnBothHosts", "releaseApproved"):
            raw = json.dumps({**current, key: int(current[key])}).encode()
            with self.subTest(nonboolean=key), self.assertRaisesRegex(ValueError, "wrong SDK qualification"):
                with patch.dict(checker["HEAD_REPORTS"], progress=checker["sha"](raw)):
                    checker["check_qualification"](directory, raw, "progress")

    def test_repeat_requires_its_own_receipts_and_the_same_reviewed_build(self):
        original, repeat = "recovery-dispatch", "recovery-repeat"
        before, after = (checker["head_report"](name) for name in (original, repeat))
        left, right = json.loads(before), json.loads(after)
        self.assertEqual(left["buildSha256"], right["buildSha256"])
        for name, other in ((original, after), (repeat, before)):
            with self.assertRaisesRegex(ValueError, "unreviewed SDK qualification"):
                checker["check_qualification"](directory, other, name)
        # The historical repeat lacks the live staged-refusal checks.
        self.assertEqual(checker["check_qualification"](directory, after, repeat), checker["HEAD_REPORTS"][repeat])
        with self.assertRaisesRegex(ValueError, "invalid SDK archive"):
            checker["check_publication"](directory, right, checker["replay_rows"](right["finalizedHeads"]))
        current_shape = deepcopy(right)
        current_shape["followupReceipts"] = self.synthetic_followups(current_shape)
        current_shape["buildSha256"] = self.current_build(current_shape)
        for worker in ("browserWorker", "nodeWorker"):
            current_shape["buildSha256"][worker] = right["buildSha256"][worker]
        with self.assertRaisesRegex(ValueError, "unexpected SDK replay worker"):
            checker["check_publication"](directory, current_shape, checker["replay_rows"](right["finalizedHeads"]))
        for field in ("contractAddress", "transactionId", "extrinsicHash"):
            def values(report):
                return {receipt[field] for hosts in report["publicReceipts"].values()
                        for pair in hosts.values() for receipt in pair.values()}
            self.assertTrue(values(left).isdisjoint(values(right)))

    def test_retained_heads(self):
        verify = checker["check_qualification"]
        for name, pin in checker["HEAD_REPORTS"].items():
            raw = checker["head_report"](name)
            self.assertEqual(verify(directory, raw, name), pin)
            changed = json.loads(raw)
            changed["buildSha256"]["archive"] = json.loads(checker["QUALIFICATION"].read_bytes())["buildSha256"]["archive"]
            with self.assertRaisesRegex(ValueError, "unreviewed SDK qualification"):
                verify(directory, (json.dumps(changed, indent=2, sort_keys=True) + "\n").encode(), name)

    def test_historical_refusal_receipts_exclude_staged_witness_cancellation(self):
        for name in ("staged-refusal", "retained-target"):
            summary = json.loads(checker["head_report"](name))
            summary["stagedWitnessCancelledOnBothHosts"] = True
            raw = json.dumps(summary).encode()
            with (self.subTest(name=name), patch.dict(checker["HEAD_REPORTS"], {name: checker["sha"](raw)}),
                  self.assertRaisesRegex(ValueError, "wrong SDK qualification")):
                checker["check_qualification"](directory, raw, name)

    def test_historical_transaction_host_excludes_reuse_claim(self):
        from replay_corpus import REPLAY_WORKERS, TRANSACTION_HOST_NAME

        historical = checker["head_report"](TRANSACTION_HOST_NAME)
        pins = checker["HEAD_REPORTS"]
        with patch.dict(REPLAY_WORKERS, {"nodeWorker": "0" * 64, "browserWorker": "1" * 64}):
            self.assertEqual(checker["check_qualification"](directory, historical, TRANSACTION_HOST_NAME),
                             pins[TRANSACTION_HOST_NAME])
        summary = json.loads(historical)
        raw = json.dumps(dict(summary, recoveredTargetReusedOnBothHosts=True)).encode()
        with (patch.dict(pins, {TRANSACTION_HOST_NAME: checker["sha"](raw)}),
              self.assertRaisesRegex(ValueError, "wrong SDK qualification")):
            checker["check_qualification"](directory, raw, TRANSACTION_HOST_NAME)

    def test_terminal_crossed_record_requires_its_reviewed_workers(self):
        from replay_corpus import REPLAY_WORKERS

        verify = checker["check_qualification"]
        pins = checker["HEAD_REPORTS"]
        retained = checker["head_report"]("terminal-loss")
        crossed = checker["head_report"]("terminal-crossed")
        candidate = json.loads(crossed)
        with self.assertRaisesRegex(ValueError, "unreviewed SDK qualification"):
            verify(directory, retained, "terminal-crossed")
        with patch.dict(REPLAY_WORKERS, {"browserWorker": "0" * 64}):
            self.assertEqual(verify(directory, crossed, "terminal-crossed"), pins["terminal-crossed"])
            self.assertEqual(verify(directory, retained, "terminal-loss"), pins["terminal-loss"])

        journal_workers = json.loads(checker["head_report"]("journal-rejection"))["buildSha256"]
        candidate["buildSha256"]["nodeWorker"] = journal_workers["nodeWorker"]
        mixed = json.dumps(candidate).encode()
        for kind, raw in (
            ("terminal-crossed", retained),
            ("terminal-crossed", mixed),
            ("terminal-loss", crossed),
            ("terminal-node-crossed", crossed),
            ("terminal-node-crossed", retained),
        ):
            with (self.subTest(kind=kind), patch.dict(pins, {kind: checker["sha"](raw)}),
                  self.assertRaisesRegex(ValueError, "invalid SDK audit corpus")):
                verify(directory, raw, kind)

    def test_retained_qualification(self):
        raw = checker["QUALIFICATION"].read_bytes()
        verify = checker["check_qualification"]
        self.assertEqual(verify(directory, raw), checker["QUALIFICATION_PIN"])
        for key, value in (("releaseApproved", True), ("operation", "other"),
                           ("stalePrivateRevisionRejectedOnBothHosts", False),
                           ("archive", "0" * 64), ("chunk", None)):
            changed = json.loads(raw)
            build = changed["buildSha256"]
            if key == "chunk":
                del build[next(k for k in build if k.startswith("web/chunk-"))]
            elif key == "archive":
                build[key] = value
            else:
                changed[key] = value
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "unreviewed SDK qualification"):
                verify(directory, (json.dumps(changed, indent=2) + "\n").encode())

    def test_development_review(self):
        review = json.loads(checker["REVIEW"].read_bytes())
        for field, value in (("releaseApproved", True), ("observer", "all outcomes"),
                             ("entrypointIndex", 1), ("reviewedRevision", "0" * 40)):
            changed = (json.dumps({**review, field: value}, indent=2) + "\n").encode()
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "unreviewed"):
                checker["verify_review"](changed, json.loads(profile), checker["REPORT_PIN"],
                                         checker["OPERATION_SHA256"], review["reviewedProjections"])
        changed = json.loads(profile)
        changed["roles"][1]["provenance"]["modelSha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "does not cover"):
            checker["reviewed_policy"](changed)

    def test_changed_run(self):
        original = json.loads(record)
        self.assertEqual((json.dumps(original, indent=2) + "\n").encode(), record)
        for field, value in (("droppedAcknowledgement", False), ("privateCommitsPerCall", 2),
                             ("contractStateSha256", "0" * 64), ("recovered", False)):
            changed = deepcopy(original)
            changed[1][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "localnet projection"):
                checker["check"](profile, (json.dumps(changed, indent=2) + "\n").encode(), recovery)

            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "wrong localnet outcome"):
                checker["compare"](json.loads(profile), changed)

    def test_crossed_identity(self):
        for index in range(4):
            changed = json.loads(profile)
            changed["roles"][index]["provenance"]["artifactSha256"]["noctium.json"] = "0" * 64
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, "crossed SDK identity"):
                checker["compare"](changed, json.loads(record))
        changed = json.loads(profile)
        changed["roles"][2:] = changed["roles"][2:][::-1]
        with self.assertRaisesRegex(ValueError, "missing role"):
            checker["compare"](changed, json.loads(record))

    def test_changed_role(self):
        original = json.loads(profile)
        render = checker["SCALAR"]["PROFILE"]["render_json"]
        self.assertEqual(render(original).encode(), profile)
        for mutation in ("omit", "swap", "observer", "premise", "artifact", "approval"):
            changed = deepcopy(original)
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
            with self.subTest(mutation=mutation), self.assertRaisesRegex(ValueError, "proof profile"):
                checker["check"](render(changed).encode(), record, recovery)


if __name__ == "__main__":
    path = Path(sys.argv.pop(1))
    directory = path.parent
    profile = path.read_bytes()
    record = checker["RECORD"].read_bytes()
    recovery = checker["RECOVERY"].read_bytes()
    unittest.main()
