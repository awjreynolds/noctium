"""Exercise the live receipt driver without a ledger, a compiler or a proof."""
from contextlib import nullcontext, redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
live = runpy.run_path(str(ROOT / "scripts/replay-live-receipts.py"))
local = runpy.run_path(str(ROOT / "scripts/record-local-receipts.py"))
SCOPE = live["main"].__globals__
receipts = live["receipts"]
ReplayError = live["ReplayError"]
RECIPES = json.loads((ROOT / "docs/compatibility/native-live-recipes.json").read_bytes())
CALL, OTHER, STATE = "a" * 64, "b" * 64, "c" * 64
BUILT = SimpleNamespace(compiler="compiler", runtime="runtime")
KEY_RECEIPT = "tests/native-verifier-key-replacement-localnet-evidence.json"
CIRCUIT, PLAN, MANIFEST = "d" * 64, "e" * 64, "f" * 64
RECEIPT = "record.json"
FRESH_RECIPE = {"test": "test", "rows": {}, "entries": {"op": "file#op"}}
FRESH = {"test": "test", "rows": {}, "artifacts": {"op": {
    "source": "file", "entrypoint": "op", "compilerDigest": OTHER, "manifestSha256": MANIFEST,
    **dict.fromkeys(("circuitSha256", "impactPlanSha256", "profileSha256", "proverKeySha256",
                     "verifierKeySha256"), OTHER)}}}


def execution_inputs(binary):
    execution = live["live_execution"]
    identity = execution["reusable_run"].__globals__
    return {**dict.fromkeys(identity["FIELDS"], OTHER), "runtimeBinary": binary,
            "bundles": {"op": dict.fromkeys(identity["PAYLOAD"], OTHER)},
            "receiptPath": execution["digest"](RECEIPT),
            "recipe": execution["recipe_digest"](FRESH_RECIPE, {"op": MANIFEST})}


def observed(*transactions):
    rows = [{"height": 6, "transactionId": t, "outcome": "TxApplied", "blockHash": STATE,
             "extrinsicHash": CIRCUIT, "contractAddress": PLAN} for t in transactions]
    return {"genesis": live["GENESIS"], "specVersion": 1, "transactionVersion": 4,
            "finalizedHeight": 9, "blockHashes": {"6": STATE}, "transactions": rows}


class Settings(unittest.TestCase):
    names = {"node": "http://n", "cache": "/c", "bundles": "/b", "pins": '{"tip": "1"}',
             "pin.tip": "1", "bundle.tip": "/b/tip"}

    def test_standalone_recipes_supply_constructor_arguments_only(self):
        for recipe in RECIPES.values():
            if recipe["test"] != "native_client":
                continue
            source, entry = next(iter(recipe["entries"].values())).split("#")
            if "constructor(" not in (ROOT / source).read_text():
                self.assertEqual(recipe["client"]["state"], {}, entry)

    def test_standalone_proves_before_submission_without_sequence_decoding(self):
        source = (ROOT / "runtime/examples/native_client.rs").read_text()
        before_sequence, sequence = source.split("let Sequence {", 1)
        for operation in ("ContractBundleSet::new", "ledger_fields(", "finalized_data("):
            self.assertNotIn(operation, before_sequence)
            self.assertIn(operation, sequence)
        standalone = before_sequence.split("if !configuration.sequence {", 1)[1]
        prepare = standalone.index("PreparedProof::from_config_in_block(")
        prove = standalone.index("prove_call(&prepared, &call_srs).await?")
        self.assertLess(prepare, prove)
        self.assertLess(prove, standalone.index("submit("))
        self.assertIn("return Ok(());", standalone)

    def test_prefix_and_explicit_settings(self):
        expand = live["environment"]
        self.assertEqual(expand({"prefix": "X"}, self.names),
                         {"X_NODE": "http://n", "X_PARAMETER_CACHE": "/c", "X_BUNDLES": "/b",
                          "X_MANIFESTS": '{"tip": "1"}'})
        self.assertEqual(
            expand({"env": {"A": "{bundle.tip}", "B": "{pin.tip}", "C": '{"k":"{node}"}'}},
                   self.names), {"A": "/b/tip", "B": "1", "C": '{"k":"http://n"}'})
        self.assertEqual(expand({"prefix": "X", "env": {"X_NODE": "y"}}, self.names)["X_NODE"], "y")

    def test_generated_inputs_are_named_for_the_settings(self):
        asked = []
        runner = SimpleNamespace(value=lambda *words: asked.append(words) or Path("/x/a.json"))
        named = live["given_inputs"](runner, {"inputs": {"oracle": {"tree": {}}}})
        self.assertEqual(asked, [({"tree": {}}, "live-oracle")])
        self.assertEqual(live["environment"]({"env": {"A": "{input.oracle}"}}, named),
                         {"A": "/x/a.json"})

    def test_unknown_marker_is_an_error(self):
        self.assertEqual(live["fill"]("{pin.tip}", self.names), "1")
        with self.assertRaisesRegex(live["ReplayError"], "^unknown live receipt marker$"):
            live["fill"]("{pin.spend}", self.names)

    def test_reports_ignore_log_text(self):
        text = 'running {x}\ntest a ... {"height": 3}\n{"height": 4}\nok'
        self.assertEqual(live["test_reports"](text), [{"height": 3}, {"height": 4}])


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


MAP = "root_fixed_byte_record_valued_map_finalizes_on_funded_ledger"
CLAIM = {"finalizedStateMatchesPreparation": "finalized state differs from preparation"}


class Checks(unittest.TestCase):
    recipe = {"test": "t", "expect": {"rejectedBeforeSubmission": True, "rejected": ["replay"]}}
    report = {"rejectedBeforeSubmission": True, "rejected": ["replay"],
              "calls": [{"transactionId": CALL}]}

    def check(self, seen=None, partial=0, **changes):
        live["check_report"]({**self.recipe, "partial": partial}, {**self.report, **changes},
                             observed(CALL) if seen is None else seen)

    def test_partial_checkpoint_binds_finalized_state_to_its_transaction(self):
        recipe = {"test": "checkpoint", "expect": {"recoveredPartial": True}, "partial": 1}
        report = {"recoveredPartial": True, "transactionId": CALL, "finalizedStateSha256": STATE}
        seen = observed(CALL, OTHER)
        row, other = seen["transactions"]
        row.update(outcome="TxPartialSuccess", stateSha256=STATE)
        other.update(stateSha256=PLAN)
        live["check_report"](recipe, report, seen)
        for changes in ({"finalizedStateSha256": PLAN}, {"transactionId": OTHER},
                        {"finalizedStateSha256": None}):
            with self.subTest(changes=changes), self.assertRaisesRegex(ReplayError, "partial checkpoint state"):
                live["check_report"](recipe, {**report, **changes}, seen)

    def test_one_transaction_must_match_all_fields(self):
        seen = observed(CALL, OTHER)
        a, b = seen["transactions"]
        a.update(height=5, extrinsicIndex=1)
        b.update(height=6, blockHash=MANIFEST, extrinsicHash=STATE, contractAddress=CALL,
                 extrinsicIndex=2)
        self.check(seen, deploy=a, call=b)
        for key in ("transactionId", "blockHash", "height", "extrinsicHash", "contractAddress",
                    "extrinsicIndex"):
            failed = "transactionId" if key == "height" else key
            with self.subTest(key=key), self.assertRaisesRegex(ReplayError, f"the node did not finalize the {failed}"):
                self.check(seen, deploy={**a, key: b[key]}, call={**b, key: a[key]})
        with self.assertRaisesRegex(ReplayError, "the node did not finalize the contractAddress"):
            self.check(seen, contractAddress=CALL, call={"transactionId": CALL})
        with self.assertRaisesRegex(ReplayError, "the node did not finalize the height"):
            self.check(seen, transactionIds=[CALL, OTHER], callHeights=[6, 5])

    def test_prefixed_fields_and_nested_event_stay_with_their_transaction(self):
        seen = observed(CALL, OTHER)
        seen["transactions"][1].update(height=7, contractAddress=OTHER)
        self.check(seen, deploymentTransactionId=CALL, deploymentHeight=6,
                   deploymentContractAddress=PLAN, callTransaction=OTHER, callHeight=7)
        for fields, reason in (
                (dict(deploymentTransactionId=CALL, deploymentHeight=7), "did not finalize the height"),
                (dict(transactionId=CALL, event={"txHash": OTHER}), "event transaction differs from receipt"),
                (dict(issuerAddress=OTHER, issuerDeploymentHeight=6), "did not finalize the contractAddress"),
                (dict(callTransactionIds=[MANIFEST]), "did not finalize the transactionId"),
                (dict(failedClaim=CALL), "did not finalize the outcome")):
            with self.subTest(fields=fields), self.assertRaisesRegex(ReplayError, reason):
                self.check(seen, **fields)

    def test_eventless_finalized_head_is_checked_at_its_height(self):
        seen = observed(CALL)
        seen["transactions"][0]["height"] = 6
        seen["blockHashes"] = {"6": STATE, "7": MANIFEST}
        call = dict(transactionId=CALL, height=6, blockHash=STATE, finalizedHeight=7,
                    finalizedHash=MANIFEST)
        self.check(seen, call=call, finalizedTip={"height": 7, "blockHash": MANIFEST})
        for changes in (dict(finalizedHash=STATE), dict(finalizedHeight=6), dict(blockHash=MANIFEST)):
            with self.subTest(changes=changes), self.assertRaisesRegex(ReplayError, "the node did not finalize the blockHash"):
                self.check(seen, call=call | changes)

    def test_rejected_composition_reads_both_states_at_one_finalized_block(self):
        seen = observed(CALL)
        seen["blockHashes"]["7"] = MANIFEST
        height, digest = "bothStatesUnchangedAtHeight", "bothStatesUnchangedAtHash"
        pair = {height: 7, digest: MANIFEST}
        self.check(seen, refusedByNode={"swapped": pair})
        for change in ({height: 6}, {digest: STATE}, {height: 8}):
            with self.subTest(change=change), self.assertRaisesRegex(ReplayError, "did not finalize the blockHash"):
                self.check(seen, refusedByNode={"swapped": pair | change})
        for missing in ({}, {height: 7}, {digest: MANIFEST}):
            with self.subTest(missing=missing), self.assertRaisesRegex(ReplayError, "missing transaction or finalized head"):
                self.check(seen, refusedByNode={"swapped": missing})
        with self.assertRaisesRegex(ReplayError, "did not finalize the transactionId"):
            self.check(seen, refusedByNode={"swapped": pair | {"transactionId": OTHER}})
        with self.assertRaisesRegex(ReplayError, "did not finalize the height"):
            self.check(seen, call={"transactionId": CALL, "height": 7})

    def test_matching_report(self):
        self.check()
        self.check(calls=[], steps=[{"rejectedBeforeSubmission": True}])

    def test_wrong_or_missing_expectation(self):
        for changes in ({"rejectedBeforeSubmission": False}, {"rejectedBeforeSubmission": None},
                        {"rejected": []}, {"nested": {"rejectedBeforeSubmission": False}}):
            with self.assertRaisesRegex(ReplayError, "reports reject"):
                self.check(**changes)
        with self.assertRaisesRegex(ReplayError, "reports missing"):
            live["check_report"]({"test": "t", "expect": {"missing": True}}, self.report,
                                 observed(CALL))

    def test_a_list_is_compared_as_one_value_at_any_depth(self):
        recipe = {"test": "t", "expect": {"hosts": ["Rust", "C++"]}}
        for hosts in (["Rust", "C++"], ["Rust"], []):
            report = {"steps": [{"exchange": {"hosts": hosts}}], "transactionId": CALL}
            with self.subTest(hosts=hosts), (
                    nullcontext() if hosts == recipe["expect"]["hosts"]
                    else self.assertRaisesRegex(ReplayError, "reports hosts")):
                live["check_report"](recipe, report, observed(CALL))

    def test_every_reported_transaction_must_be_finalized(self):
        for field in ("transactionId", "callTransaction"):
            with self.assertRaisesRegex(ReplayError, OTHER):
                self.check(last={field: OTHER})
        with self.assertRaisesRegex(ReplayError, OTHER):
            self.check(transactionIds=[CALL, OTHER])
        with self.assertRaisesRegex(ReplayError, "any transaction"):
            self.check(seen=observed(), calls=[])

    def test_every_reported_chain_identifier_must_come_from_the_node(self):
        for field, name, known in (
                ("txHash", "transactionId", CALL), ("blockHash", "blockHash", STATE),
                ("finalizedHash", "blockHash", STATE),
                ("deploymentFinalizedHash", "blockHash", STATE),
                ("extrinsicHash", "extrinsicHash", CIRCUIT),
                ("contractAddress", "contractAddress", PLAN)):
            with self.subTest(field=field):
                self.check(event={field: known})
                with self.assertRaisesRegex(
                        ReplayError, f"^the node did not finalize the {name} \\['{OTHER}'\\]$"):
                    self.check(event={field: OTHER})

    def test_the_log_names_every_transaction_that_the_node_finalized(self):
        with tempfile.TemporaryDirectory() as folder:
            log = Path(folder, "run.log")
            log.write_text("the test prints no transaction\n")
            seen = observed(CALL, OTHER)
            live["log_observed"](log, seen)
            lines = log.read_text().splitlines()
        self.assertEqual(lines[0], "the test prints no transaction")
        self.assertEqual([json.loads(line) for line in lines[3:]], seen["transactions"])

    def test_partial_success_is_refused(self):
        seen = observed(CALL)
        seen["transactions"][0]["outcome"] = "TxPartialSuccess"
        with self.assertRaisesRegex(ReplayError, "1 transactions in part, not 0"):
            self.check(seen=seen)

    def test_a_recipe_states_how_many_transactions_apply_in_part(self):
        seen = observed(CALL)
        with self.assertRaisesRegex(ReplayError, "0 transactions in part, not 1"):
            self.check(seen=seen, partial=1)
        seen["transactions"][0]["outcome"] = "TxPartialSuccess"
        self.check(seen=seen, partial=1)
        seen["transactions"][0]["outcome"] = "TxFailed"
        with self.assertRaisesRegex(ReplayError, "outcome TxFailed"):
            self.check(seen=seen)

    def test_only_applied_named_entries_support_live_rows(self):
        row = "C-ADT-COUNTER-INCREMENT"
        recipe = {**self.recipe, "entries": {"bundle": "tests/A.lean#A.apply"},
                  "rows": {row: ["bundle"]}}
        seen = observed(CALL)
        step = seen["transactions"][0]
        step.update(event="ContractCall", entryPoints=["apply"])
        live["check_report"](recipe, self.report, seen)
        for change, fields in [
                ({"rows": {"C-UNKNOWN": ["bundle"]}}, {}),
                ({"rows": {row: ["missing"]}}, {}),
                ({"entries": {"bundle": "A#A.apply", "second": "B#B.apply"}}, {}),
                ({}, {"event": "ContractDeploy"}), ({}, {"entryPoints": ["reduce"]}),
                ({"partial": 1}, {"outcome": "TxPartialSuccess"})]:
            with self.subTest(change=change, fields=fields), self.assertRaisesRegex(ReplayError, "row"):
                live["check_report"]({**recipe, **change}, self.report,
                                     {**seen, "transactions": [{**step, **fields}]})

    def test_a_missing_block_reader_is_named_before_any_work(self):
        with tempfile.TemporaryDirectory() as folder, patch.dict(
                SCOPE, OBSERVER_PACKAGES=Path(folder),
                run=lambda *_: self.fail("started without its block reader")), patch.object(
                sys, "argv", ["replay", "--cache", folder, "native-registry-receipt"]):
            with self.assertRaisesRegex(ReplayError, "npm ci"):
                live["main"]()
            (Path(folder) / "node_modules/@polkadot/api").mkdir(parents=True)
            with patch.dict(SCOPE, run=lambda *_: []):
                live["main"]()

    def test_the_observer_reads_the_chain_of_the_shared_constants(self):
        commands = []
        done = SimpleNamespace(returncode=0, stdout="{}", stderr="")
        with patch.object(SCOPE["subprocess"], "run",
                          lambda command, **_: commands.append(command) or done):
            live["observe"]("http://n", 7)
        self.assertEqual(commands[0][2:], ["http://n", live["GENESIS"], "7"])

    def test_observer_keeps_eventless_block_hashes(self):
        with tempfile.TemporaryDirectory() as folder, patch.dict(
                os.environ, NOCTIUM_WALLET_DEPENDENCIES=folder):
            package = Path(folder, "node_modules/@polkadot/api")
            package.mkdir(parents=True)
            (package / "index.js").write_text("""
const number = {toNumber: () => 7};
const chain = {
  getBlockHash: h => ({toHex: () => '0x' + (h ? String(h).repeat(64) : process.argv[3])}),
  getHeader: () => ({number}), getFinalizedHead: () => 'head', getBlock: () => ({block: {}})
};
exports.WsProvider = class {};
exports.ApiPromise = {create: () => ({
  rpc: {chain, state: {getRuntimeVersion: () => ({specVersion: number, transactionVersion: number})}},
  at: () => ({query: {system: {events: () => []}}}), disconnect: () => {}
})};
""")
            result = live["observe"]("http://127.0.0.1", 5)
        self.assertEqual(result["transactions"], [])
        self.assertEqual(result["blockHashes"], {"6": "6" * 64, "7": "7" * 64})

    def test_a_failed_block_reader_is_refused_even_with_output(self):
        def observe(code):
            done = SimpleNamespace(returncode=code, stdout='{"transactions": []}', stderr="no block\n")
            with patch.object(SCOPE["subprocess"], "run", lambda *_, **__: done):
                return live["observe"]("http://n", 7)

        self.assertEqual(observe(0), {"transactions": []})
        with self.assertRaises(ReplayError) as refused:
            observe(1)
        self.assertEqual(str(refused.exception), "reading the finalized blocks failed:\nno block\n")


class Bundles(unittest.TestCase):
    def test_bundle_digests_come_from_the_assembled_manifest(self):
        with tempfile.TemporaryDirectory() as folder:
            made = Path(folder) / "step" / "bundle"
            made.mkdir(parents=True)
            manifest = made / "manifest.json"
            manifest.write_text(json.dumps({
                "compiler": {"sourceDigest": PLAN}, "zkirRevision": "0" * 40, "entries": [
                {"role": "circuit", "sha256": CIRCUIT}, {"role": "plan", "sha256": PLAN},
                {"role": "verifierKey", "sha256": OTHER}, {"role": "abi", "sha256": STATE}]}))
            asked = []
            runner = SimpleNamespace(assembled=lambda part: asked.append(part) or made)
            recipe = {"roles": ["ledger"], "entries": {"tip": "tests/A.lean#A.tip", "other": "tests/B.lean#B.run"}}
            log = Path(folder) / "step.log"
            log.write_text('{"status": "assembled", "k": 13, "rows": 6646}\n')
            step = {"ok": True, "files": {"A.other.witness.json": STATE}, "log": "a.log"}
            with patch.dict(live["replay"], emit=lambda *_: (step, None), STATE=Path(folder),
                            load_step=lambda key: {"log": f"{key}.log"}):
                _, digests = live["bundle"](runner, recipe, "tip")
                step["files"]["A.tip.witness.json"] = STATE
                live["bundle"](runner, recipe, "tip")
                log.write_text('{"status": "assembled"}\n')
                with self.assertRaisesRegex(ReplayError, "printed no circuit size; see .*step.log"):
                    live["bundle"](runner, recipe, "tip")
                asked.pop()
                step["ok"] = False
                with self.assertRaisesRegex(ReplayError, "did not compile; see a.log"):
                    live["bundle"](runner, recipe, "tip")
            self.assertEqual(digests, {
                "source": "tests/A.lean", "entrypoint": "A.tip",
                "manifestSha256": live["replay"]["digest_path"](manifest),
                "compilerDigest": PLAN, "nativeZkirRevision": "0" * 40, "k": 13, "rows": 6646,
                "circuitSha256": CIRCUIT, "impactPlanSha256": PLAN, "verifierKeySha256": OTHER})
        self.assertEqual(asked, [{"assemble": "A.tip", "source": "tests/A.lean",
                                  "contracts": ["tests/A.lean", "tests/B.lean"],
                                  "roles": ["ledger"], "witness": has} for has in (False, True)])

    def test_new_receipt_binds_current_artifacts_only(self):
        source = "tests/ReceiveUnshielded.lean"
        artifacts = {"tip": {"source": source, "manifestSha256": MANIFEST,
                             "circuitSha256": CIRCUIT, "impactPlanSha256": PLAN}}
        with patch.dict(SCOPE, program_record=lambda _: {"path": "p"}):
            rows = {"C-ADT-COUNTER-INCREMENT": ["tip"]}
            value = live["receipt"]({"test": "t", "rows": rows}, "0" * 40, SimpleNamespace(live_compiled=OTHER),
                                    artifacts, observed(CALL), {"transactionId": CALL})
        self.assertEqual(value["rows"], rows)
        emitted = {CIRCUIT: [source, "A.tip.zkir"], PLAN: [source, "A.tip.impact.json"]}
        found = receipts.compare("docs/x-localnet-receipt.json", value, emitted)
        self.assertEqual((found["state"], found["unmatched"], found["live"]),
                         ("identical", [], True))
        changed = receipts.compare("docs/x-localnet-receipt.json", value,
                                   {CIRCUIT: emitted[CIRCUIT]})
        self.assertEqual(changed["unmatched"], ["artifacts.tip.impactPlanSha256"])


class Runs(unittest.TestCase):
    def setUp(self):
        self.names = {}

    def test_settings_name_each_bundle_and_parameter_file(self):
        self.attempt({"transactionId": CALL}, observed(CALL), entries={"tip-bundle": "s#e"})
        self.assertEqual(json.loads(self.names["pins"]), {"tip": self.manifest})
        self.assertEqual(self.names["pin.tip-bundle"], self.manifest)
        self.assertEqual(self.names["srs.tip-bundle"], live["replay"]["sha256"](b"srs"))

    def attempt(self, report, seen, recorded=None, **changes):
        with tempfile.TemporaryDirectory() as folder:
            runner = SimpleNamespace(scratch=folder, live_compiled=OTHER)
            recipe = {"test": "t", "entries": {"tip": "s#e"}, "expect": {}, "prefix": "X",
                      **changes}
            content = json.dumps({"compiler": {"sourceDigest": PLAN}}).encode()
            self.manifest = hashlib.sha256(content).hexdigest()
            digests = {"source": "README.md", "manifestSha256": self.manifest,
                       "compilerDigest": PLAN, "k": 9} | (recorded or {})
            built = Path(folder) / "built"
            built.mkdir()
            (built / "manifest.json").write_bytes(content)
            (Path(folder) / "bls_midnight_2p9").write_text("srs")
            log = Path(folder) / "logs/live-docs-x.log"
            log.parent.mkdir()
            written = []
            tools = {**live["replay"], "STATE": Path(folder),
                     "write_json": lambda path, value: written.append(value)}
            with patch.dict(SCOPE, bundle=lambda *_: (built, digests), replay=tools,
                            program_record=lambda _: {"path": "p"},
                            finalized_height=lambda _: 7,
                            run_test=lambda _, names, *rest: self.names.update(names) or report,
                            observe=lambda _, after: seen if after == 7 else None):
                try:
                    live["repeat"](runner, "docs/x.json", recipe, ("http://n", "n"), folder,
                                   lambda: "0" * 40)
                except ReplayError as error:
                    return written, str(error)
                finally:
                    self.log = log.read_text() if log.is_file() else ""
            [copied] = Path(folder).glob("bundles-*/tip*")
            self.assertFalse(copied.is_symlink())  # The verifier refuses links.
            self.assertTrue((copied / "manifest.json").is_file())
            return written, None

    def test_a_record_names_the_compiler_and_the_manifest_of_its_bundle(self):
        run = {"transactionId": CALL}, observed(CALL)
        [written], error = self.attempt(*run)
        self.assertIsNone(error)
        self.assertEqual(written["artifacts"]["tip"]["compilerDigest"], PLAN)
        self.assertEqual(written["artifacts"]["tip"]["manifestSha256"], self.manifest)
        for field, held in (("compilerDigest", PLAN), ("manifestSha256", self.manifest)):
            with self.subTest(field=field):
                self.assertEqual(self.attempt(*run, recorded={field: OTHER}), (
                    [], f"the record names the {field} {OTHER} for tip, but its bundle has {held}"))

    def test_a_digest_or_a_manifest_that_is_missing_is_refused(self):
        with tempfile.TemporaryDirectory() as folder:
            manifest = Path(folder, "tip/manifest.json")
            manifest.parent.mkdir()
            manifest.write_text(json.dumps({"compiler": {"sourceDigest": PLAN}}))
            digests = {"compilerDigest": PLAN,
                       "manifestSha256": live["replay"]["digest_path"](manifest)}
            live["check_manifests"](Path(folder), {"tip": digests})
            for field in digests:
                kept = {name: digest for name, digest in digests.items() if name != field}
                with self.assertRaisesRegex(
                        ReplayError, f"^the record names no {field} for tip$"):
                    live["check_manifests"](Path(folder), {"tip": kept})
            manifest.unlink()
            with self.assertRaisesRegex(ReplayError, "^the bundle tip has no manifest to compare"):
                live["check_manifests"](Path(folder), {"tip": digests})

    def test_receipt_is_written_only_after_every_check(self):
        written, error = self.attempt({"transactionId": CALL}, observed(CALL))
        self.assertIsNone(error)
        self.assertEqual(written[0]["transactions"], observed(CALL)["transactions"])
        self.assertIn("For information only", written[0]["runtimeSources"]["note"])
        self.assertEqual(written[0]["program"], {"path": "p"})
        self.assertEqual(written[0]["sourceSha256"],
                         {"README.md": live["replay"]["digest_path"](ROOT / "README.md")})
        self.assertEqual(self.attempt({"transactionId": OTHER}, observed(CALL))[0], [])
        self.assertIn(f'"transactionId": "{CALL}"', self.log)

    def test_an_unrelated_assertion_and_an_explicit_false_are_refused(self):
        for name in ("nonexistent", "native_sets_finalize_on_funded_ledger"):
            with self.subTest(name=name), self.assertRaisesRegex(ReplayError, "no test asserts finalizedStateMatchesPreparation"):
                live["asserted"]({"test": name, "asserted": CLAIM})
        report = {"finalizedStateMatchesPreparation": False}
        for expect in ({}, dict.fromkeys(CLAIM, True)):
            with self.subTest(expect=expect):
                written, error = self.attempt(report, observed(CALL), test=MAP, asserted=CLAIM,
                                              expect=expect)
                self.assertEqual(written, [])
                self.assertIn("False", error)
                self.assertIs(report["finalizedStateMatchesPreparation"], False)

    def test_commented_assertion_and_disconnected_worker_are_refused(self):
        for name, path, call in (
                (MAP, "src/localnet.rs", 'ensure!(true, "finalized state differs from preparation");'),
                ("independent_processes_compose_on_localnet", "tests/native_composition.rs",
                 "run_local_composition(LocalCase::Independent);")):
            recipe = next(r for r in RECIPES.values() if r["test"] == name)
            with self.subTest(name=name), tempfile.TemporaryDirectory() as folder:
                source = Path(folder, "runtime", path)
                source.parent.mkdir(parents=True)
                source.write_text(f"#[test]\nfn {name}() {{\n    // {call}\n}}\n")
                if name != MAP:
                    owner = "runtime/tests/native_composition/owner.rs"
                    Path(folder, owner).parent.mkdir()
                    Path(folder, owner).write_bytes((ROOT / owner).read_bytes())
                    original = (ROOT / "runtime" / path).read_text()
                    source.write_text(original.replace(call, "// " + call))
                with patch.dict(SCOPE, ROOT=Path(folder)), self.assertRaisesRegex(ReplayError, "no test asserts (finalizedStateMatchesPreparation|wrongOwnerSlotRefused)"):
                    live["asserted"](recipe)

    def test_an_asserted_field_needs_its_message_in_the_test(self):
        message = "the swapped profile equals the selected profile"
        written, _ = self.attempt({"transactionId": CALL}, observed(CALL),
                                  test="checkpoint_bundle_binds_proof_key_and_finalized_call",
                                  asserted={"ownerChecked": message})
        self.assertEqual((written[0]["ownerChecked"], written[0]["asserted"]),
                         (True, {"ownerChecked": message}))
        written, error = self.attempt({"transactionId": CALL}, observed(CALL),
                                      asserted={"ownerChecked": "no test says this"})
        self.assertEqual(written, [])
        self.assertIn("no test asserts ownerChecked", error)

    def test_reported_fields_stay_at_the_top_and_cannot_replace_the_description(self):
        report = {"transactionId": CALL, "target": live["PROFILE"], "outputValue": 12}
        written, error = self.attempt(report, observed(CALL))
        self.assertIsNone(error)
        self.assertEqual(written[0]["outputValue"], 12)
        written, error = self.attempt({**report, "network": "preview"}, observed(CALL))
        self.assertEqual(written, [])
        self.assertIn("['network']", error)
        written, _ = self.attempt({**report, "network": "preview"}, observed(CALL), nest="report")
        self.assertEqual(written[0]["report"]["network"], "preview")


class RunInputs(unittest.TestCase):
    def test_live_run_refuses_profile_overrides_before_build(self):
        with patch.dict(os.environ, CARGO_PROFILE_TEST_OPT_LEVEL="0"), patch.dict(
                live["replay"], head_revision=lambda: self.fail("live run reached revision selection")):
            with self.assertRaisesRegex(ValueError, "CARGO_PROFILE_TEST_OPT_LEVEL"):
                live["run"](SimpleNamespace(draft=True), {})

    def test_live_run_refuses_lean_overrides_before_build(self):
        for name in ("LEAN_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN", "NOCTIUM_USE_LEAN_PATH"):
            with self.subTest(name=name), patch.dict(os.environ, {name: "1"}), patch.dict(
                    live["replay"], head_revision=lambda: self.fail("live run reached revision selection")):
                with self.assertRaisesRegex(ValueError, name):
                    live["run"](SimpleNamespace(draft=True), {})


    def test_current_checkout_rechecks_each_run_input(self):
        execution = receipts.live_execution
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()

            def put(name, value="initial"):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(value)
                return path
            for name in ("scripts/replay-live-receipts.py", "scripts/replay-native-220.py",
                         "scripts/live_operations.py", "scripts/live_execution.py", "scripts/development_chain.py",
                         "scripts/check-native-220.py", "scripts/compiler_identity.py", "scripts/zkir/published_tool.py",
                         "scripts/record_opens.c", "scripts/preview/package.json", "scripts/preview/package-lock.json",
                         "lean-toolchain", "midnight-releases.json", "runtime/Cargo.lock", "runtime/Cargo.toml",
                         "runtime/rust-toolchain.toml", ".lake/build/bin/noctium", "profile", "file", "import.lean",
                         "build/verified-params/bls_midnight_2p9", "build/verified-params/transaction",
                         "compiled", "tests/read.json", "tests/unread.json"):
                put(name)
            put("scripts/replay-native-220.py", "import midnight_targets")
            put("scripts/midnight_targets.py")
            put("scripts/localnet/observe-contracts.mjs", "import './child.mjs'")
            put("scripts/localnet/child.mjs", "import './grandchild.mjs'")
            put("scripts/localnet/grandchild.mjs")
            put("scripts/preview/node_modules/@polkadot/api/index.js")
            put("runtime/src/lib.rs", 'include_bytes!("../../compiled"); std::fs::read("../tests/read.json");')
            put("runtime/tests/other.rs", 'std::fs::read("../tests/unread.json");')
            binary = put("build/native-220/target/test")
            recipe = FRESH_RECIPE | {"expect": {}, "roles": []}
            artifact = FRESH["artifacts"]["op"] | {"k": 9}
            def identify(checkout, source):
                self.assertEqual((checkout, source), (root, "file"))
                return SimpleNamespace(digest=OTHER)

            replay = live["replay"] | {"PROFILE": "profile", "lean_closure": lambda _: [root / "import.lean"],
                                       "committed_compiler": identify}
            versions = {"node": "v1", "docker": "1/1"}
            scope = live | {"ROOT": root, "replay": replay, "CHAIN": dict(live["CHAIN"]),
                            "OBSERVER_PACKAGES": root / "scripts/preview", "given_inputs": lambda *_: {},
                            "bundle": lambda *_: (root, artifact), "docker": lambda *_: versions["docker"],
                            "program_record": lambda _: {"sha256": replay["digest_path"](binary)}}
            raw = put(RECEIPT, json.dumps(FRESH | {"program": scope["program_record"](recipe) | {"path": "test"}}))
            proof = "build/evidence-refresh/checked/" + execution.digest(RECEIPT)

            def accepted():
                return execution.current_authorization(root, RECEIPT, recipe, OTHER, BUILT) is not None
            with patch.dict(replay["digest_files"].__globals__, ROOT=root), \
                    patch.dict(os.environ, MIDNIGHT_PP=str(root / "build/verified-params")), \
                    patch.object(execution.runpy, "run_path", side_effect=lambda _: dict(scope)), \
                    patch.object(execution, "payload", return_value=execution_inputs(OTHER)["bundles"]["op"]), \
                    patch.object(subprocess, "check_output", side_effect=lambda cmd, **kw: versions.get(cmd[0], "1")):
                subject = execution.subject_for(RECEIPT, recipe, {"op": (root, artifact)},
                                                root / "build/verified-params", BUILT, scope, execution.SHARED_LEDGER)
                record = {"inputs": subject, "receipt": replay["digest_path"](raw)}
                put(proof, json.dumps({"recorded": record, "current": subject}))
                self.assertTrue(accepted())
                for name in ("compiled", "tests/read.json", "tests/unread.json", "scripts/replay-native-220.py",
                             "scripts/midnight_targets.py", "scripts/localnet/grandchild.mjs", "import.lean",
                             "scripts/preview/node_modules/@polkadot/api/index.js", "profile", ".lake/build/bin/noctium",
                             "build/verified-params/bls_midnight_2p9", "build/verified-params/transaction"):
                    with self.subTest(name=name):
                        previous = (root / name).read_text()
                        put(name, previous + "\n")
                        self.assertEqual(accepted(), name == "tests/unread.json")
                        put(name, previous)
                for mapping, key in ((versions, "node"), (versions, "docker"), (scope["CHAIN"], "NODE_IMAGE"),
                                     (scope["CHAIN"], "GENESIS"), (scope["CHAIN"], "SPEC_VERSION")):
                    with self.subTest(key=key), patch.dict(mapping, {key: STATE}):
                        self.assertFalse(accepted())
                self.assertTrue(accepted())

    def test_compiler_and_open_log_refuse_a_missing_read(self):
        inputs = live["live_inputs"]
        recipe = {"entries": {}}
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for check in (lambda: inputs.check_compiled(root, {"a": recipe}, {"omitted"}),
                          lambda: inputs.check_trace(root, recipe, {"omitted": OTHER}, root / "cache")):
                with self.assertRaisesRegex(ValueError, "unlisted live inputs.*omitted"):
                    check()

    def test_typed_witness_includes_the_shared_impact_module(self):
        inputs = live["live_inputs"]
        shared = "runtime/tests/guarded_witness/impact.rs"
        self.assertIn(shared, inputs.program_files(ROOT, "typed_witness_localnet"))
        self.assertNotIn(shared, inputs.program_files(ROOT, "--lib"))

    def test_only_deployment_audit_reads_the_wide_compiler(self):
        inputs = live["live_inputs"]
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            module = root / "Noctium/Verification/SourceEffects.lean"
            module.parent.mkdir(parents=True)
            module.write_text("before")
            for name in ("runtime/tests/deployment_audit.rs", "scripts/compiler_identity.py", "scripts/cargo_target.py",
                         *set(inputs.SOURCES) - {"Noctium"}):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).touch()

            def subject(program):
                paths = inputs.run_files(root, {"program": program, "entries": {}}, {})
                return receipts.live_execution.digest([(p, (root / p).read_text()) for p in sorted(paths)])

            audit, library = subject("deployment_audit"), subject("--lib")
            for source in (module, root / "scripts/cargo_target.py"):
                with self.subTest(source=source):
                    before = source.read_bytes()
                    source.write_text("after")
                    self.assertNotEqual(audit, subject("deployment_audit"))
                    self.assertEqual(library, subject("--lib"))
                    source.write_bytes(before)

    def test_compiled_and_read_files_follow_each_program(self):
        inputs = live["live_inputs"]
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "runtime/tests").mkdir(parents=True)
            (root / "tests").mkdir()
            (root / "runtime/tests/a.rs").write_text(
                'include_bytes!("../../compiled"); std::fs::read("../tests/read.json");')
            (root / "runtime/tests/b.rs").write_text('std::fs::read("../tests/unread.json");')
            for name in ("compiled", "tests/read.json", "tests/unread.json"):
                (root / name).write_text("before")
            recipe = {"program": "a", "entries": {}}

            def runtime():
                paths = inputs.run_files(root, recipe, {})
                return {name: (root / name).read_bytes() for name in paths}
            original = runtime()
            for name in ("compiled", "tests/read.json", "tests/unread.json"):
                with self.subTest(name=name):
                    (root / name).write_text("after")
                    self.assertEqual(original == runtime(), name == "tests/unread.json")
                    (root / name).write_text("before")


class Phases(unittest.TestCase):
    """`--prepare` builds without a node, and `--prepared` runs exactly what it built."""

    def start(self, folder, phase, runner=BUILT, revision="r", program="p", names=("a",),
              compiled="c"):
        steps, runner = [], SimpleNamespace(**vars(runner))
        tools = {**live["replay"], "STATE": Path(folder), "Inventory": lambda: None,
                 "Runner": lambda *_: steps.append("runner") or runner, "head_revision": lambda: revision,
                 "digest_files": lambda paths: [compiled, *map(str, paths)],
                 "own_cargo_target": lambda: steps.append("target")}
        options = SimpleNamespace(draft=True, prepare=phase == "prepare",
                                  prepared=phase == "prepared", port=1, cache="/c")

        def ledger(*_):
            steps.append("node")
            return nullcontext(("http://n", "n"))
        with patch.dict(SCOPE, replay=tools, clean_runtime=lambda: steps.append("clean"),
                        prepare=lambda *_: steps.append("build"),
                        compiled_in=lambda: {"a"}, disposable_ledger=ledger,
                        program_record=lambda _: {"sha256": program},
                        repeat=lambda used, name, *rest: steps.append(name)
                        or self.assertEqual(used.live_compiled, [compiled, str(ROOT / "a")])), \
                redirect_stdout(io.StringIO()):
            live["run"](options, {name: {} for name in names})
        return steps

    def test_the_node_starts_only_in_the_second_phase(self):
        with tempfile.TemporaryDirectory() as folder:
            self.assertEqual(self.start(folder, "prepare", names=("a", "b")), ["clean", "runner", "build"])
            self.assertEqual(self.start(folder, "prepared", names=("a", "b")),
                             ["target", "runner", "node", "b", "a"])
            self.assertEqual(self.start(folder, None), ["clean", "runner", "build", "node", "a"])

    def test_a_change_between_the_phases_is_refused(self):
        with tempfile.TemporaryDirectory() as folder:
            with self.assertRaisesRegex(ReplayError, "nothing is prepared"):
                self.start(folder, "prepared")
            self.start(folder, "prepare")
            for change, reason in (
                    ({"revision": "s"}, "revision"),
                    ({"runner": SimpleNamespace(compiler="other", runtime="runtime")}, "compiler"),
                    ({"compiled": "d"}, "compiledDigest"),
                    ({"program": "q"}, "another program replaced"),
                    ({"names": ("a", "b")}, r"did not build \['b'\]")):
                with self.subTest(change=reason), self.assertRaisesRegex(ReplayError, reason):
                    self.start(folder, "prepared", **change)

    def test_a_record_that_an_earlier_part_wrote_leaves_the_programs_current(self):
        with tempfile.TemporaryDirectory() as folder:
            self.start(folder, "prepare")
            read_again = SimpleNamespace(compiler="compiler", runtime="other")
            self.assertEqual(self.start(folder, "prepared", runner=read_again),
                             ["target", "runner", "node", "a"])


class Processes(unittest.TestCase):
    def run_test(self, script, **recipe):
        with tempfile.TemporaryDirectory() as folder:
            program = Path(folder, "test")
            program.write_text(f"#!{sys.executable}\n{script}\n")
            program.chmod(0o700)
            with patch.dict(live["replay"], programs_for=lambda *_: {"--lib": {"path": str(program)}},
                            exact_tests=lambda _, names: names, recording=lambda _: {}, opened_files=lambda _: {}):
                return live["run_test"]({"test": "t", "entries": {}, **recipe}, {"cache": "/c"}, folder,
                                        Path(folder) / "logs/t.log")

    def test_longer_or_missing_test_names_do_not_count(self):
        for names, extra in (("test t_extra ... ok", []), ("", []),
                             ("test t ... ok\ntest u_extra ... ok", ["u"])):
            log = f'{names}\n{{"a":1}}\ntest result: ok. {1 + len(extra)} passed'
            with self.subTest(names=names), self.assertRaisesRegex(ReplayError, "t failed; see "):
                self.run_test(f"print({log!r})", **{"with": extra})

    def test_only_one_passing_test_with_a_report_counts(self):
        report, passed = "print('{\"a\": 1}')", "print('test t ... ok');print('test result: ok. 1 passed')"
        self.assertEqual(self.run_test(f"{report};{passed}"), {"a": 1})
        self.assertEqual(self.run_test(f"{report};{report};{passed}"),
                         {"steps": [{"a": 1}, {"a": 1}]})
        for script, message in ((f"{report};print('test result: ok. 0 passed')", "t failed"),
                                (f"{report};{passed};raise SystemExit(1)", "t failed"),
                                (passed, "no report")):
            with self.assertRaisesRegex(ReplayError, message):
                self.run_test(script)

    def test_funded_child_only_receives_declared_settings(self):
        script = """import json, os
print(json.dumps({k: os.getenv(k) for k in ("NOCTIUM_X", "RAYON_NUM_THREADS", "NOCTIUM_RECIPE")}))
print("test t ... ok")
print("test result: ok. 1 passed")"""
        with patch.dict(os.environ, NOCTIUM_X="stray", RAYON_NUM_THREADS="8"):
            self.assertEqual(self.run_test(script, env={"NOCTIUM_RECIPE": "{cache}"}),
                             {"NOCTIUM_X": None, "RAYON_NUM_THREADS": None, "NOCTIUM_RECIPE": "/c"})

    def test_a_test_makes_its_keys_from_the_given_parameters(self):
        script = ("import json, os;print(json.dumps({'found': os.environ['MIDNIGHT_PP']}));"
                  "print('test t ... ok');print('test result: ok. 1 passed')")
        self.assertEqual(self.run_test(script), {"found": "/c"})

    def test_every_test_named_with_the_funded_one_must_pass(self):
        with patch.dict(live["replay"], programs_for=lambda *_: {"--lib": {"path": "x"}},
                        exact_tests=lambda _, names: names):
            for recipe, words in (({}, ["--exact", "--ignored"]),
                                  ({"with": ["u"]}, ["u", "--exact", "--include-ignored"])):
                self.assertEqual(live["test_command"]({"test": "t", **recipe})[1:-2],
                                 ["t", *words])
        both = "print('test t ... ok');print('test u ... ok');print('{\"a\": 1}');print('test result: ok. %d passed')"
        self.assertEqual(self.run_test(both % 2, **{"with": ["u"]}), {"a": 1})
        with self.assertRaisesRegex(ReplayError, "t failed"):
            self.run_test(both % 1, **{"with": ["u"]})

    def test_a_comparison_replaces_the_report_or_refuses_the_run(self):
        with tempfile.TemporaryDirectory() as folder:
            script = Path(folder) / "compare.mjs"
            script.write_text("if (process.argv[2] !== 'run.log') throw Error('differs');"
                              "console.log('{\"same\": true}')")
            recipe = {"compare": [str(script), "{log}"]}
            self.assertEqual(live["compared"](recipe, {"log": "run.log"}), {"same": True})
            with self.assertRaisesRegex(ReplayError, "differs"):
                live["compared"](recipe, {"log": "other.log"})
        seen = []
        with patch.dict(SCOPE, compared=lambda recipe, names: seen.append(names["log"]) or {
                "transactionId": OTHER}):
            written, error = Runs.attempt(SimpleNamespace(names={}, assertFalse=self.assertFalse,
                                                          assertTrue=self.assertTrue),
                                          {"transactionId": CALL}, observed(CALL), compare=["x"])
        self.assertEqual(written, [])
        self.assertIn(OTHER, error)  # The node check reads the summary, not the raw report.
        self.assertTrue(seen[0].endswith("live-docs-x.log"))

    def test_one_failed_run_does_not_stop_the_others(self):
        def repeat(_, name, *rest):
            seen.append(name)
            if name == "a":
                raise ReplayError("broken")
        seen = []
        tools = {**live["replay"], "head_revision": lambda: "0" * 40, "Inventory": lambda: None,
                 "Runner": lambda *_: BUILT}
        options = SimpleNamespace(draft=True, prepare=False, prepared=False, port=1, cache="/c")
        with patch.dict(SCOPE, replay=tools, prepare=lambda *_: None, repeat=repeat,
                        clean_runtime=lambda: None, compiled_in=set,
                        disposable_ledger=lambda *_: nullcontext(("http://n", "n"))), \
                redirect_stdout(io.StringIO()):
            self.assertEqual(live["run"](options, {"a": {}, "b": {}}), ["a"])
        self.assertEqual(seen, ["a", "b"])

    def test_a_receipt_that_a_program_compiles_in_is_recorded_last(self):
        tools = {**live["replay"], "head_revision": lambda: "0" * 40, "Inventory": lambda: None,
                 "Runner": lambda *_: BUILT}
        options = SimpleNamespace(draft=True, prepare=False, prepared=False, port=1, cache="/c")
        seen = []
        with patch.dict(SCOPE, replay=tools, prepare=lambda *_: None, clean_runtime=lambda: None,
                        repeat=lambda _, name, *rest: seen.append(name),
                        compiled_in=lambda: {KEY_RECEIPT},
                        disposable_ledger=lambda *_: nullcontext(("http://n", "n"))), \
                redirect_stdout(io.StringIO()):
            live["run"](options, {"a": {}, KEY_RECEIPT: {}, "b": {}})
        self.assertEqual(seen, ["a", "b", KEY_RECEIPT])

    def compiled_in(self, folder, files):
        """Compile these runtime files as Cargo does, and return the files that were found."""
        runtime = Path(folder).resolve() / "runtime"
        for name, text in files.items():
            path = runtime / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        out = Path(folder) / "target/debug/build/noctium-runtime/1/out"
        out.mkdir(parents=True)
        for name in ("src/lib.rs", "tests/used.rs"):
            subprocess.run([live["replay"]["real_tool"]("rustc"), "--emit=dep-info", "--out-dir",
                            str(out), "--crate-type=lib", name], cwd=runtime, check=True,
                           env={**os.environ, "CARGO_MANIFEST_DIR": str(runtime)})
        with patch.dict(SCOPE, ROOT=runtime.parent), \
                patch.dict(os.environ, CARGO_TARGET_DIR=f"{folder}/target"):
            return live["compiled_in"]()

    def test_the_compiler_names_the_included_files_in_every_form(self):
        with tempfile.TemporaryDirectory() as folder:
            found = self.compiled_in(folder, {
                "a.json": "", "a b.json": "", "../c.json": "", "../d.json": "", "e.json": "",
                "src/lib.rs": 'const A: &str = include_str!(\n    "../a.json",\n);\n'
                              'const B: &str = include_str![r"../a b.json"];\n',
                "tests/used.rs": 'mod common;\nconst C: &str = include_str!(concat!(\n'
                                 'env!("CARGO_MANIFEST_DIR"), "/../c.json"));\n',
                "tests/common/mod.rs": 'const D: &[u8] = include_bytes!("../../../d.json");\n',
                "tests/other.rs": 'const E: &str = include_str!("../e.json");\n'})
        self.assertEqual({name for name in found if name.endswith(".json")},
                         {"runtime/a.json", "runtime/a b.json", "c.json", "d.json"})

    def test_a_build_without_a_list_of_its_files_is_refused(self):
        with tempfile.TemporaryDirectory() as folder, \
                patch.dict(os.environ, CARGO_TARGET_DIR=folder), \
                self.assertRaisesRegex(ReplayError, "no list of the compiled files"):
            live["compiled_in"]()

    def test_a_compiled_in_receipt_must_be_committed_before_the_build(self):
        def committed(records):
            asked.append(set(records))
            return "a"
        asked = []
        tools = {**live["replay"], "Inventory": lambda: None, "Runner": lambda *_: BUILT,
                 "committed_revision": committed, "write_json": lambda *_: None}
        with patch.dict(SCOPE, replay=tools, clean_runtime=lambda: None, prepare=lambda *_: None,
                        compiled_in=lambda: {KEY_RECEIPT, "runtime/src/lib.rs"}), patch.object(
                            live["live_inputs"], "check_compiled"):
            live["run"](SimpleNamespace(draft=False, prepare=True, prepared=False), {})
        self.assertEqual(asked, [set(RECIPES), set(RECIPES) - {KEY_RECEIPT}])

    def test_only_a_draft_may_run_with_local_changes(self):
        def committed(records):
            self.assertEqual(set(records), set(RECIPES))
            raise ReplayError("commit first")
        tools = {**live["replay"], "head_revision": lambda: "0" * 40, "Inventory": lambda: None,
                 "Runner": lambda *_: BUILT, "committed_revision": committed,
                 "write_json": lambda *_: None}
        with patch.dict(SCOPE, replay=tools, clean_runtime=lambda: None,
                        prepare=lambda *_: None, compiled_in=set):
            options = SimpleNamespace(draft=True, prepare=True, prepared=False)
            self.assertEqual(live["run"](options, {}), [])
            options.draft = False
            with self.assertRaisesRegex(ReplayError, "commit first"):
                live["run"](options, {})

    def test_programs_are_built_again_from_one_unchanged_checkout(self):
        def committed(_):
            steps.append("revision")
            return revisions.pop()
        steps = []
        tools = {**live["replay"], "Inventory": lambda: None, "Runner": lambda *_: BUILT,
                 "committed_revision": committed, "write_json": lambda *_: None}
        options = SimpleNamespace(draft=False, prepare=True, prepared=False)
        with patch.dict(SCOPE, replay=tools, clean_runtime=lambda: steps.append("clean"),
                        prepare=lambda *_: steps.append("build"), compiled_in=set):
            revisions = ["a", "a"]
            live["run"](options, {})
            self.assertEqual(steps, ["revision", "clean", "build", "revision"])
            revisions = ["b", "a"]
            with self.assertRaisesRegex(ReplayError, "changed after the programs were built"):
                live["run"](options, {})

    def record(self, checkout, moment):
        """Run one recipe in a real repository whose source changes at the given moment."""
        def edit(now):
            if now == moment:
                (checkout / "source").write_text("edited")

        def git(*words):
            subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *words],
                           cwd=checkout, check=True, capture_output=True)
        (checkout / "source").write_text("committed")
        git("init", "-q")
        git("add", "source")
        git("commit", "-q", "-m", "source")
        (checkout / "scratch/logs").mkdir(parents=True)
        (checkout / ".git/info/exclude").write_text("scratch\n")
        written = []
        tools = {**live["replay"], "STATE": checkout / "scratch", "Inventory": lambda: None,
                 "Runner": lambda _, scratch: SimpleNamespace(scratch=scratch, runtime=OTHER),
                 "digest_path": lambda path: OTHER, "write_json": lambda path, value: written.append(path.name)}
        recipe = {"test": "t", "entries": {}, "expect": {}, "prefix": "X", "indexer": True}
        options = SimpleNamespace(draft=False, prepare=False, prepared=False, port=1,
                                  cache=checkout / "scratch")
        with patch.dict(tools["committed_revision"].__globals__, ROOT=checkout), \
                patch.dict(SCOPE, replay=tools, clean_runtime=lambda: None,
                           prepare=lambda *_: None, compiled_in=set, finalized_height=lambda _: 7,
                           program_record=lambda _: {"path": "p"},
                           disposable_ledger=lambda *_: nullcontext(("http://n:1", "n")),
                           run_test=lambda *_: edit("test") or {"transactionId": CALL},
                           check_indexer=lambda *_: edit("indexer"),
                           observe=lambda *_: observed(CALL)), \
                patch.dict(live["live_execution"], subject_for=lambda *_: {"fresh": True}), \
                redirect_stdout(io.StringIO()) as printed:
            failed = live["run"](options, {"a": recipe})
        return failed, written.count("a"), printed.getvalue()

    def test_a_source_edited_after_the_build_refuses_the_receipt(self):
        for moment, count in ((None, 1), ("test", 0), ("indexer", 0)):
            with self.subTest(moment=moment), tempfile.TemporaryDirectory() as folder:
                failed, written, printed = self.record(Path(folder), moment)
                self.assertEqual((failed, written), ([] if count else ["a"], count))
                self.assertEqual("local changes" in printed, not count)

    def fresh(self, root, subjects, record=True):
        """Record one receipt with these execution inputs before and after the run."""
        def repeat(*_):
            if not record:
                raise ReplayError("refused")
            (root / RECEIPT).write_text(json.dumps({**FRESH, "program": {"path": "test", "sha256": self.binary}}))
        tools = {**live["replay"], "STATE": root / "scratch", "committed_revision": lambda _: "0" * 40,
                 "Inventory": lambda: None, "Runner": lambda *_: SimpleNamespace(runtime=OTHER)}
        options = SimpleNamespace(draft=False, prepare=False, prepared=False, port=1, cache="/c")
        subjects = iter(subjects)
        with patch.dict(SCOPE, replay=tools, ROOT=root, prepare=lambda *_: None, clean_runtime=lambda: None,
                        compiled_in=set, bundle=lambda *_: None, repeat=repeat,
                        disposable_ledger=lambda *_: nullcontext(("http://n", "n"))), \
                patch.dict(live["live_execution"], subject_for=lambda *inputs: next(subjects)
                           if inputs[-1] == live["live_execution"]["SHARED_LEDGER"] else None), \
                redirect_stdout(io.StringIO()) as printed:
            return live["run"](options, {RECEIPT: FRESH_RECIPE}), printed.getvalue()

    def accepted(self, root, runtime=OTHER):
        with patch.dict(receipts.LIVE_RECIPES, {RECEIPT: FRESH_RECIPE}), \
                patch.object(receipts, "compiler_digest", return_value=OTHER), \
                patch.object(receipts.live_execution, "checkout_subject",
                             return_value=execution_inputs(self.binary) | {"runtimeInputs": runtime}):
            return receipts.holds(receipts.check_execution(
                root, RECEIPT, {"state": "identical", "live": True}, runner=BUILT))

    def test_a_fresh_run_gives_the_line_of_the_step_and_an_accepted_authorization(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            program = root / "build/native-220/target/test"
            program.parent.mkdir(parents=True)
            program.write_bytes(b"program")
            self.binary = hashlib.sha256(b"program").hexdigest()
            inputs = execution_inputs(self.binary)
            step = (ROOT / "scripts/evidence-steps.sh").read_text().split("  R9b)\n")[1].split(";;")[0]
            pattern = re.search(r'grep (-\w+) "([^"]*)" "\$work/live"', step)
            self.assertFalse(self.accepted(root))
            failed, printed = self.fresh(root, [inputs, inputs])
            self.assertEqual(failed, [])
            found = subprocess.run(["grep", pattern[1], pattern[2].replace("$path", RECEIPT)],
                                   input=printed, text=True, capture_output=True)
            self.assertEqual(found.returncode, 0, printed)
            self.assertTrue(self.accepted(root))
            self.assertFalse(self.accepted(root, "e" * 64))

            for subjects, record, reason in (
                    ([inputs, inputs | {"runtimeBinary": "e" * 64}], True, "inputs changed during the run"),
                    ([inputs], False, "refused"), ([None], True, "are not known")):
                with self.subTest(reason=reason):
                    self.fresh(root, [inputs, inputs])
                    failed, printed = self.fresh(root, subjects, record)
                    self.assertEqual(failed, [RECEIPT])
                    self.assertIn(reason, printed)
                    self.assertNotIn(f"recorded {RECEIPT}", printed)
                    self.assertFalse(self.accepted(root))

    def test_a_run_on_the_shared_ledger_never_counts_as_a_run_on_its_own(self):
        states = live["live_execution"]
        replay = {"committed_compiler": lambda _: SimpleNamespace(digest=OTHER), "PROFILE": "profile",
                  "digest_files": lambda paths: OTHER, "digest_path": lambda path: OTHER}
        scope = {"replay": replay, "ROOT": ROOT, "CHAIN": live["CHAIN"], "PROFILE": live["PROFILE"],
                 "BUILD_OPTIONS": live["BUILD_OPTIONS"], "given_inputs": lambda *_: {},
                 "program_record": lambda _: {"sha256": OTHER}}
        recipe = {"test": "t", "entries": {}, "expect": {}, "rows": {}, "roles": {}}
        subject = states["subject_for"]
        with patch.dict(subject.__globals__, tool_inputs=lambda *_: OTHER):
            own, shared = (subject("a", recipe, {}, "/c", BUILT, scope, states[ledger])
                           for ledger in ("FRESH_LEDGER", "SHARED_LEDGER"))
        self.assertEqual({key for key in own if own[key] != shared[key]}, {"initialState"})

    def test_a_client_run_starts_the_built_program(self):
        with tempfile.TemporaryDirectory() as folder, \
                patch.dict(os.environ, CARGO_TARGET_DIR="/own"):
            names = {"node": "n", "bundle.tip": "b", "pin.tip": "p", "cache": "c", "journal": "j"}
            command = live["client_command"]({"client": {}, "entries": {"tip": "s#e"}}, names,
                                             folder)
        self.assertEqual(command[0], "/own/debug/examples/native_client")
        self.assertEqual(len(command), 2)

    def test_the_runtime_is_cleaned_in_this_checkouts_own_target(self):
        def cargo(command, **options):
            seen.append((command, os.environ["CARGO_TARGET_DIR"], options["cwd"]))
            return SimpleNamespace(returncode=code, stderr="no lock file")
        seen, code = [], 0
        tools = {**live["replay"], "real_tool": lambda name: name}
        with patch.dict(os.environ, CARGO_TARGET_DIR="/shared"), \
                patch.dict(SCOPE, replay=tools), \
                patch.object(live["subprocess"], "run", cargo):
            live["clean_runtime"]()
            code = 101
            with self.assertRaisesRegex(ReplayError, "no lock file"):
                live["clean_runtime"]()
        command, target, folder = seen[0]
        self.assertEqual((command[2], command[-2:]), ("clean", ["--package", "noctium-runtime"]))
        self.assertEqual((target, folder), (str(live["replay"]["STATE"] / "target"), ROOT))

    def test_a_receipt_names_the_program_that_ran(self):
        with tempfile.TemporaryDirectory() as folder:
            target = Path(folder)
            for name in ("debug/examples/native_client", "debug/lib"):
                (target / name).parent.mkdir(parents=True, exist_ok=True)
                (target / name).write_text(name)
            with patch.dict(os.environ, CARGO_TARGET_DIR=folder), \
                    patch.dict(SCOPE, test_command=lambda _: [f"{folder}/debug/lib", "t"]):
                for recipe, name in (({}, "debug/lib"),
                                     ({"client": {}}, "debug/examples/native_client")):
                    self.assertEqual(live["program_record"](recipe), {
                        "targetDirectory": os.path.relpath(target, ROOT), "path": name,
                        "sha256": live["replay"]["sha256"](name.encode())})

    def test_recipes_are_chosen_by_exact_name(self):
        known = {"docs/x-receipt.json": 1, "docs/y-x-receipt.json": 2}
        choose = live["choose"]
        self.assertEqual(choose(known, ["x-receipt"]), {"docs/x-receipt.json": 1})
        self.assertEqual(choose(known, ["docs/y-x-receipt.json"]), {"docs/y-x-receipt.json": 2})
        with self.assertRaisesRegex(ReplayError, "z-receipt"):
            choose(known, ["x-receipt", "z-receipt"])


class Workers(unittest.TestCase):
    def test_docker_budget_and_port_pairs(self):
        workers = live["ledger_workers"]
        self.assertEqual([workers.capacity(n << 30) for n in (2, 7, 9, 12)], [1, 2, 3, 4])
        graph = json.loads((ROOT / "scripts/evidence-graph.json").read_bytes())
        ports = workers.ports_for(4, graph)
        self.assertEqual(len({p + i for p in ports for i in (0, 1)}), 8)
        for port in (ports[-1], ports[-1] + 1):
            with self.assertRaisesRegex(ValueError, "overlaps"):
                workers.ports_for(4, {"step": {"port": port}})
        for count in (0, 5):
            with self.assertRaisesRegex(ValueError, "one to four live workers"):
                workers.ports_for(count, graph)

    def test_ledger_group_holds_both_slots_and_all_ports(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            helper = root / "ledger.py"
            helper.write_text("""import os
from pathlib import Path
DIRECTORY = Path(__file__).parent
SLOTS = 2
def hold_port():
    return (DIRECTORY / os.environ["LEDGER_PORT"]).open("x")
def acquire():
    return (DIRECTORY / f"slot-{len(list(DIRECTORY.glob('slot-*')))}").open("x")
""")
            with live["ledger_workers"].reserve(helper, [2, 4, 6, 8]):
                self.assertEqual(len(list(root.glob("slot-*"))), 2)
                self.assertEqual({int(p.name) for p in root.glob("[0-9]*")}, set(range(2, 10)))

    def test_helper_precedes_indexer_on_same_worker(self):
        ref = live["live_inputs"].INDEXER_REFERENCE
        indexer, = [n for n in RECIPES if RECIPES[n].get("indexer")]
        for workers in range(1, 5):
            names, groups = live["assignments"](RECIPES, set(), range(workers))
            self.assertEqual(sorted(n for group in groups for n in group), sorted(RECIPES))
            group, = [g for g in groups if ref in g]
            self.assertIn(indexer, group)
            self.assertLess(group.index(ref), group.index(indexer))

    def test_wrong_chain_crossed_port_and_dead_node(self):
        for port, running, genesis, reason in (("5", "true", OTHER, "genesis"),
                                                ("6", "true", live["GENESIS"], "relay"),
                                                ("5", "false", live["GENESIS"], "dead")):
            def docker(action, *_):
                return running if action == "inspect" else f"127.0.0.1:{port}"
            with patch.dict(SCOPE, docker=docker, rpc=lambda *_: "0x" + genesis), self.assertRaisesRegex(
                    ReplayError, reason):
                live["verify_ledger"](("http://127.0.0.1:5", "a"), 5, False)

    def test_duplicate_and_missing_assignment_before_start(self):
        for groups in ([["a"], ["a"]], [["a"], []]):
            with patch.dict(SCOPE, assignments=lambda *_: (["a", "b"], groups)), patch.dict(
                    live["replay"], recorder=lambda: None), self.assertRaisesRegex(ReplayError, "duplicate or missing"):
                live["run_workers"](None, {"a": {}, "b": {}}, None, None, set(), [5, 7])

    def test_failed_node_replaced_and_results_ordered(self):
        import threading
        started, seen = [], {}
        finished = threading.Event()

        def ledger(port, _):
            started.append(port)
            return nullcontext((port, len(started)))

        def record(local, name, recipe, node, *_):
            seen[name] = (node, local.scratch)
            if name == "b":
                finished.set()
            if name == "a":
                self.assertTrue(finished.wait(5))
                raise ConnectionError("node died")

        with tempfile.TemporaryDirectory() as folder, redirect_stdout(io.StringIO()) as output, patch.dict(
                SCOPE, disposable_ledger=ledger, verify_ledger=lambda *_: None, record_shared=record,
                checked_file=lambda n: Path(folder) / n), patch.dict(live["replay"], recorder=lambda: None):
            runner = SimpleNamespace(scratch=Path(folder), shim_environment=lambda: {})
            result = live["run_workers"](runner, dict.fromkeys("dcba", {}), None, lambda: None, set(), [5, 7])
            self.assertEqual(result, ["a"])
            self.assertEqual(output.getvalue().splitlines(),
                             ["FAILED a: node died", "recorded b", "recorded c", "recorded d"])
            self.assertNotEqual(seen["a"][0], seen["c"][0])
            self.assertNotEqual(seen["a"][1], seen["b"][1])
            self.assertEqual(list(Path(folder).iterdir()), [])


class Ledger(unittest.TestCase):
    def containers(self, indexer, fail=None):
        """Record the docker commands of one ledger, with an optional failing start."""
        def docker(*words):
            if fail and any(str(word).endswith(fail) for word in words):
                raise ReplayError("no start")
            made.append(words)
        made, removed = [], []
        with patch.dict(SCOPE, docker=docker, wait_for_ledger=lambda _: None), patch.object(
                SCOPE["subprocess"], "run", lambda words, **_: removed.append(words[1:])):
            try:
                with live["disposable_ledger"](5, indexer) as (endpoint, name):
                    self.assertEqual(endpoint, "http://127.0.0.1:5")
                    self.assertTrue(name.startswith("noctium-rows-"))
                    raise KeyboardInterrupt
            except (KeyboardInterrupt, ReplayError):
                pass
        return made, removed

    def test_a_node_of_another_chain_is_refused_at_once(self):
        def wait(genesis):
            answers = {"chain_getBlockHash": genesis, "chain_getFinalizedHead": "0x1",
                       "chain_getHeader": {"number": "0x3"}}
            with patch.dict(SCOPE, rpc=lambda _, method, *__: answers[method]), patch.object(
                    SCOPE["time"], "sleep", lambda _: self.fail("waited for another chain")):
                live["wait_for_ledger"]("http://n")

        wait("0x" + live["GENESIS"])
        with self.assertRaises(ReplayError) as refused:
            wait("0x" + OTHER)
        self.assertEqual(str(refused.exception), "the node has another genesis")

    def test_everything_that_started_is_removed_in_reverse(self):
        for indexer, fail, count in ((False, None, 3), (True, None, 4), (True, "-relay", 3)):
            made, removed = self.containers(indexer, fail)
            name = made[0][-1]
            started = [w[w.index("--name") + 1] for w in made if "--name" in w]
            if fail:
                started.append(name + fail)
            expected = [["rm", "-f", "-v", item] for item in reversed(started)]
            self.assertEqual(removed, [*expected, ["network", "rm", name]])
            self.assertEqual(len(removed), count)

    def test_only_loopback_ports_are_published(self):
        ports = [word for word in live["relay_options"]("n", 5, True) if word.count(":") == 2
                 and word[-1].isdigit()]
        self.assertEqual(ports, ["127.0.0.1:5:9944", "127.0.0.1:6:8088"])
        self.assertNotIn("-p", live["node_options"]("n"))
        self.assertNotIn("-p", live["indexer_options"]("n"))

    def test_a_failed_container_start_does_not_print_the_indexer_secret(self):
        options = live["indexer_options"]("n")
        [secret] = [word for word in options if "SECRET=" in word]
        failures = {"no image": subprocess.CalledProcessError(1, options, stderr="no image\n"),
                    "no answer in 60 seconds": subprocess.TimeoutExpired(options, 60)}
        for reason, failure in failures.items():
            with self.subTest(reason), patch.object(
                    SCOPE["subprocess"], "run", side_effect=failure):
                with self.assertRaises(ReplayError) as refused:
                    live["docker"]("run", "-d", *options)
                self.assertEqual(str(refused.exception), f"docker run failed: {reason}")
                self.assertIsNone(refused.exception.__context__)
                self.assertNotIn(secret, str(refused.exception))

    def test_indexed_events_wait_for_an_answer_without_errors(self):
        event = {"id": 1}
        answers = [{"errors": ["late"], "data": {"contractEvents": [{"id": 0}]}},
                   {"data": {"contractEvents": []}}, {"data": {"contractEvents": [event]}}]
        call = {"contractAddress": STATE, "transactionId": CALL, "height": 9}
        with patch.object(SCOPE["urllib"].request, "urlopen",
                          lambda *_, **__: io.BytesIO(json.dumps(answers.pop(0)).encode())), \
                patch.object(SCOPE["time"], "sleep", lambda _: None):
            self.assertEqual(live["indexed_events"]("http://n", call), [event])
        self.assertEqual(answers, [])

    def test_a_failed_indexer_check_refuses_the_receipt(self):
        def check(code):
            value = {"receipts": {"active": {"height": 1}, "inactive": {"height": 2}}}
            done = SimpleNamespace(returncode=code, stderr="no", stdout='{"rejected": ["x"]}')
            with tempfile.TemporaryDirectory() as folder, patch.dict(
                    SCOPE, indexed_events=lambda _, call: [call["height"]]), patch.object(
                    SCOPE["subprocess"], "run", lambda *_, **__: done):
                live["check_indexer"](value, "n", 5, folder)
            return value
        value = check(0)
        self.assertEqual(value["indexerEvents"], {"active": [1], "inactive": [2]})
        self.assertEqual(value["indexerRejected"], ["x"])
        with self.assertRaisesRegex(ReplayError, "indexer check failed"):
            check(1)


class Recipes(unittest.TestCase):
    def test_every_recipe_names_only_unambiguous_entries_of_known_rows(self):
        for name, recipe in RECIPES.items():
            with self.subTest(name=name):
                self.assertIsInstance(recipe["rows"], dict)
                names = [entry.rsplit(".", 1)[-1] for entry in recipe["entries"].values()]
                live["check_rows"](recipe, [{"event": "ContractCall", "outcome": "TxApplied",
                                             "entryPoints": names}])

    def test_each_live_selector_names_one_source_in_its_program(self):
        locations = live["replay"]["test_locations"]()
        for path, recipe in RECIPES.items():
            if "client" in recipe:
                continue
            for name in [recipe["test"], *recipe.get("with", [])]:
                with self.subTest(path=path, name=name):
                    matches = [t for t, _, _ in locations[name] if t == recipe.get("program", "--lib")]
                    self.assertEqual(len(matches), 1)

    def test_all_claims_are_in_their_own_tests(self):
        for name, recipe in RECIPES.items():
            with self.subTest(name=name):
                self.assertEqual(live["asserted"](recipe).get("asserted", {}), recipe.get("asserted", {}))


    def test_recipes_name_existing_tests_and_sources(self):
        sources = "\n".join(p.read_text() for folder in ("src", "tests")
                            for p in (ROOT / "runtime" / folder).rglob("*.rs"))
        table = json.loads((ROOT / "docs/compatibility/native-220.json").read_bytes())
        cited = {name for row in table["rows"] for name in row["evidence"]}
        features = (ROOT / "docs/compatibility/compact-feature-matrix.json").read_text()
        pages = "\n".join(p.read_text() for p in (ROOT / "docs/development").glob("*.md"))
        for name, recipe in RECIPES.items():
            self.assertTrue(name in cited or f"]({Path(name).name})" in pages
                            or f'"{name}"' in features, name)
            known = "client" in recipe or f"fn {recipe['test'].split('::')[-1]}(" in sources
            self.assertTrue(known, name)
            self.assertTrue("client" in recipe or recipe["expect"], name)
            self.assertEqual([text for text in recipe.get("asserted", {}).values()
                              if text not in sources], [], name)
            for reference in recipe["entries"].values():
                source, entry = reference.split("#")
                text = (ROOT / source).read_text()
                called = entry.split(".")[-1]
                self.assertRegex(text, rf"entry «?{called}\b|name := \"{called}\"", name)
            settings = json.dumps([recipe.get("env", {}), recipe.get("prefix")])
            for label in recipe["entries"]:
                self.assertTrue("client" in recipe or "prefix" in recipe
                                or f"{{pin.{label}}}" in settings or "{pins}" in settings,
                                (name, label))


class LocalReceipts(unittest.TestCase):
    LOG = ("     Running tests/one.rs (t/one-1)\ntest a ... ok\ntest result: ok. 1 passed\n"
           "Executed 3 tests, with 0 failures (0 unexpected) in 0.2 seconds\n"
           "     Running Swift page tests (/t/two)\n")

    def check(self, log, ok=True):
        """Run a script check that left this log."""
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "log").write_text(log)
            runner = SimpleNamespace(script=lambda _: "key", inventory=SimpleNamespace(
                recipes={"scripts": {"c": {}}}))
            replay = {**live["replay"], "load_step": lambda _: {"ok": ok, "log": "log"}, "ReplayError": ReplayError}
            with patch.dict(local["main"].__globals__, STATE=Path(folder), ROOT=Path("/r")):
                return local["run_check"](replay, runner, "c")

    def test_a_script_names_every_program_that_it_started(self):
        self.assertEqual(self.check(self.LOG), [Path("/r/t/one-1"), Path("/t/two")])

    def test_a_failed_check_or_an_unnamed_program_is_refused(self):
        result = "test result: ok. 1 passed\n"
        swift = "     Running Swift page tests (/t/two)\n"
        for log, ok in ((self.LOG, False), (result, True), (result + swift, True)):
            with self.subTest(log=log), self.assertRaisesRegex(ReplayError, "c failed"):
                self.check(log, ok)

    def test_script_needs_each_program_result(self):
        for log in ("", "Running 0 tests", self.LOG.replace("1 passed", "0 passed"),
                    self.LOG.replace("test a ... ok", ""), self.LOG.replace("3 tests", "0 tests"),
                    self.LOG.replace("0 failures", "1 failure"), "     Running Swift page tests (/t/two)\n"):
            with self.subTest(log=log), self.assertRaisesRegex(ReplayError, "c failed"):
                self.check(log)

    def test_both_language_checks_must_finish(self):
        programs = live["replay"]["receipt_programs"]
        markers = ["Compact language version checks passed", "Source API requirement checks passed"]
        for log in ("", *markers):
            self.assertIsNone(programs("transitive_language_version", log))
        self.assertEqual(programs("transitive_language_version", "\n".join(markers)), [])

    def test_row_rechecks_the_receipt_script_log(self):
        replay = live["replay"]
        runner = SimpleNamespace(inventory=SimpleNamespace(
            recipes={"scripts": {"c": {}}, "receiptChecks": {"r": "c"}}), script=lambda _: "key")
        row = replay["RowReplay"](runner)
        with tempfile.TemporaryDirectory() as folder, patch.dict(
                row.named_check.__globals__, STATE=Path(folder), load_step=lambda _: {"ok": True, "log": "log"}):
            for log in ("", self.LOG):
                (Path(folder) / "log").write_text(log)
                self.assertEqual(row.named_check("c", set()), (["key"], bool(log)))

    def test_a_named_test_must_itself_pass(self):
        for outcomes, good in (({"m::c": "ok"}, True), ({"m::c": "FAILED"}, False),
                               ({"m::c_other": "ok"}, False)):
            step = {"ok": True, "target": "file", "log": "log", "tests": outcomes}
            runner = SimpleNamespace(named_test=lambda _, step=step: ([], step),
                                     inventory=SimpleNamespace(recipes={"scripts": {}}))
            replay = {"ReplayError": ReplayError, "BUILD_OPTIONS": [],
                      "programs_for": lambda *_: {"file": {"path": "/t/file"}}}
            with self.subTest(outcomes=outcomes):
                if good:
                    self.assertEqual(local["run_check"](replay, runner, "c"), [Path("/t/file")])
                else:
                    with self.assertRaisesRegex(ReplayError, "c failed"):
                        local["run_check"](replay, runner, "c")

    def test_event_rollback_names_the_in_memory_comparison(self):
        with patch.dict(local["receipt"].__globals__, run_check=lambda *_: [],
                        compact_record=lambda *_: {"version": "v"}):
            def receipt(check):
                return local["receipt"]({"digest_path": lambda path: path.name}, None,
                                        {"scope": "s", "files": []}, check, "revision")

            self.assertEqual(receipt("event_assertion_rollback")["comparison"],
                             "Compact JavaScript, without proof and without ledger")
            self.assertNotIn("comparison", receipt("other"))

    def test_compact_is_identified_by_its_program_too(self):
        with tempfile.TemporaryDirectory() as folder:
            script = Path(folder) / "compactc"
            script.write_text("#!/bin/sh\necho 0.38.0\n")
            script.chmod(0o755)
            (Path(folder) / "compactc.bin").write_text("compiler")
            runner = SimpleNamespace(external={"COMPACTC": str(script)})
            value = local["compact_record"]({"digest_path": Path.read_text}, runner)
        self.assertEqual(value["version"], "0.38.0")
        self.assertEqual(value["sha256"]["compactc.bin"], "compiler")

    def record(self, folder, revisions):
        """Record one receipt from a stubbed check, and return the values that were written."""
        written = {}
        replay = {"committed_revision": lambda _: revisions.pop(0), "ReplayError": ReplayError,
                  "Inventory": lambda: SimpleNamespace(recipes={"receiptChecks": {"r": "c"}}),
                  "Runner": lambda *_: SimpleNamespace(), "digest_path": lambda path: path.name,
                  "write_json": lambda path, value: written.update({path.name: value})}
        state = folder / "state"
        state.mkdir()
        (state / "old").write_text("an earlier pass")
        with patch.dict(local["main"].__globals__, STATE=state, ROOT=folder,
                        COMPILER=folder / "noctium", load_replay=lambda: replay,
                        run_check=lambda *_: [folder / "t/one"],
                        compact_record=lambda *_: {"version": "v"}), \
                redirect_stdout(io.StringIO()):
            try:
                local["record"]({"r": {"scope": "s", "files": ["f"]}})
            except ReplayError as error:
                self.assertIn("changed during the checks", str(error))
        self.assertFalse((state / "old").exists())
        return written

    def test_a_receipt_names_measured_programs_and_no_fixed_claim(self):
        with tempfile.TemporaryDirectory() as folder:
            value = self.record(Path(folder), ["a", "a"])["r"]
        self.assertEqual(value["programs"], {"noctium": "noctium", "t/one": "one"})
        self.assertEqual((value["revision"], value["sourceSha256"]), ("a", {"f": "f"}))
        self.assertNotIn("build", value)

    def test_a_checkout_that_changed_writes_nothing(self):
        with tempfile.TemporaryDirectory() as folder:
            self.assertEqual(self.record(Path(folder), ["a", "b"]), {})

    def test_recipes_name_existing_files_and_known_checks(self):
        recipes, rows = (json.loads((ROOT / f"docs/compatibility/{name}.json").read_bytes())
                         for name in ("native-local-recipes", "native-220-recipes"))
        for name, recipe in recipes.items():
            with self.subTest(name=name):
                self.assertIn(name, rows["receiptChecks"])
                self.assertTrue((ROOT / name).is_file())
                self.assertEqual([f for f in recipe["files"] if not (ROOT / f).is_file()], [])


if __name__ == "__main__":
    unittest.main()
