"""Check the named Rust results and the canonical heads used by replay drivers."""
import ast
from contextlib import redirect_stderr
import io
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import runpy
import sys
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS))
ticket = runpy.run_path(str(SCRIPTS / "proofs/replay-ticket-pair.py"))
native = runpy.run_path(str(SCRIPTS / "replay-native-220.py"))


class Selection(unittest.TestCase):
    def test_hosted_ignored_test_requires_its_pass(self):
        for path, name in (
                (SCRIPTS / "proofs/replay-reuse-evaluator.sh", "the_lean_evaluator_agrees_with_the_pinned_executor"),
                (SCRIPTS.parent / ".github/workflows/native-proofs.yml",
                 "jubjub_intermediate_generates_and_binds_a_native_proof")):
            with self.subTest(path=path), tempfile.TemporaryDirectory() as folder:
                guard = f'grep -Fxq "test {name} ... ok" "$scratch/result"'
                self.assertIn('--ignored --nocapture | tee "$scratch/result"', path.read_text())
                self.assertIn(guard, path.read_text())
                for log, passed in (("test result: ok. 0 passed", False), (f"test {name}_other ... ok", False),
                                    (f"test {name} ... ok", True)):
                    (Path(folder) / "result").write_text(log + "\n")
                    result = subprocess.run(["bash", "-c", guard], env={"scratch": folder})
                    self.assertEqual(result.returncode == 0, passed)

    def test_native_exact_filter_checks_the_result(self):
        for tests in ({"case_extra": "ok"}, {"case": "ok", "extra": "ok"}):
            step = {"code": 0, "passed": len(tests), "ok": True, "tests": tests}
            with self.subTest(tests=tests), redirect_stderr(io.StringIO()), patch.dict(
                    native["cargo_test"].__globals__, run_program=lambda *_: step):
                self.assertFalse(native["cargo_test"](["test", "--test", "one", "--", "--exact", "case"]))

    def test_only_complete_native_result_lines_count(self):
        self.assertEqual(native["TEST_LINE"].findall("test case ... ok then failed"), [])

    def test_native_named_library_test_rejects_a_longer_name(self):
        runner = object.__new__(native["Runner"])
        runner.inventory = SimpleNamespace(locations={"case": [("--lib", False, False)]},
                                           recipes={"tests": {}, "targets": {}})
        runner.committed_inputs = lambda _: None
        scope = runner.named_test.__globals__
        step = {"ok": True, "tests": {"m::case_extra": "ok"}}
        with tempfile.TemporaryDirectory() as folder, patch.dict(
                scope, run_program=lambda *_: step, programs_for=lambda *_: {"--lib": {"path": "p"}},
                exact_tests=lambda *_: ["m::case"]):
            runner.scratch = Path(folder)
            self.assertFalse(runner.named_test("case")[1]["ok"])

    def test_native_qualified_result_keeps_its_module(self):
        step = {"tests": {"other::case": "ok"}}
        with patch.dict(native["named_outcomes"].__globals__, load_step=lambda _: step):
            passed = native["named_outcomes"](["step"])
        row = object.__new__(native["RowReplay"])
        row.inventory = SimpleNamespace(recipes={"scripts": {}}, has_inputs=lambda _: False)
        row.runner = SimpleNamespace(named_test=lambda _: (["again"], {"ok": False}),
                                     committed_inputs=lambda _: None)
        self.assertEqual(row.named_check("expected::case", passed), (["again"], False))

    def test_exact_names_require_one_listed_path_each(self):
        for listed in ("m::t: test", "m::t_extra: test", "m::t: test\nn::t: test"):
            with patch.object(subprocess, "run", return_value=SimpleNamespace(stdout=listed, returncode=0)):
                if listed == "m::t: test":
                    self.assertEqual(native["exact_tests"]("program", ["t"]), ["m::t"])
                else:
                    with self.assertRaisesRegex(native["ReplayError"], "t does not select one distinct test"):
                        native["exact_tests"]("program", ["t"])

    def test_ticket_test_name(self):
        for name in ("audit", "audit_extra"):
            log = f"test {name} ... ok\ntest result: ok. 1 passed; 0 failed"
            with patch.dict(ticket["cargo_test"].__globals__, run=lambda *_: log):
                if name == "audit":
                    self.assertEqual(ticket["cargo_test"]("audit", {}), log)
                else:
                    with self.assertRaisesRegex(ValueError, "ticket pair: audit test did not run"):
                        ticket["cargo_test"]("audit", {})

    def test_ticket_head_without_event(self):
        def rpc(_, method, args=None):
            return {"chain_getFinalizedHead": "0x07", "chain_getHeader": {"number": "0x7"},
                    "chain_getBlockHash": f"0x0{args[0]}" if args else "",
                    "chain_getBlock": {"block": {"extrinsics": ["0xab"]}}}[method]

        receipt = dict(height=6, blockHash="06", extrinsicIndex=0, finalizedHeight=7, finalizedHash="07")
        live = {"steps": [{"receipt": receipt, "transaction": "ab"}]}
        with patch.dict(ticket["read_chain"].__globals__, rpc=rpc):
            self.assertEqual(ticket["read_chain"]("", live, {"height": 5}), 7)
            receipt["finalizedHash"] = "08"
            with self.assertRaisesRegex(ValueError, "ticket pair: canonical finalized head"):
                ticket["read_chain"]("", live, {"height": 5})

    def test_proof_replays_require_the_requested_result_line(self):
        for script, output, selector in (
                ("bounded-scalars-finality", "result.stdout", "name"),
                ("confidential-token-funded-public", "result.stdout", "name"),
                ("guarded-witness-finality", "result.stdout", "CASE"),
                ("private-counter-finality", "run.stdout", "CASE"),
                ("live-outcomes", "output", "case"),
                ("rewrite-identities", "output", "case"),
                ("token-rewrite-cost", "output", "case"),
                ("inspect-payment-cost", "log", "test")):
            with self.subTest(script=script):
                suffix = "sh" if output == "log" else "py"
                source = (SCRIPTS / f"proofs/replay-{script}.{suffix}").read_text()
                if suffix == "sh":
                    source = source[source.index("def run_test("):source.index("def measure_size(")]
                checks = [node for node in ast.walk(ast.parse(source)) if isinstance(node, ast.Compare)
                          and f'{output}.splitlines().count(f\'test {{{selector}}} ... ok\')' in ast.unparse(node)]
                self.assertEqual(len(checks), 1)
                check = checks[0]
                self.assertEqual(ast.literal_eval(check.comparators[0]), 1)
                refused = script in {"bounded-scalars-finality", "guarded-witness-finality",
                                     "live-outcomes", "inspect-payment-cost"}
                self.assertIsInstance(check.ops[0], ast.NotEq if refused else ast.Eq)

    def test_shell_replays_require_the_requested_result_line(self):
        for script, name in (
                ("android-rust-k7", "android_collection_snapshot_transitions"),
                ("android-rust-k7", "packaged_swift_and_rust_verify_one_scalar_witness_statement"),
                ("confidential-token-transfer", "$case_name"),
                ("mint-caller-native", "confidential_token_mint_binds_recipient_and_amount_across_calls"),
                ("mint-caller-native", "assembly::mint_parent_replay::replay_mint_parents"),
                ("mint-caller-native", "confidential_token_mint_proves_linked_intent"),
                ("mint-processor-histories", "confidential_token_mint_upstream_history_matrix"),
                ("opaque-byte-cell-local", "$test_name")):
            with self.subTest(script=script, name=name), tempfile.TemporaryDirectory() as folder:
                source = (SCRIPTS / f"proofs/replay-{script}.sh").read_text()
                guard = f'grep -Fxq "test {name} ... ok"'
                self.assertIn(guard, source)
                case = "t" if name.startswith("$") else name
                for result in (case, case + "_extra"):
                    log = f"test {result} ... ok\ntest result: ok. 1 passed; 0 failed"
                    run = subprocess.run(["bash", "-c", guard], input=log, cwd=folder, text=True,
                                         env={"case_name": case, "test_name": case})
                    self.assertEqual(run.returncode, int(result != case))


if __name__ == "__main__":
    unittest.main()
