import importlib
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock, patch


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/lean-mutations.py"
SCRIPTS = os.environ | {"PYTHONPATH": str(SCRIPT.parent)}
sys.path.insert(0, str(SCRIPT.parent))
judge = importlib.import_module("lean_mutation_result")
catalog = runpy.run_path(str(SCRIPT))
mutate = catalog["mutate"]
overlay = catalog["OVERLAY"]


class LeanMutationTests(unittest.TestCase):
    def test_real_field_fault_requires_its_own_refusal(self):
        budget = """
import runpy, shutil, sys
usage = shutil.disk_usage(".")
shutil.disk_usage = lambda path: usage._replace(free=min(usage.free, 14_000_000_000))
sys.argv = sys.argv[1:]
runpy.run_path(sys.argv[0], run_name="__main__")
"""
        source = Path("tests/Field.lean").read_text()
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lean-toolchain").write_text(Path("lean-toolchain").read_text())
            shutil.copytree("Noctium", root / "Noctium")
            (root / "tests").mkdir()
            test = root / "tests/Field.lean"
            test.write_text(source)
            full = subprocess.run(
                [sys.executable, "-B", "-c", budget, SCRIPT, "field1"], cwd=root, env=SCRIPTS,
                capture_output=True, text=True,
            )
            self.assertEqual(full.returncode, 1, full.stderr)
            self.assertIn("less than 60 GiB free", full.stderr)
            for reason, status in (("modulus accepted", 0), ("different refusal", 1), ("pass", 1)):
                with self.subTest(reason=reason):
                    if reason == "pass":
                        test.write_text(source.replace("failed (encode modulus)", "failed (encode (modulus + 1))"))
                    else:
                        test.write_text(source.replace("modulus accepted", reason))
                    result = subprocess.run(
                        [sys.executable, "-B", "-c", budget, SCRIPT, "--field-smoke"], cwd=root, env=SCRIPTS,
                        capture_output=True, text=True,
                    )
                    output = result.stdout + result.stderr
                    self.assertEqual(result.returncode, status, output)
                    self.assertIn("control Field pass", output)
                    self.assertIn("restored Field pass", output)
                    self.assertIn(reason, output)
                    if reason == "pass":
                        self.assertIn("field1 | Field:", output)
                        self.assertIn("| pass | -", output)
                    if status:
                        self.assertIn("Uncaught or invalid: field1", output)
                    else:
                        self.assertIn("field1 | Field:", output)

    def compile(self, root, library, module):
        source = root / module.with_suffix(".lean")
        target = library / module.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        environment = os.environ | {"LEAN_PATH": str(library)}
        return subprocess.run(["lean", "-R", root, "-o", target, source], env=environment,
                              capture_output=True, text=True)

    def contents(self, folder):
        return {path.relative_to(folder): path.read_bytes() for path in folder.rglob("*") if path.is_file()}

    def test_a_copied_value_is_rebuilt_across_module_folders(self):
        row, state, front = map(Path, ("Noctium/Row/Print", "Noctium/Backend/State", "Noctium/Front"))
        texts = {
            row: '@[inline] def name := "cond_select"\n',
            state: "import Noctium.Row.Print\n@[noinline] def written := name\n",
            front: "import Noctium.Backend.State\n@[noinline] def shown := written\n",
        }
        with tempfile.TemporaryDirectory() as directory:
            root, base, work = (Path(directory).resolve() / name for name in ("source", "base", "work"))
            (root / "tests").mkdir(parents=True)
            for module, text in texts.items():
                (root / module.parent).mkdir(parents=True, exist_ok=True)
                (root / module.with_suffix(".lean")).write_text(text)
                result = self.compile(root, base, module)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            suite = root / "tests/Suite.lean"
            suite.write_text('import Noctium.Front\n#guard shown == "cond_select"\n')
            before = self.contents(base)
            with patch.dict(overlay["between"].__globals__,
                            imports=lambda path, read=overlay["imports"]: read(root / path)):
                needing = overlay["between"](row, [suite])
            self.assertEqual(needing, {state: [], front: [state]})
            for rebuilt, status in (({}, 0), (needing, 1)):
                library = work / str(status)
                overlay["overlay"](base, library, {row, *rebuilt})
                (root / row.with_suffix(".lean")).write_text(texts[row].replace("cond_select", "select"))
                self.assertEqual(self.compile(root, library, row).returncode, 0)
                self.assertIsNone(overlay["rebuild"](rebuilt, lambda module: self.compile(root, library, module)))
                checked = self.compile(root, library, Path("tests/Suite"))
                self.assertEqual(checked.returncode, status, checked.stdout + checked.stderr)
            self.assertEqual(self.contents(base), before)

    def test_every_module_between_a_fault_and_its_suite_is_rebuilt_in_order(self):
        suites = catalog["suites"] | catalog["frontend_suites"]
        pairs = sorted({(case[0], suites[key]) for key, case in catalog["faults"].items()})
        modules = [path.with_suffix("") for path in Path("Noctium").rglob("*.lean")]
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory, "base")
            for module in modules:
                target = base / module.with_suffix(".olean")
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text("base")
            for number, (module, suite) in enumerate(pairs):
                with self.subTest(module=module, suite=suite):
                    self.rebuild_all(base, Path(directory, str(number)), Path("Noctium", module), suite, modules)
            self.assertEqual({path.read_text() for path in base.rglob("*.olean")}, {"base"})

    def rebuild_all(self, base, root, changed, suite, modules):
        needing = overlay["between"](changed, [Path(f"tests/{suite}.lean")])
        overlay["overlay"](base, root, {changed, *needing})
        built = [changed]

        def compile_module(needed):
            for found in overlay["imports"](needed.with_suffix(".lean")):
                self.assertTrue(found in built or found not in needing)
            built.append(needed)
            target = root / needed.with_suffix(".olean")
            self.assertFalse(target.exists() or target.parent.is_symlink())
            target.write_text("rebuilt")
            return subprocess.CompletedProcess([], 0)

        with patch.dict(overlay["rebuild"].__globals__, JOBS=1):
            self.assertIsNone(overlay["rebuild"](needing, compile_module))
        self.assertEqual({*built}, {changed, *needing})
        for module in {*modules} - {changed}:
            target = root / module.with_suffix(".olean")
            self.assertEqual(target.resolve().is_relative_to(root.resolve()), module in needing)
            self.assertTrue(target.exists())

    def test_a_contract_between_a_fault_and_its_suite_is_rebuilt(self):
        needing = overlay["between"](Path("Noctium/Helpers"), [Path("tests/HelperLoweringPure.lean")])
        self.assertIn(Path("contracts/HelperLoweringPure"), needing)

    def test_a_rebuild_reports_the_module_that_fails(self):
        first, second, third = map(Path, ("First", "Second", "Third"))
        compiled = []

        def compile_module(module):
            compiled.append(module)
            return subprocess.CompletedProcess([], int(module == second), "", "refused")

        failed, result = overlay["rebuild"]({first: [], second: [first], third: [second]}, compile_module)
        self.assertEqual((failed, result.stderr, compiled), (second, "refused", [first, second]))

    def test_a_fault_stops_or_reaches_its_suite_after_the_rebuild(self):
        changed = Path("Noctium/Disclosure")
        needing = {*overlay["between"](changed, [Path("tests/Disclosure.lean")])}
        self.assertGreater(len(needing), 1)
        last = Path("Noctium/Backend/Zkir")
        self.assertIn(last, needing)
        for refused in (False, True):
            events = []

            def compiler(*args):
                module = Path(args[-1]).with_suffix("")
                events.append(changed if module.is_absolute() else module)
                Path(args[args.index("-o") + 1]).write_text("rebuilt")
                return subprocess.CompletedProcess([], int(refused and module == last), "", "refused")

            def check(*args, **kwargs):
                events.append("suite")
                return "caught" if "expected" in kwargs else "pass"

            run = catalog["run"]
            with self.subTest(refused=refused), tempfile.TemporaryDirectory() as directory, patch.dict(
                os.environ
            ), patch("builtins.print"), patch.dict(run.__globals__, lean=compiler, check=check, build_dependencies=Mock()):
                base = Path(directory, "base")
                for module in needing | {changed}:
                    (base / module.parent).mkdir(parents=True, exist_ok=True)
                    (base / module.with_suffix(".olean")).write_text("base")
                if refused:
                    with self.assertRaisesRegex(SystemExit, "Uncaught or invalid: privacy1"):
                        run(base, ["privacy1"], directory, None)
                else:
                    run(base, ["privacy1"], directory, None)
                self.assertEqual({path.read_text() for path in base.rglob("*.olean")}, {"base"})
            self.assertEqual(events[:2], ["suite", changed])
            self.assertEqual(events.count("suite"), 2 if refused else 3)
            if not refused:
                self.assertEqual({*events[2:-2]}, needing)

    def test_a_library_stop_needs_its_recorded_theorem_and_reason(self):
        def stop(key, failed):
            return judge.library_stop(key, failed, catalog["library"])

        key, (module, (anchor, reason)) = "bounds1", catalog["library"]["bounds1"]
        path = str(module.with_suffix(".lean"))
        line = judge.location(Path(path).read_text(), anchor)

        def result(*errors, status=1, stderr=""):
            text = "\n".join(json.dumps({"severity": "error", "fileName": path, "pos": {"line": number},
                                         "data": message}) for number, message in errors)
            return subprocess.CompletedProcess([], status, text, stderr)

        self.assertIn(anchor, stop(key, (module, result((line + 1, reason), (line + 2, "another reason")))))
        stopped = f"{module} stops the fault"
        for name, failed, refusal in (
            (key, None, f"{module} accepts the fault"),
            (key, (module, result()), stopped),
            (key, (module, result((line + 1, "timeout"))), stopped),
            (key, (module, result((line + 1, reason), (1, reason))), stopped),
            (key, (module, result((line + 1, reason), status=134)), stopped),
            (key, (module, result((line + 1, reason), stderr="crash")), stopped),
            (key, (Path("Noctium/Compiler"), result((line + 1, reason))), "Noctium/Compiler stops"),
            ("bounds5", (module, result((line + 1, reason))), stopped),
        ):
            with self.subTest(name=name, failed=failed), self.assertRaisesRegex(RuntimeError, refusal):
                stop(name, failed)

    def test_a_recorded_library_stop_that_no_longer_happens_fails_the_run(self):
        def compiler(*args):
            Path(args[args.index("-o") + 1]).write_text("rebuilt")
            return subprocess.CompletedProcess([], 0)

        def check(*args, **kwargs):
            return "caught" if "expected" in kwargs else "pass"

        run = catalog["run"]
        with tempfile.TemporaryDirectory() as directory, patch.dict(os.environ), patch(
            "builtins.print"
        ), patch.dict(run.__globals__, lean=compiler, check=check, build_dependencies=Mock()):
            (Path(directory) / "base").mkdir()
            with self.assertRaisesRegex(SystemExit, "Uncaught or invalid: bounds1"):
                run(Path(directory, "base"), ["bounds1"], directory, None)

    def test_every_recorded_library_stop_lies_before_its_suite(self):
        suites = catalog["suites"] | catalog["frontend_suites"]
        for key, (module, (anchor, _)) in catalog["library"].items():
            with self.subTest(key=key):
                changed = Path("Noctium", catalog["faults"][key][0])
                self.assertIn(module, overlay["between"](changed, [Path(f"tests/{suites[key]}.lean")]))
                judge.location(module.with_suffix(".lean").read_text(), anchor)

    def test_a_suite_that_does_not_import_the_changed_module_is_refused(self):
        with self.assertRaisesRegex(ValueError, "tests/Field.lean does not import Noctium/Claim"):
            overlay["between"](Path("Noctium/Claim"), [Path("tests/Field.lean")])

    def test_only_the_selected_faults_are_checked_first(self):
        full = """
import runpy, shutil, sys
usage = shutil.disk_usage(".")
shutil.disk_usage = lambda path: usage._replace(free=0)
sys.argv = sys.argv[1:]
runpy.run_path(sys.argv[0], run_name="__main__")
"""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            shutil.copytree("Noctium", root / "Noctium")
            (root / "tests").mkdir()
            shutil.copy("tests/Field.lean", root / "tests")
            (root / "Noctium/Claim.lean").write_text("")
            for names, message, status in (
                (["field1"], "less than 60 GiB free", 1), ([], "missing mutation target", 2),
                (["claim1"], "missing mutation target", 2),
            ):
                with self.subTest(names=names):
                    result = subprocess.run([sys.executable, "-B", "-c", full, SCRIPT, *names],
                                            cwd=root, env=SCRIPTS, capture_output=True, text=True)
                    self.assertEqual(result.returncode, status, result.stderr)
                    self.assertIn(message, result.stderr)

    def test_each_fault_names_one_check(self):
        suites = catalog["suites"] | catalog["frontend_suites"]
        for key, (anchor, reason) in catalog["checks"].items():
            with self.subTest(key=key):
                source = Path(f"tests/{suites[key]}.lean").read_text()
                judge.location(source, anchor)
                self.assertTrue(reason)
                for site in catalog["secondary"][key]:
                    judge.location(source, site)
        for anchor, _ in catalog["proof_checks"].values():
            judge.location(Path("proofs/ByteTotalMigration.lean").read_text(), anchor)

    def test_ambiguous_or_missing_guard(self):
        for source, count in (("#guard other", 0), ("#guard firstOther", 0),
                              ("#guard first\n#guard first", 2)):
            with self.subTest(source=source), self.assertRaisesRegex(
                ValueError, f"expected one check named '#guard first', found {count}"
            ):
                judge.location(source, "#guard first")

    def test_wrong_guard_and_unrelated_errors_are_not_catches(self):
        source = "#guard first\n#guard second\n"
        failure = "Expression\n  first\ndid not evaluate to `true`"
        unreported = "tests/Example.lean has errors that no check reports"
        for errors, refusal in (
            ([(1, failure)], "unexpected failure at tests/Example.lean:1: false"),
            ([(2, "unknown identifier")], unreported),
            ([(2, failure), (1, "unknown identifier")], unreported),
        ):
            with self.subTest(errors=errors), self.assertRaisesRegex(RuntimeError, refusal):
                self.classify(source, ("#guard second", "false"), errors)

        for key, unrelated, suite, message in (
            ("privacy1", "privacy6", "Disclosure", failure),
            ("frontTypes2", "frontTypes3", "Frontend", judge.MISMATCH),
        ):
            source = Path(f"tests/{suite}.lean").read_text()
            errors = [(judge.location(source, catalog["checks"][name][0]), message)
                      for name in (key, unrelated)]
            with self.subTest(key=key), self.assertRaisesRegex(
                RuntimeError, f"unexpected failure at tests/Example.lean:{errors[1][0]}: "
            ):
                self.classify(source, catalog["checks"][key], errors, key)

    def test_permitted_secondary_never_replaces_primary(self):
        source = Path("tests/MigrationDeclaration.lean").read_text()
        expected = catalog["checks"]["order1"]
        failure = "Expression\n  test\ndid not evaluate to `true`"
        primary = (judge.location(source, expected[0]), failure)
        secondary = (judge.location(source, "#guard storedForms Widen"), failure)
        self.classify(source, expected, [secondary, primary], "order1")
        with self.assertRaisesRegex(RuntimeError, "tests/Example.lean: expected #guard"):
            self.classify(source, expected, [secondary], "order1")

    def test_secondary_message_requires_its_own_reason(self):
        key = "frontLiteral1"
        source = Path("tests/NumberLiterals.lean").read_text()
        expected = catalog["checks"][key]
        primary = judge.location(source, expected[0])
        site = judge.location(source, "#guard_msgs in noctium_witness_circuit readableLiteralPastTheField")
        mismatch = judge.MISMATCH
        message = "noncanonical helper native constant"
        self.classify(source, expected, [(primary, mismatch), (site, mismatch + "\n\nerror: " + message),
                                         (site + 1, message)], key)
        with self.assertRaisesRegex(
            RuntimeError, f"unexpected failure at tests/Example.lean:{site}: accepted"
        ):
            self.classify(source, expected, [(primary, mismatch), (site, mismatch)], key)

    def test_unexpected_failure_stops_before_next_fault_and_restores(self):
        run = catalog["run"]
        compiler = Mock(return_value=subprocess.CompletedProcess([], 0))
        check = Mock(side_effect=["pass", RuntimeError("unexpected guard"), "pass", "pass"])
        with tempfile.TemporaryDirectory() as work, patch.dict(os.environ), patch("builtins.print"), patch.dict(
            run.__globals__, lean=compiler, check=check, build_dependencies=Mock()
        ):
            base = Path(work) / "lib"
            (base / "Noctium").mkdir(parents=True)
            with self.assertRaisesRegex(SystemExit, "Uncaught or invalid: field1"):
                run(base, ["field1", "field2"], work, None)
            compiler.assert_called_once()
            self.assertEqual(check.call_count, 3)
            self.assertEqual(check.call_args.kwargs, {})

    def test_a_failed_program_counts_only_with_its_listed_message(self):
        source = "#guard first\nrun_meta do\n  let kept := 1\n"
        failure = (1, "Expression\n  first\ndid not evaluate to `true`")
        permitted = {"run_meta do let kept": "the fixture differs"}
        self.classify(source, ("#guard first", "false"), [failure, (2, "the fixture differs")], permitted=permitted)
        for message, listed, refusal in (
            ("another message", permitted, "unexpected failure at tests/Example.lean:2: another message"),
            ("the fixture differs", {}, "tests/Example.lean has errors that no check reports"),
        ):
            with self.subTest(message=message), self.assertRaisesRegex(RuntimeError, refusal):
                self.classify(source, ("#guard first", "false"), [failure, (2, message)], permitted=listed)

    def test_order_requires_both_checks(self):
        for key in ("order3", "order4"):
            with self.subTest(key=key):
                self.assertTrue(catalog["caught"](key, "guard", "proof"))
                self.assertFalse(catalog["caught"](key, "pass", "proof"))
                self.assertFalse(catalog["caught"](key, "guard", "pass"))
                self.assertFalse(catalog["caught"](key, "guard", "-"))

    def test_a_fault_without_effect_must_stay_without_effect(self):
        for key in catalog["silent"]:
            self.assertTrue(catalog["caught"](key, "pass", "-"))
            self.assertFalse(catalog["caught"](key, "guard", "-"))
        with tempfile.TemporaryDirectory() as directory:
            table = Path(directory, "silent.tsv")
            table.write_text("nothing1\tno reason\n")
            with self.assertRaisesRegex(ValueError, "no such faults: .*nothing1"):
                judge.load_silent(table, catalog["faults"])

    def test_proof_requires_the_named_theorem_and_reason(self):
        source = "theorem entrypoint_effects : A := by\n  rfl\ntheorem impact_operations : B := by\n  rfl"
        expected = catalog["proof_checks"]["order3"]
        refusal = expected[1] + ": not definitionally equal"
        self.classify(source, expected, [(2, refusal)])
        for errors in ([(4, refusal)], [(2, "timeout")], [(2, refusal), (4, "unknown identifier")]):
            with self.subTest(errors=errors), self.assertRaisesRegex(
                RuntimeError, f"tests/Example.lean:{errors[-1][0]} is not theorem entrypoint_effects"
            ):
                self.classify(source, expected, errors)

    def test_guard_messages_require_the_actual_refusal(self):
        source = "#guard_msgs in\nnoctium_circuit Duplicate where\nend\n"
        expected = ("#guard_msgs in noctium_circuit Duplicate", "error: invalid declaration")
        mismatch = judge.MISMATCH + "\n\n"
        self.classify(source, expected, [(1, mismatch + expected[1]), (2, "invalid declaration")])
        with self.assertRaisesRegex(
            RuntimeError, "tests/Example.lean has errors that no check reports"
        ):
            self.classify(source, expected, [(1, mismatch + expected[1]), (2, "timeout")])
        for prefix in (":1:1: ", "tests/Example.lean:2:1: "):
            message = prefix + "invalid declaration"
            self.classify(source, expected, [(1, mismatch + "error: " + message), (2, message)])
        for wrong in ("", "error: timeout", "error: invalid declaration extra"):
            with self.subTest(wrong=wrong), self.assertRaisesRegex(
                RuntimeError, f"unexpected failure at tests/Example.lean:1: {wrong or 'accepted'}"
            ):
                errors = [(1, mismatch + wrong)]
                if wrong:
                    errors.append((2, wrong.removeprefix("error: ")))
                self.classify(source, expected, errors)

    def classify(self, source, expected, errors, key=None, permitted=None):
        path = "tests/Example.lean"
        stdout = "\n".join(json.dumps({
            "severity": "error", "fileName": path, "pos": {"line": line}, "data": message,
        }) for line, message in errors)
        result = subprocess.CompletedProcess([], 1, stdout, "")
        return catalog["classify"](result, path, source, expected,
                                   permitted or catalog["secondary"].get(key))

    def test_every_catalog_entry_changes_its_source(self):
        for key, case in catalog["faults"].items():
            with self.subTest(key=key):
                source = Path(f"Noctium/{case[0]}.lean").read_text()
                _, changed = mutate(*case)
                self.assertNotEqual(source, changed)

    def test_context_selects_one_occurrence_after_lines_move(self):
        for prefix in ("", "\n\n"):
            with self.subTest(prefix=prefix), patch.object(
                Path, "read_text", return_value=prefix + "left x\nright x\n"
            ):
                self.assertEqual(
                    mutate("Example", "x", "y", "right «HERE»"),
                    (prefix.count("\n") + 2, prefix + "left x\nright y\n"),
                )

    def test_missing_target(self):
        with patch.object(Path, "read_text", return_value="left x"):
            with self.assertRaisesRegex(ValueError, "missing mutation target"):
                mutate("Example", "x", "y", "right «HERE»")

    def test_repeated_target(self):
        with patch.object(Path, "read_text", return_value="right x\nright x"):
            with self.assertRaisesRegex(ValueError, "ambiguous mutation target"):
                mutate("Example", "x", "y", "right «HERE»")

    def test_overlapping_matches(self):
        with patch.object(Path, "read_text", return_value="aaa"):
            with self.assertRaisesRegex(ValueError, "ambiguous mutation target"):
                mutate("Example", "aa", "b")

    def test_invalid_context(self):
        for context in ("", "left", "«HERE» «HERE»"):
            with self.subTest(context=context), patch.object(Path, "read_text", return_value="x"):
                with self.assertRaisesRegex(ValueError, "invalid mutation context"):
                    mutate("Example", "x", "y", context)

    def free_space(self, free):
        usage = SimpleNamespace(free=free)
        return patch("lean_answer.shutil", SimpleNamespace(disk_usage=lambda _: usage))

    def test_a_full_disk_stops_the_run_before_lean_starts(self):
        with (self.free_space(59 * 2**30), patch.dict(os.environ, {"PATH": ""}),
              self.assertRaisesRegex(RuntimeError, "less than 60 GiB free")):
            catalog["lean"]("tests/Claim.lean")

    def test_a_crash_is_no_detected_fault(self):
        error = "tests/Claim.lean:1:0: error: Expression"
        with tempfile.TemporaryDirectory() as directory:
            program = Path(directory, "lean")
            path = os.pathsep.join([directory, os.environ["PATH"]])
            for end, code in [("exit 1", 1), ("kill -SEGV $$", -11), ("exit 139", 139)]:
                program.write_text(f"#!/bin/bash\necho '{error}'\n{end}\n")
                program.chmod(0o755)
                with (self.subTest(end=end), self.free_space(60 * 2**30),
                      patch.dict(os.environ, {"PATH": path})):
                    if code == 1:
                        result = catalog["lean"]("tests/Claim.lean")
                        self.assertEqual((result.returncode, result.stdout), (1, error + "\n"))
                        continue
                    with self.assertRaisesRegex(RuntimeError, f"code {code} in tests/Claim.lean"):
                        catalog["check"]("Claim")


if __name__ == "__main__":
    unittest.main()
