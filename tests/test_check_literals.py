"""Check that a circuit written out in a proof cannot lose its checker unnoticed. No Lean."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-literals.py"))
LITERAL = "proofs/Rows.lean"
READER = "scripts/proofs/Reader.lean"


def reference(name):
    return json.dumps({"c": {"m": "M", "n": name}})


def index(declarations, usages):
    references = {}
    for user, used in usages:
        places = references.setdefault(reference(used), {"definition": None, "usages": []})
        places["usages"].append([1, 0, 1, 1, *([user] if user else [])])
    return {"decls": declarations, "references": references}


class ReleaseLowering(unittest.TestCase):
    def test_release_inputs_use_only_the_default_lowering(self):
        paths = subprocess.check_output([
            "git", "ls-files", "-z", "--", ".github/workflows", "scripts/proofs", "runtime/tests",
            "docs/development", "docs/compatibility", "README.md",
        ], cwd=ROOT).decode().split("\0")
        removed = ("--dedup-range-checks", "--ledger-read-bound")
        offenders = []
        for path in paths:
            if Path(path).suffix in {".py", ".sh", ".yml", ".rs", ".json", ".md"}:
                for number, line in enumerate((ROOT / path).read_text().splitlines(), 1):
                    if any(option in line for option in removed):
                        offenders.append(f"{path}:{number}")
        self.assertEqual(offenders, [])

    def test_read_research_is_outside_the_compiler(self):
        for source in ("Noctium.lean", "NoctiumMain.lean", "Noctium/Compiler.lean", "Noctium/Cli.lean"):
            with self.subTest(source=source):
                self.assertNotRegex((ROOT / source).read_text(), r"LedgerRead(Bound|Optimization)|UInt128ReadBound|LedgerByteReadBounds")

    def test_default_runtime_inputs(self):
        suites = json.loads((ROOT / "docs/compatibility/runtime-suites.json").read_text())["suites"]
        for suite, key, directory, source in (
            ("--lib", "GUARDED_DIR", "baseline", "contracts/GuardedWitness"),
            ("guarded_witness", "GUARDED_DIR", "baseline", "contracts/GuardedWitness"),
            ("aggregate_serialization", "AGGREGATE_WIRE_ARTIFACTS", "", "examples/AggregateSerialization"),
            ("bounded_scalars_cost", "BOUNDED_SCALARS_COST_DIR", "bs-baseline", "examples/BoundedScalars"),
            ("bounded_scalars_proof_binding", "BOUNDED_SCALARS_PROOF_DIR", "", "examples/BoundedScalars"),
            ("confidential_token", "TOTAL_SUPPLY_ARTIFACTS", "", "examples/openzeppelin/ConfidentialToken"),
            ("confidential_token", "SWEEP_ARTIFACTS", "", "examples/openzeppelin/ConfidentialToken"),
        ):
            with self.subTest(suite=suite, key=key):
                rows = suites[suite]
                rows = rows if isinstance(rows, list) else [rows]
                trees = [row["env"]["NOCTIUM_" + key]["tree"] for row in rows if "NOCTIUM_" + key in row.get("env", {})]
                roles = ["ledger"] if suite.startswith("bounded_scalars") else ["ledger", "witness"]
                self.assertEqual(trees, [{directory: {"emit": source + ".lean", "roles": roles}}])
        lookup = suites["fixed_byte_record_read_bound"]["env"]
        bundle = lookup["NOCTIUM_FIXED_BYTE_RECORD_LOOKUP_BUNDLE"]["tree"][""]
        self.assertEqual(bundle, lookup["NOCTIUM_FIXED_BYTE_RECORD_LOOKUP_BUNDLE_SHA256"]["manifestOf"])
        self.assertEqual(bundle, {"source": "tests/NestedRecordKeyByteValues.lean",
                                  "assemble": "NestedRecordKeyByteValues.lookup", "roles": ["ledger"]})

    def test_bounded_scalar_binding_uses_only_the_baseline(self):
        reader = (ROOT / "runtime/tests/bounded_scalars_proof_binding.rs").read_text()
        self.assertNotRegex(reader, r"\bCOMPARISON(?:_\w+)?\b")
        self.assertIn("prove_bound_call(dir, &BASELINE)", reader)

    def test_default_artifact_readers(self):
        self.assertEqual(CHECK["CHECKERS"]["ScalarArtifactReaders"], ("{bounded}", "{bounded-standalone}"))
        for name in ("MintInitialMemory", "ConfidentialTokenMintReplay"):
            self.assertEqual(CHECK["CHECKERS"][name], (f"{{token}}/{CHECK['MINT']}",))
        self.assertEqual([key for key in CHECK["EMISSIONS"] if key.startswith("guarded/")], ["guarded/baseline"])


class Literals(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = CHECK["unchecked"].__globals__
        self.addCleanup(root.__setitem__, "ROOT", root["ROOT"])
        root["ROOT"] = Path(directory.name)
        (root["ROOT"] / "proofs").mkdir()
        (root["ROOT"] / LITERAL).write_text(
            'def rows := ["%input_a"]\n\nprivate theorem first : rows[0]! = "%input_a" := rfl\n')
        self.literal = index({"rows": [0, 0, 0, 27], "first": [2, 0, 2, 53]}, [("first", "rows")])
        self.middle = index({"accepted": [0, 0, 3, 0, 0, 0, 0, 0]}, [("accepted", "rows")])

    def faults(self, reader, literals=frozenset([LITERAL]), **more):
        indexes = {LITERAL: self.literal, "proofs/Middle.lean": self.middle, READER: reader}
        return CHECK["unchecked"](indexes | more, {READER}, set(literals))

    def test_a_reader_uses_the_literal_through_another_definition(self):
        self.assertEqual(self.faults(index({"main": [0, 0, 1, 0]}, [("main", "accepted")])), [])

    def test_a_command_of_the_reader_uses_the_literal(self):
        self.assertEqual(self.faults(index({}, [(None, "rows")])), [])

    def test_a_literal_in_the_reader_itself_is_used(self):
        (CHECK["unchecked"].__globals__["ROOT"] / "scripts/proofs").mkdir(parents=True)
        (CHECK["unchecked"].__globals__["ROOT"] / READER).write_text('def main := "%input_a"\n')
        self.assertEqual(self.faults(index({"main": [0, 0, 0, 22]}, []), [READER]), [])

    def test_an_imported_literal_that_no_reader_uses(self):
        faults = self.faults(index({"main": [0, 0, 1, 0]}, [("main", "other")]))
        self.assertEqual(faults, [f"{LITERAL}: no checker uses rows"])

    def test_a_literal_file_that_no_reader_imports(self):
        reader = index({}, [(None, "rows")])
        self.assertEqual(self.faults(reader, [LITERAL, "proofs/New.lean"]),
                         ["proofs/New.lean: no checker imports it"])

    def test_the_innermost_declaration_owns_a_line(self):
        spans = {"outer": [0, 0, 9, 0], "outer.inner": [2, 0, 4, 0]}
        self.assertEqual(CHECK["owner"](spans, 3), "outer.inner")
        self.assertEqual(CHECK["owner"](spans, 7), "outer")
        self.assertIsNone(CHECK["owner"](spans, 12))

    def test_comments_hold_no_literal_and_keep_the_line_numbers(self):
        source = '/- "%a"\n"op" -/\n-- "tag"\ndef a := "%b"\n'
        self.assertEqual(CHECK["literal_lines"](source), [3])

    def test_two_dashes_in_a_text_start_no_comment(self):
        source = 'def a := ("--", "%b")\ndef c := "\\"--" ++ "%d"\ndef e := (\'"\', "%f") -- "%g"\n'
        self.assertEqual(CHECK["literal_lines"](source + '-- "%h"\n'), [0, 1, 2])

    def test_each_word_of_a_circuit_or_plan_marks_a_literal(self):
        for word in ('"%input_a"', '"tag"', "ScheduledOperation.read", '"op"'):
            with self.subTest(word=word):
                self.assertEqual(CHECK["literal_lines"](f"def a := 1\ndef b := {word}\n"), [1])
        self.assertEqual(CHECK["literal_lines"]('def a := "input"\n'), [])

    def test_only_a_theorem_needs_no_checker(self):
        path = CHECK["unchecked"].__globals__["ROOT"] / LITERAL
        reader = index({"main": [0, 0, 1, 0]}, [("main", "other")])
        for keyword, faults in (("theorem", []), ("lemma", []), *(
                (word, [f"{LITERAL}: no checker uses rows"])
                for word in ("def", "abbrev", "instance", "opaque"))):
            with self.subTest(keyword=keyword):
                path.write_text(f'{keyword} rows : T := ["%input_a"]\n')
                self.assertEqual(self.faults(reader), faults)

    def test_only_a_difference_from_the_list_is_a_fault(self):
        compare = CHECK["compare_with_list"]
        listed = {"one kind": ["a: no checker uses x"], "another": ["b: no checker imports it"]}
        known = [entry for entries in listed.values() for entry in entries]
        self.assertEqual(compare(known, listed), [])
        self.assertEqual(compare([*known, "c: new"], listed), ["c: new"])
        self.assertEqual(compare(known[1:], listed),
                         ["unchecked-literals.json still lists: a: no checker uses x"])

    def test_a_replayed_checker_covers_what_it_imports(self):
        graph = {"scripts/proofs/ShippedOperations.lean": {"m": "proofs/Middle.lean"},
                 "proofs/Middle.lean": {"r": LITERAL}, LITERAL: {}, "proofs/Other.lean": {}}
        with tempfile.TemporaryDirectory() as empty:
            covered = CHECK["coverage_faults"](graph, {}, set(), {LITERAL}, Path(empty))
            other = CHECK["coverage_faults"](graph, {}, set(), {"proofs/Other.lean"}, Path(empty))
        self.assertNotIn(f"{LITERAL}: no checker imports it", covered)
        self.assertIn("proofs/Other.lean: no checker imports it", other)

    def test_a_job_runs_every_replayed_checker(self):
        scripts = {path.name: path.read_text() for path in (ROOT / "scripts").rglob("*.sh")}
        pending = [path.read_text() for path in (ROOT / ".github/workflows").glob("*.yml")]
        run = set()
        while pending:
            text = pending.pop()
            found = {name for name in scripts if name in text} - run
            run |= found
            pending += [scripts[name] for name in found]
        for checker, script in CHECK["REPLAYED"].items():
            self.assertIn(f"scripts/proofs/{checker}.lean", scripts[script])
            self.assertIn(script, run)

    def test_each_listed_literal_is_in_an_existing_file(self):
        listed = json.loads((ROOT / "scripts/proofs/unchecked-literals.json").read_text())
        entries = [entry for entries in listed.values() for entry in entries]
        self.assertEqual(len(entries), len(set(entries)))
        for entry in entries:
            path, reason = entry.split(": ")
            self.assertRegex(reason, r"^no checker (imports it|uses \S+)$")
            self.assertTrue((ROOT / path).is_file(), path)

    def test_a_driver_ignoring_one_result_fails_even_when_a_sibling_is_checked(self):
        check = CHECK["changed_plan_fault"]
        with tempfile.TemporaryDirectory() as empty:
            root = Path(empty)
            original = root / "helpers"
            original.mkdir()
            before = '{"entrypoint":"transfer","value":7}\n'
            for name in ("transfer", "batch"):
                (original / f"{name}.impact.json").write_text(before)

            def ignores_transfer(lean, name, arguments):
                folder = Path(arguments[0])
                self.assertEqual((folder / "transfer.impact.json").read_text(),
                                 before.replace("transfer", "transfer_changed"))
                self.assertEqual((folder / "batch.impact.json").read_text(), before)
                return name, 0, "", 0

            with mock.patch.dict(check.__globals__, {"run_checker": ignores_transfer}):
                fault = check([], {"helpers": original}, root, ("HelperArtifactReaders", "helpers/transfer"))
            self.assertIn("accepts a changed entrypoint in helpers/transfer.impact.json", fault)
            self.assertEqual((original / "transfer.impact.json").read_text(), before)

    def test_a_counter_driver_without_its_elaboration_check_fails(self):
        with mock.patch.object(subprocess, "run", return_value=SimpleNamespace(returncode=0, stdout="")), \
                self.assertRaisesRegex(RuntimeError, "counter artifact check did not run"):
            CHECK["run_checker"](["lean"], "CounterArtifactReaders", ["artifacts"])

    def test_every_checker_and_exception_is_a_file(self):
        outputs = {name.split("/")[0]: "" for name in CHECK["EMISSIONS"]}
        for name, arguments in CHECK["CHECKERS"].items():
            self.assertTrue((ROOT / f"scripts/proofs/{name}.lean").is_file(), name)
            "".join(arguments).format_map(outputs)
        for name in CHECK["NOT_COMPILED"]:
            self.assertTrue((ROOT / name).is_file(), name)


class Program(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(self.root)
        self.codes = {}
        self.uncompiled = 0
        self.coverage = mock.Mock(return_value=[])
        self.assumed = mock.Mock(return_value=[])
        (self.root / "README.md").touch()
        lean_files = SimpleNamespace(
            TOKEN_FIXTURE="CASE_TOKEN", repository_files=lambda root: [],
            imports=lambda root, files: {}, lean_command=lambda scratch: ["lean"],
            jobs_for=lambda readers, graph: {},
            compile_jobs=lambda *arguments: self.uncompiled)
        for patch in (mock.patch.dict(os.environ), mock.patch.dict(CHECK["main"].__globals__, {
                "ROOT": self.root, "CHECKERS": {"First": (), "Second": ()},
                "load_lean_runner": lambda: lean_files,
                "emit_for": lambda names, scratch, workers: {"token": scratch},
                "run_checker": lambda lean, name, words: (name, self.codes.get(name, 0), "", 0.0),
                "coverage_faults": self.coverage, "assumption_faults": self.assumed})):
            patch.start()
            self.addCleanup(patch.stop)

    def run_program(self, *words):
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["check-literals.py", *words]), \
                redirect_stdout(output), redirect_stderr(output):
            return CHECK["main"](), output.getvalue()

    def test_before_recovery_defers_only_the_positive_deployment_replay(self):
        driver = (ROOT / "scripts/evidence-steps.sh").read_text()
        early = driver.split("  R6-i3)\n", 1)[1].split(";;", 1)[0]
        final = driver.split("  R8-run-review)\n", 1)[1].split(";;", 1)[0]
        self.assertEqual(early.strip(), "proof check-literals --before-host-recovery")
        self.assertEqual(final.strip().splitlines()[0], "proof check-literals")
        self.assertIn("R14", json.loads((ROOT / "scripts/evidence-graph.json").read_bytes())["R8-run-review"]["after"])
        name = "SDKDeploymentReplies"
        self.assertIn(name, CHECK["CHECKERS"])
        names = set(CHECK["CHECKERS"])
        with mock.patch.dict(CHECK["main"].__globals__, CHECKERS=dict.fromkeys(names, ())):
            self.codes[name] = 1
            code, output = self.run_program("--before-host-recovery")
            self.assertEqual(code, 0)
            self.assertIn(name + " waits for R14", output)
            self.assertEqual({n for n in names if "s " + n + ":" in output}, names - {name})
            self.coverage.assert_called_once()
            self.assumed.assert_called_once()
            code, output = self.run_program()
            self.assertEqual(code, 1)
            self.assertEqual({n for n in names if "s " + n + ":" in output}, names)
            self.codes["SDKScalarControl"] = 1
            self.assertEqual(self.run_program("--before-host-recovery")[0], 1)
            error = io.StringIO()
            with mock.patch.object(sys, "argv", ["check-literals.py", "--before-host-recovery", name]), redirect_stderr(error):
                with self.assertRaises(SystemExit) as stopped:
                    CHECK["main"]()
            self.assertEqual(stopped.exception.code, 2)
            self.assertIn("the pre-recovery pass requires the full checker inventory", error.getvalue())

    def test_it_passes_when_every_checker_passes_and_nothing_is_uncovered(self):
        code, output = self.run_program()
        self.assertEqual(code, 0)
        self.assertIn("2 checkers, 0 failed.", output)
        self.coverage.assert_called_once()

    def test_one_failed_checker_fails_the_run(self):
        for name in ("First", "Second"):
            with self.subTest(name=name):
                self.codes = {name: 1}
                code, output = self.run_program()
                self.assertEqual(code, 1)
                self.assertIn("2 checkers, 1 failed.", output)

    def test_a_file_that_does_not_compile_fails_the_run(self):
        self.uncompiled = 1
        self.assertEqual(self.run_program()[0], 1)

    def test_an_uncovered_literal_fails_the_run(self):
        self.coverage.return_value = ["proofs/New.lean: no checker imports it"]
        code, output = self.run_program()
        self.assertEqual(code, 1)
        self.assertIn("proofs/New.lean: no checker imports it", output)

    def test_an_untested_assumption_fails_the_run(self):
        self.assumed.return_value = ["Claim.sound: no checker shows that Json.decode accepts"]
        code, output = self.run_program()
        self.assertEqual(code, 1)
        self.assertIn("Claim.sound: no checker shows that Json.decode accepts", output)

    def test_a_run_of_named_checkers_skips_the_coverage_check(self):
        self.coverage.return_value = ["proofs/New.lean: no checker imports it"]
        code, output = self.run_program("Second")
        self.assertEqual(code, 0)
        self.assertIn("1 checkers, 0 failed.", output)
        self.coverage.assert_not_called()
        self.assumed.assert_not_called()

    def test_a_compiler_that_fails_stops_the_run(self):
        compiler = self.root / ".lake/build/bin/noctium"
        compiler.parent.mkdir(parents=True)
        for code in (0, 1):
            compiler.write_text(f"#!/bin/sh\nexit {code}\n")
            compiler.chmod(0o755)
            if code:
                with self.assertRaisesRegex(subprocess.CalledProcessError, "exit status 1"):
                    CHECK["emit"]("claim", self.root)
            else:
                CHECK["emit"]("claim", self.root)


class RunChecker(unittest.TestCase):
    def test_the_exit_status_and_the_output_of_a_checker_are_kept(self):
        for code in (0, 3):
            name, found, output, _ = CHECK["run_checker"](
                ["/bin/sh", "-c", f"echo said; exit {code}"], "First", [])
            self.assertEqual((name, found, output), ("First", code, "said"))


if __name__ == "__main__":
    unittest.main()
