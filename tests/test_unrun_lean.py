import importlib.util
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/check-unrun-lean.py"
SPEC = importlib.util.spec_from_file_location("check_unrun_lean", SCRIPT)
check = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(check)

WORKFLOW = "jobs:\n  lean:\n    steps:\n      - run: %s\n"


class UnrunLeanTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        subprocess.run(["git", "init", "-q", self.root], check=True)

    def unrun(self, files):
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        found = check.repository_files(self.root)
        graph = check.imports(self.root, {name for name in found if name.endswith(".lean")})
        return check.unrun(self.root, graph), graph

    def unprepared(self, files, prepared):
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.unlink(missing_ok=True)
            if text is not None:
                path.write_text(text)
        return check.unprepared(self.root, prepared)

    def test_new_files_are_found_and_named_or_imported_files_are_not(self):
        sources, _ = self.unrun(
            {
                ".github/workflows/ci.yml": WORKFLOW % (
                    "lean tests/Named.lean && bash scripts/replay.sh && python3 tests/run.py"
                    " && python3 tests/test_pins.py"),
                "scripts/replay.sh": "# tests/Commented.lean\nlake build proofs.Module\n"
                "bash scripts/inner.sh\n",
                "scripts/inner.sh": "lean proofs/Inner.lean\n",
                "tests/run.py": "SOURCE = 'proofs/Tested.lean'\n",
                "tests/test_pins.py": "PINS = {'proofs/Pinned.lean': 1}\n",
                "proofs/Pinned.lean": "",
                "scripts/local.sh": "bash scripts/deeper.sh\nlean tests/Local.lean\n",
                "scripts/deeper.sh": "lean proofs/Deeper.lean\n",
                "proofs/Inner.lean": "",
                "proofs/Tested.lean": "",
                "proofs/Deeper.lean": "",
                "tests/Named.lean": "import tests.Imported\nimport Sibling\n",
                "tests/Imported.lean": "",
                "tests/Sibling.lean": "",
                "tests/Commented.lean": "",
                "tests/Local.lean": "",
                "tests/deep/New.lean": "import Noctium.Frontend\n",
                "proofs/Module.lean": "",
                "proofs/New.lean": "",
                "examples/Other.lean": "",
            }
        )
        self.assertEqual(
            sources,
            [
                "examples/Other.lean",
                "proofs/Deeper.lean",
                "proofs/New.lean",
                "proofs/Pinned.lean",
                "tests/Commented.lean",
                "tests/Local.lean",
                "tests/deep/New.lean",
            ],
        )

    def test_imports_compile_first_under_the_name_each_importer_uses(self):
        sources, graph = self.unrun(
            {
                "tests/User.lean": "import Sibling\n",
                "proofs/User.lean": "import tests.Sibling\n",
                "tests/Sibling.lean": "import examples.Base\n",
                "examples/Base.lean": "",
            }
        )
        base = ("examples.Base", "examples/Base.lean")
        self.assertEqual(
            check.jobs_for(sources, graph),
            {
                ("tests.User", "tests/User.lean"): {("Sibling", "tests/Sibling.lean")},
                ("proofs.User", "proofs/User.lean"): {("tests.Sibling", "tests/Sibling.lean")},
                ("Sibling", "tests/Sibling.lean"): {base},
                ("tests.Sibling", "tests/Sibling.lean"): {base},
                base: set(),
            },
        )

    def test_a_bare_import_finds_a_file_in_the_same_directory(self):
        sources, graph = self.unrun(
            {
                "tests/modules/User.lean": "import Library\n",
                "tests/modules/Library.lean": "",
                "tests/other/Library.lean": "",
            }
        )
        library = "tests/modules/Library.lean"
        self.assertEqual(graph["tests/modules/User.lean"], {"Library": library})
        self.assertIn(("Library", library), check.jobs_for(sources, graph))

    def test_project_libraries_are_local(self):
        libraries = set()
        for parent in ("tests/ReplayPrivate", "tests/ReplayCollections", "examples/Token"):
            library = check.project_library(self.root, parent + "/Contract.lean")
            self.assertEqual(library, check.project_library(self.root, parent + "/Tests.lean"))
            self.assertNotIn(library, libraries)
            libraries.add(library)

    def test_every_library_module_is_built(self):
        files = ["Noctium.lean", "Noctium/A.lean", "Noctium/Deep/B.lean", "Noctium/notes.md"]
        self.assertEqual(check.library_modules(files), ["Noctium.A", "Noctium.Deep.B"])

    def test_selected_sources_must_each_have_a_compile_job(self):
        files = {"tests/First.lean": "", "tests/Second.lean": "import tests.First\n",
                 "proofs/Last.lean": ""}
        _, graph = self.unrun(files)
        jobs = check.jobs_for(list(files), graph)
        for job in jobs:
            with self.subTest(missing=job), mock.patch.object(check, "ROOT", self.root), \
                    mock.patch.object(check, "jobs_for", return_value={k: v for k, v in jobs.items() if k != job}):
                with self.assertRaisesRegex(ValueError, job[1]):
                    check.check_selected(list(files))

    def test_all_selects_named_files_but_not_prepared_ones(self):
        compiled = {"tests/A.lean", "proofs/B.lean", "examples/C.lean", "scripts/proofs/D.lean",
                    "sdk/web/tests/E.lean"}
        files = [*compiled, "runtime/tests/G.lean", *check.PREPARED]
        files.append(check.EXERCISES + "F.lean")
        self.assertEqual(check.every(dict.fromkeys(files, {})), compiled)
        self.assertTrue(all((check.ROOT / name).is_file() for name in check.PREPARED))
        files = check.repository_files(check.ROOT)
        graph = check.imports(check.ROOT, {name for name in files if name.endswith(".lean")})
        needs = {
            name: set(re.findall(r'IO\.getEnv "(\w+)"', (check.ROOT / name).read_text()))
            for name in check.every(graph)
        }
        unmet = {name: names - {check.TOKEN_FIXTURE} for name, names in needs.items()}
        counter = "scripts/proofs/CounterArtifactReaders.lean"
        grammar = "scripts/LanguageKinds.lean"
        self.assertEqual({name: names for name, names in unmet.items() if names},
                         {counter: {"NOCTIUM_COUNTER_ARTIFACTS"}, grammar: {"NOCTIUM_LANGUAGE_SOURCES"}})
        self.assertEqual(
            [line.strip() for line in (check.ROOT / grammar).read_text().splitlines() if "IO.getEnv" in line],
            ['if let some paths ← IO.getEnv "NOCTIUM_LANGUAGE_SOURCES" then'],
        )
        self.assertEqual(
            [line.strip() for line in (check.ROOT / counter).read_text().splitlines() if "IO.getEnv" in line],
            ['if let some dir ← IO.getEnv "NOCTIUM_COUNTER_ARTIFACTS" then checkCounterArtifacts dir'],
        )
        self.assertTrue(list((check.ROOT / check.EXERCISES).glob("*.lean")))

    def unresolved(self, graph, root):
        libraries = ("Noctium", "Lean", "LeanExport", "Std", "Init", "Lake")
        return {
            (name, module)
            for name in check.every(graph)
            for module in check.IMPORT.findall((root / name).read_text())
            if module not in graph[name] and module.split(".")[0] not in libraries
        }

    def test_the_sweep_finds_every_import_of_a_file_it_compiles_alone(self):
        files = check.repository_files(check.ROOT)
        graph = check.imports(check.ROOT, {name for name in files if name.endswith(".lean")})
        self.assertEqual(self.unresolved(graph, check.ROOT), set())
        _, graph = self.unrun({"tests/exercises/New.lean": "import LooseQuota\n",
                               "tests/exercises/start/LooseQuota.lean": ""})
        self.assertEqual(self.unresolved(graph, self.root), {("tests/exercises/New.lean", "LooseQuota")})

    def test_a_prepared_file_needs_a_job_that_still_compiles_it(self):
        workflow = "jobs:\n  lean:\n    steps:\n      - run: %s\n"
        outer, inner, source = "scripts/all.sh", "scripts/replay.sh", "tests/Prepared.lean"
        good = {
            ".github/workflows/ci.yml": workflow % f"bash {outer}",
            outer: f"bash {inner}\n",
            inner: f"lean {source}\n",
        }
        entry = {source: ("ci:lean", inner)}
        self.assertEqual(self.unprepared(good, entry), [])
        direct = {".github/workflows/ci.yml": workflow % f"lean {source}"}
        self.assertEqual(self.unprepared(direct, {source: ("ci:lean", None)}), [])
        for changed, prepared, reason in [
            ({}, {source: ("ci:gone", inner)}, "no workflow has the job ci:gone"),
            ({outer: "true\n"}, entry, f"the job ci:lean does not run {inner}"),
            ({outer: f"# bash {inner}\n"}, entry, f"the job ci:lean does not run {inner}"),
            ({inner: None}, entry, f"the job ci:lean does not run {inner}"),
            ({inner: f"# lean {source}\n"}, entry, f"{inner} does not name it"),
            ({}, {source: ("ci:lean", None)}, "ci:lean does not name it"),
        ]:
            with self.subTest(reason=reason, changed=changed):
                found = self.unprepared(good | changed, prepared)
                self.assertEqual(found, [f"{source}: {reason}"])

    def test_every_prepared_file_of_this_repository_has_its_job(self):
        self.assertEqual(check.unprepared(check.ROOT, check.PREPARED), [])

    def test_the_check_stops_when_a_prepared_file_has_no_job(self):
        lost = {"tests/EffectCallInventory.lean": ("ci:gone", None)}
        with (mock.patch.object(check, "PREPARED", lost),
              mock.patch.object(sys, "argv", ["", "--list"]),
              self.assertRaisesRegex(SystemExit, "no workflow has the job ci:gone")):
            check.main()

    def test_no_run_selects_a_prepared_file(self):
        for flags in ([], ["--all"]):
            command = [sys.executable, "-B", str(SCRIPT), "--list", *flags]
            listed = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            with self.subTest(flags=flags):
                self.assertIn("proofs/", listed)
                self.assertEqual(set(check.PREPARED) & set(listed.split()), set())

    def test_expected_errors_must_match_one_for_one(self):
        one = "tests/A.lean:1:0: error: first\n  detail\n"
        two = one + "tests/A.lean:3:0: error(lean.unknown): second\n"
        self.assertIsNone(check.problem("tests/A.lean", 0, "", []))
        self.assertIsNone(check.problem("tests/A.lean", 1, two, ["first", "second"]))
        for code, output, errors in [
            (1, one, []),
            (124, "no result", []),
            (0, "", ["first"]),
            (1, two, ["first"]),
            (1, one, ["first", "second"]),
            (1, two, ["second", "first"]),
            (1, one, ["other"]),
            (124, "no result", ["first"]),
        ]:
            with self.subTest(code=code, errors=errors):
                self.assertIsNotNone(check.problem("tests/A.lean", code, output, errors))

    def test_documented_cell_warnings_match_the_fixture_list(self):
        guide = check.ROOT / "docs/development/uninitialized-cells.md"
        table = guide.read_text().split("| Contract | Cells |")[1]
        documented = [
            (name.removesuffix(" (exercise starter)"), cell)
            for name, cells in re.findall(r"^\| ([\w. ()]+) \| ([\w, ]+) \|$", table, re.MULTILINE)
            for cell in cells.split(", ")
        ]
        self.assertCountEqual(documented, [pair for pairs in check.CELL_WARNINGS.values() for pair in pairs])

    def cell_warnings(self, *cells):
        return "".join(
            f"tests/ImplicitDefaults.lean:9:0: warning: contract 'ImplicitDefaults' reads cell '{cell}', "
            "but no constructor initializes it and no entrypoint writes it. Fresh deployments keep the default value.\n"
            for cell in cells
        )

    def test_missing_cell_warning(self):
        source = "tests/ImplicitDefaults.lean"
        self.assertIsNone(check.problem(source, 0, self.cell_warnings("amount", "enabled"), []))
        self.assertIsNotNone(check.problem(source, 0, "", []))
        self.assertIsNotNone(check.problem(source, 0, self.cell_warnings("amount"), []))

    def test_extra_cell_warning(self):
        output = self.cell_warnings("amount", "enabled", "enabled")
        self.assertIsNotNone(check.problem("tests/ImplicitDefaults.lean", 0, output, []))
        self.assertIsNotNone(check.problem("examples/ImplicitDefaults.lean", 0,
                                           self.cell_warnings("amount", "enabled"), []))

    def test_changed_cell_warning(self):
        for cells in [("amount", "other"), ("enabled", "amount")]:
            with self.subTest(cells=cells):
                self.assertIsNotNone(check.problem("tests/ImplicitDefaults.lean", 0, self.cell_warnings(*cells), []))

    def test_a_warning_is_a_wrong_result(self):
        unused = "tests/A.lean:4:2: warning: This simp argument is unused:\n  foo\n"
        named = "tests/A.lean:4:2: warning(lean.unusedName): unused\n"
        for output in (unused, named, "info: x\n" + unused):
            for source in ("tests/A.lean", "tests/Verification.lean", "tests/proof-corpus/negatives/Claim.lean"):
                with self.subTest(source=source, output=output):
                    self.assertIsNotNone(check.problem(source, 0, output, []))

    def test_expected_failure_still_rejects_warnings(self):
        output = "tests/A.lean:1:0: error: first\ntests/A.lean:2:0: warning: other\n"
        self.assertIsNotNone(check.problem("tests/A.lean", 1, output, ["first"]))

    def test_only_unfinished_files_may_leave_a_proof_open(self):
        output = f"tests/A.lean:4:2: warning: {check.OPEN_PROOF}\n"
        self.assertIsNotNone(check.problem("proofs/A.lean", 0, output, []))
        self.assertIsNotNone(check.problem("tests/exercises/start/New.lean", 0, output, []))
        for name, count in check.OPEN_PROOFS.items():
            self.assertTrue((check.ROOT / name).is_file())
            self.assertIsNone(check.problem(name, 0, output * count, []))
            for wrong in (output * (count - 1), output * (count + 1),
                          output * count + "tests/A.lean:5:2: warning: unused\n"):
                with self.subTest(name=name, wrong=wrong):
                    self.assertIsNotNone(check.problem(name, 0, wrong, []))


if __name__ == "__main__":
    unittest.main()
