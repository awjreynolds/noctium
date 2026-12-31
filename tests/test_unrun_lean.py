import contextlib
import io
import importlib.util
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest import mock


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/check-unrun-lean.py"
SPEC = importlib.util.spec_from_file_location("check_unrun_lean", SCRIPT)
check = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(check)
ROOT = check.ROOT
CRASHES = [
    "noctium: error: Lean stopped with exit code 139 in 'A.lean'.",
    "noctium: error: tests failed in A/Tests.lean (Lean exit 139)",
    "noctium: error: tests failed in A/Tests.lean (Lean exit 2)",
    "lean failed with SIGSEGV",
    "noctium failed with exit 139",
]
REFUSALS = [
    "noctium: error: tests failed in A/Tests.lean (Lean exit 1)",
    "noctium failed with exit 1",
    "tsc failed with exit 2",
]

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

    def test_shell_callers(self):
        files = {
            ".github/workflows/ci.yml": WORKFLOW % "bash tests/first.sh",
            "tests/first.sh": "source tests/refused.sh\n# bash tests/package-reuse.sh\n",
            "tests/refused.sh": "",
            "scripts/runner.sh": "./tests/second.sh\n",
            "tests/second.sh": "",
            "scripts/runner.py": 'subprocess.run(["bash", "tests/third.sh"], check=True)\n',
            "tests/third.sh": "",
            "tests/package-reuse.sh": "echo tests/package-reuse.sh\n",
            "README.md": "bash tests/package-reuse.sh\n",
        }
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        with (contextlib.chdir(self.root), mock.patch.object(check, "ROOT", self.root),
              mock.patch.object(sys, "argv", ["", "--shell"]), contextlib.redirect_stderr(io.StringIO()) as err):
            self.assertEqual(check.main(), 1)
            self.assertEqual(err.getvalue(), "tests/package-reuse.sh: no caller\n")
            (self.root / "tests/first.sh").write_text("source tests/refused.sh\nbash tests/package-reuse.sh\n")
            self.assertEqual(check.main(), 0)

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

    LEGAL = (
        "module\n\n"
        "import  examples.TwoSpaces\n"
        "public meta import   tests.PublicMeta\n"
        "  meta import all Indented -- why\n"
        "import/- why -/examples.«Quoted-name»\n"
        "import\n  proofs.NextLine\n"
        "public import  Noctium.Core\n"
        "import   Noctium.Deep.B\n"
        "import Lean\n\n"
        "/-\nimport examples.InComment\n-/\n"
    )

    def test_each_legal_import_is_followed(self):
        local = {
            "examples.TwoSpaces": "examples/TwoSpaces.lean",
            "tests.PublicMeta": "tests/PublicMeta.lean",
            "Indented": "tests/Indented.lean",
            "examples.Quoted-name": "examples/Quoted-name.lean",
            "proofs.NextLine": "proofs/NextLine.lean",
        }
        files = dict.fromkeys([*local.values(), "examples/InComment.lean"], "")
        _, graph = self.unrun({"tests/User.lean": self.LEGAL, **files})
        self.assertEqual(graph["tests/User.lean"], local)
        jobs = check.jobs_for(["tests/User.lean"], graph)
        self.assertEqual(jobs[("tests.User", "tests/User.lean")], set(local.items()))
        self.assertEqual(set(jobs), {("tests.User", "tests/User.lean"), *local.items()})
        with mock.patch.object(check, "ROOT", self.root):
            modules = check.imported_modules({source for _, source in jobs})
        self.assertEqual(modules, ["Noctium.Core", "Noctium.Deep.B"])

    def test_an_import_that_lean_does_not_read_is_refused(self):
        for text, reason in [
            ("import examples.Tab\t\n", "tabs are not allowed"),
            ("public import examples.NoModule\n", "cannot use 'public'"),
            ("import 5\n", "expected identifier"),
        ]:
            with self.subTest(text=text), self.assertRaisesRegex(
                    ValueError, rf"tests/Bad\.lean:1:\d+: .*{reason}"):
                self.unrun({"tests/Bad.lean": text})

    def test_an_incomplete_answer_of_lean_is_refused(self):
        (self.root / "A.lean").write_text("")
        answer = '{"errors": [], "result": {"imports": []}}'
        for commands, reason in [
            (f"echo '{{\"imports\": [{answer}]}}'\nexit 0\n", None),
            (f"echo '{{\"imports\": [{answer}]}}'\nkill -SEGV $$\n", "exit code -11"),
            ("echo '{\"imports\": []}'\nexit 0\n", "answered for 0 of 1 files"),
        ]:
            self.lean_that(commands)
            path = os.pathsep.join([str(self.root), os.environ["PATH"]])
            with self.subTest(reason=reason), mock.patch.dict(os.environ, {"PATH": path}):
                if reason is None:
                    self.assertEqual(check.read_imports(self.root, ["A.lean"]), {"A.lean": ()})
                    continue
                with self.assertRaisesRegex(ValueError, reason):
                    check.read_imports(self.root, ["A.lean"])

    def test_an_import_that_a_tab_hides_from_the_reader_fails_in_lean(self):
        for text in ("import\texamples.Tab\n", "import \texamples.Tab\n"):
            with self.subTest(text=text), mock.patch.dict(os.environ, {"LEAN_PATH": ""}):
                (self.root / "Tab.lean").write_text(text)
                source = str(self.root / "Tab.lean")
                run = subprocess.run(["lean", source], cwd=ROOT, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True)
                self.assertIn("tabs are not allowed", run.stdout)
                self.assertIsNotNone(check.problem(source, run.returncode, run.stdout, []))

    def test_a_missing_local_module_stops_the_run_before_it_starts(self):
        source = "tests/SweepMissingImport.lean"
        (ROOT / source).write_text("import  examples.NotHere\n")
        self.addCleanup((ROOT / source).unlink)
        with self.assertRaisesRegex(SystemExit, f"{source} imports examples.NotHere"):
            self.main(source)

    def test_the_code_rules_read_the_same_imports_as_lean(self):
        files = [name for name in check.repository_files(ROOT) if name.endswith(".lean")]
        read = runpy.run_path(str(ROOT / "scripts/lean_imports.py"))["read"]
        with mock.patch.object(sys, "path", [str(ROOT / "scripts"), *sys.path]):
            from code_rules.lean_coupling import imports
        ours = {name: [] for name in files}
        for name, line, module in imports(ROOT, files):
            self.assertGreater(line, 0)
            ours[name].append(module)
        lean = {name: list(modules) for name, modules in read(ROOT, files).items()}
        self.assertEqual({name: (ours[name], lean[name]) for name in files
                          if ours[name] != lean[name]}, {})
        (self.root / "User.lean").write_text(self.LEGAL)
        self.assertEqual([module for _, _, module in imports(self.root, ["User.lean"])],
                         list(read(self.root, ["User.lean"])["User.lean"]))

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

    def required_variables(self, text):
        """Return the variables that a Lean file reads in another form than as an option."""
        option = r'if let some \w+ (?:← |:= ← )IO\.getEnv "\w+"|\(← IO\.getEnv "\w+"\)'
        return set(re.findall(r'IO\.getEnv "(\w+)"', re.sub(option, "", text)))

    def test_a_required_variable_is_found_in_every_form(self):
        for line in ('if let some a ← IO.getEnv "A" then', 'if let some a := ← IO.getEnv "A" then',
                     'let a := (← IO.getEnv "A").getD "x"', 'if (← IO.getEnv "A").isSome then'):
            self.assertEqual(self.required_variables(line), set(), line)
        for line in ('let some a ← IO.getEnv "A" | throw (IO.userError "no")', 'let a ← IO.getEnv "A"',
                     'let some a ← IO.getEnv "A"\n    | return', 'if let some b ← IO.getEnv "B" then\nlet some a ← IO.getEnv "A"'):
            self.assertEqual(self.required_variables(line), {"A"}, line)

    def test_all_selects_named_files_but_not_prepared_ones(self):
        compiled = {"tests/A.lean", "proofs/B.lean", "examples/C.lean", "scripts/proofs/D.lean",
                    "sdk/web/tests/E.lean", "runtime/tests/G.lean", "site/H.lean", "docs/I.lean"}
        files = [*compiled, *check.PREPARED, *check.LOCAL]
        files.append(check.EXERCISES + "F.lean")
        self.assertEqual(check.every(dict.fromkeys(files, {})), compiled)
        self.assertTrue(all((check.ROOT / name).is_file() for name in check.PREPARED))
        files = check.repository_files(check.ROOT)
        graph = check.imports(check.ROOT, {name for name in files if name.endswith(".lean")})
        for name in sorted(check.every(graph)):
            self.assertEqual(self.required_variables((check.ROOT / name).read_text()) - {check.TOKEN_FIXTURE}, set(),
                             f"{name} cannot compile alone. Read the variable as an option, or add the file to PREPARED")
        self.assertTrue(list((check.ROOT / check.EXERCISES).glob("*.lean")))

    def test_every_lean_file_of_this_repository_is_compiled(self):
        targets = {"Main.lean", "Noctium.lean", "NoctiumMain.lean", "lakefile.lean"}
        lean = {name for name in check.repository_files(check.ROOT) if name.endswith(".lean")}
        swept = check.every(dict.fromkeys(lean, {}))
        separate = check.separate_jobs(lean)
        library = {name for name in lean if name.startswith("Noctium/")}
        self.assertEqual(sorted(lean - swept - separate.keys() - library - targets), [])
        exercises = (check.ROOT / "tests/exercises/check_exercises.py").read_text()
        self.assertEqual([name for name, job in separate.items()
                          if job == check.EXERCISE_JOB and name not in exercises], [])

    def test_the_sweep_finds_every_import_of_a_file_it_compiles_alone(self):
        files = check.repository_files(check.ROOT)
        lean = {name for name in files if name.endswith(".lean")}
        graph = check.imports(check.ROOT, lean)
        self.assertEqual(check.imports(check.ROOT, lean, check.named_imports), graph)
        self.assertEqual(check.unresolved(check.ROOT, graph, check.every(graph)), [])
        _, graph = self.unrun({"tests/exercises/New.lean": "import LooseQuota\n",
                               "tests/exercises/start/LooseQuota.lean": ""})
        self.assertEqual(check.unresolved(self.root, graph, set(graph)), [
            "tests/exercises/New.lean imports LooseQuota, which is no file here"])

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

    def test_a_local_file_runs_in_evidence_and_in_no_workflow_but_the_one_by_hand(self):
        source, script = "proofs/Slow.lean", "scripts/replay.sh"
        workflow = "jobs:\n  lean:\n    steps:\n      - run: %s\n"
        good = {
            ".github/workflows/ci.yml": workflow % f"bash {script}",
            script: f"lean {source}\n",
            check.EVIDENCE: f'bash "$P/replay.sh" --kernel "$work"\n',
        }
        for changed, reason in [
            ({}, None),
            ({script: "true\n"}, f"{script} does not name it"),
            ({check.EVIDENCE: 'bash "$P/replay.sh" "$work"\n'},
             f"no evidence step passes --kernel to {script}"),
            ({".github/workflows/ci.yml": workflow % f"bash {script} --kernel"},
             f"a workflow passes --kernel to {script}"),
            ({".github/workflows/long-checks.yml": workflow % f"bash {script} --kernel"}, None),
        ]:
            with self.subTest(reason=reason):
                for name, text in (good | changed).items():
                    path = self.root / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(text)
                found = check.misplaced(self.root, {source: (script, "--kernel")})
                self.assertEqual(found, [f"{source}: {reason}"] if reason else [])

    def test_a_local_file_whose_script_takes_no_option(self):
        source, script = "tests/Slow.lean", "scripts/replay.sh"
        workflow = "jobs:\n  lean:\n    steps:\n      - run: %s\n"
        good = {
            ".github/workflows/ci.yml": workflow % "lake build",
            script: f"lean {source}\n",
            check.EVIDENCE: 'bash "$P/replay.sh"\n',
        }
        for changed, reason in [
            ({}, None),
            ({check.EVIDENCE: 'bash "$P/other-replay.sh"\n'}, f"no evidence step runs {script}"),
            ({".github/workflows/ci.yml": workflow % f"bash {script}"}, f"a workflow runs {script}"),
        ]:
            with self.subTest(reason=reason):
                for name, text in (good | changed).items():
                    path = self.root / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(text)
                found = check.misplaced(self.root, {source: (script, "")})
                self.assertEqual(found, [f"{source}: {reason}"] if reason else [])

    def test_every_local_file_of_this_repository_stays_local(self):
        self.assertEqual(check.misplaced(check.ROOT, check.LOCAL), [])
        for script in {script for script, _ in check.LOCAL.values()}:
            self.assertNotIn("scripts/check-unrun-lean.py", (check.ROOT / script).read_text(),
                             f"{script}: check-unrun-lean.py refuses the local files")

    def test_no_hosted_file_imports_a_local_one(self):
        files = check.repository_files(check.ROOT)
        graph = check.imports(check.ROOT, {name for name in files if name.endswith(".lean")})
        compiled = {source for _, source in check.jobs_for(sorted(check.every(graph)), graph)}
        self.assertEqual(compiled & check.LOCAL.keys(), set())
        proofs = {name for name in graph if name.startswith("proofs/")}
        self.assertEqual(set(check.hosted_proofs(check.ROOT)), proofs - check.LOCAL.keys())
        target = (check.ROOT / "scripts/proofs/check-lake-target.py").read_text()
        self.assertIn('proofs = runner["hosted_proofs"](ROOT)', target)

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
                self.assertEqual({*check.PREPARED, *check.LOCAL} & set(listed.split()), set())

    def records(self, division):
        sources, parts = sum(division, []), len(division)
        for part, own in enumerate(division, 1):
            self.enterContext(mock.patch.object(check, "RESULTS", set(sources)))
            self.enterContext(mock.patch.object(check, "PEAKS", {name: 100 + len(name) for name in sources}))
            check.record_part(own, part, parts, self.root / f"{part}.json")

    def test_a_slow_file_gets_its_own_part(self):
        timings = json.loads((ROOT / "scripts/lean-file-seconds.json").read_text())
        self.assertTrue(all(type(value) is int and value > 1 for value in timings.values()))
        slow = max(timings, key=timings.get)
        fast = [f"tests/New{index}.lean" for index in range(10)]
        graph = {name: {} for name in [slow, *fast]}
        self.assertEqual(check.divided(list(graph), graph, 2), [[slow], fast])

    def test_prebuilt_parts_refuse_to_rebuild(self):
        with (mock.patch.dict(os.environ, {"NOCTIUM_LEAN_PREBUILT": "1"}),
              mock.patch.object(subprocess, "run") as run):
            check.build_library(["Noctium.Field"])
            run.assert_called_once_with(["lake", "--no-build", "build", "--wfail", "--log-level=warning",
                                         "Noctium:shared", "Noctium.Field"], check=True)

    def test_the_parts_hold_every_lean_file_once(self):
        sources = [f"tests/F{index:02}.lean" for index in range(20)]
        shared = {f"proofs.S{index}": f"proofs/S{index}.lean" for index in range(5)}
        graph = {name: dict([list(shared.items())[index % 5]]) for index, name in enumerate(sources)}
        graph |= {name: {} for name in shared.values()}
        for parts in range(1, 23):
            division = check.divided(sources, graph, parts)
            self.assertEqual((len(division), sorted(sum(division, []))), (parts, sources))
        largest = max(len(check.jobs_for(own, graph)) for own in check.divided(sources, graph, 5))
        self.assertEqual(largest, 5)
        one = {name: {"proofs.S0": "proofs/S0.lean"} for name in sources} | {"proofs/S0.lean": {}}
        self.assertEqual([len(own) for own in check.divided(sources, one, 4)], [5, 5, 5, 5])
        division = check.divided(sources, graph, 3)
        self.records(division)
        found, problems = check.joined(division, self.root)
        self.assertEqual((sorted(found), problems), (sources, []))

    def test_every_fault_of_a_part_is_named(self):
        sources = [f"tests/F{index}.lean" for index in range(7)]
        division = [sources[:3], sources[3:5], sources[5:]]
        self.records(division)
        good = json.loads((self.root / "2.json").read_text())
        first = next(iter(good["files"]))
        for change, reason in (
            (lambda r: r["files"].pop(first), f"part 2: not checked: {first}"),
            (lambda r: r["files"][first].update(right=False), f"part 2: wrong: {first}"),
            (lambda r: r["files"][first].update(right=1), f"part 2: wrong: {first}"),
            (lambda r: r["files"].update({"tests/F0.lean": good["files"][first]}), "part 2: no file of this part: tests/F0.lean"),
            (lambda r: r.update(part=1), "part 2: a record of part 1 of 3"),
            (lambda r: r.update(parts=4), "part 2: a record of part 2 of 4"),
        ):
            record = json.loads(json.dumps(good))
            change(record)
            (self.root / "2.json").write_text(json.dumps(record))
            with self.subTest(reason=reason):
                self.assertEqual(check.joined(division, self.root)[1], [reason])
        (self.root / "2.json").unlink()
        self.assertEqual(check.joined(division, self.root)[1], ["part 2: no record"])

    def test_the_peak_belongs_to_one_process(self):
        large = [sys.executable, "-c", "x = bytearray(200 * 2**20); print(len(x))"]
        code, text, peak = check.measured(large, dict(os.environ))
        self.assertEqual((code, text), (0, f"{200 * 2**20}\n"))
        self.assertGreater(peak, 190)
        self.assertLess(check.measured([sys.executable, "-c", "print(1)"], dict(os.environ))[2], 150)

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

    def lean_that(self, commands):
        program = self.root / "lean"
        program.write_text("#!/usr/bin/env bash\n" + commands)
        program.chmod(0o755)
        return [str(program)]

    def compiled(self, commands):
        with mock.patch.dict(os.environ, {"LEAN_PATH": ""}):
            lean = self.lean_that(commands)
            return check.compile_file(lean, "tests.A", "tests/A.lean", self.root)[:2]

    def test_a_crash_is_a_wrong_result_also_after_the_expected_errors(self):
        errors = "echo 'tests/A.lean:1:0: error: first'\n"
        code, output = self.compiled(errors + "exit 1\n")
        self.assertIsNone(check.problem("tests/A.lean", code, output, ["first"]))
        for crash, reason in [
            ("kill -SEGV $$\n", "did not finish: crashed with SIGSEGV"),
            ("kill -ABRT $$\n", "did not finish: crashed with SIGABRT"),
            ("exit 139\n", "did not finish: crashed with SIGSEGV"),
            ("exit 2\n", "did not finish: exit code 2"),
        ]:
            for printed, expected in [("", []), (errors, []), (errors, ["first"])]:
                with self.subTest(crash=crash, printed=printed, expected=expected):
                    code, output = self.compiled(printed + crash)
                    wrong = check.problem("tests/A.lean", code, output, expected)
                    self.assertTrue(wrong and wrong.startswith(reason), wrong)
        self.assertIn("timeout", check.problem("tests/A.lean", check.TIMED_OUT, "", []))

    def test_a_crash_fails_the_whole_sweep(self):
        expected = {"tests/A.lean": {"errors": ["first"]}}
        errors = "echo 'tests/A.lean:1:0: error: first'\n"
        for end, failures in [("exit 1\n", 0), ("kill -SEGV $$\n", 1)]:
            with self.subTest(end=end), mock.patch.dict(os.environ, {"LEAN_PATH": ""}):
                jobs = {("tests.A", "tests/A.lean"): set()}
                lean = self.lean_that(errors + end)
                self.enterContext(mock.patch.object(check, "WRONG", set()))
                self.assertEqual(check.compile_jobs(lean, jobs, expected, 1, self.root), failures)
                self.assertEqual(bool(check.WRONG), failures > 0)

    def refused(self, commands, apart=False):
        lean, = self.lean_that(commands)
        logs = ["out", "err" if apart else "out"]
        script = 'set -euo pipefail\nsource "$1"\nshift\nrefused "$@"\necho held\n'
        helper = str(check.ROOT / "tests/refused.sh")
        run = subprocess.run(["bash", "-c", script, "bash", helper, *logs, lean],
                             cwd=self.root, capture_output=True, text=True)
        return run.returncode, run.stdout, run.stderr

    def test_the_shell_helper_takes_only_exit_code_1_for_a_refusal(self):
        for apart in (False, True):
            self.assertEqual(self.refused("echo why >&2\nexit 1\n", apart), (0, "held\n", ""))
            for end, status in [("exit 0\n", 0), ("exit 2\n", 2), ("kill -SEGV $$\n", 139)]:
                with self.subTest(end=end, apart=apart):
                    code, output, errors = self.refused("echo why >&2\n" + end, apart)
                    self.assertEqual((code, output), (1, ""))
                    self.assertIn("why\n", errors)
                    self.assertIn(f"expected a refusal with exit code 1, got {status}:", errors)

    def python_helper(self, code, out, errors):
        refused = runpy.run_path(str(ROOT / "tests/refused.py"))["refused"]
        return refused(subprocess.CompletedProcess([], code, out, errors))

    def javascript_helper(self, code, out, errors):
        run = {"status": code if code >= 0 else None, "stdout": out, "stderr": errors}
        program = ("const { refused } = await import(process.argv[1]);"
                   "try { refused(JSON.parse(process.argv[2]), 'why') }"
                   " catch (error) { if (error.code !== 'ERR_ASSERTION') throw error;"
                   " process.exit(1) }")
        done = subprocess.run(["node", "--input-type=module", "-e", program,
                               str(ROOT / "tests/refused.mjs"), json.dumps(run)],
                              capture_output=True, text=True)
        self.assertEqual(done.stderr, "")
        return done.returncode == 0

    def shell_helper(self, code, out, errors):
        for name, text in (("out-text", out), ("err-text", errors)):
            (self.root / name).write_text(text)
        end = f"exit {code}" if code >= 0 else f"kill -{-code} $$"
        return self.refused(f"cat out-text\ncat err-text >&2\n{end}\n", True)[0] == 0

    def test_each_helper_sees_a_crash_that_noctium_reports(self):
        for helper in (self.shell_helper, self.python_helper, self.javascript_helper):
            for code in (0, 2, 139, -11):
                with self.subTest(helper=helper.__name__, code=code):
                    self.assertFalse(helper(code, "why\n", ""))
            for line in ["", *REFUSALS]:
                with self.subTest(helper=helper.__name__, line=line):
                    self.assertTrue(helper(1, "why\n", line + "\n"))
                    self.assertTrue(helper(1, "why\n" + line + "\n", ""))
            for line in CRASHES:
                with self.subTest(helper=helper.__name__, line=line):
                    self.assertFalse(helper(1, "why\n", line + "\n"))
                    self.assertFalse(helper(1, "why\n" + line + "\n", ""))

    def test_our_programs_still_report_a_crash_in_words_that_the_helpers_know(self):
        source = (ROOT / "Noctium/Cli.lean").read_text()
        self.assertIn("Lean stopped with exit code {result.exitCode}", source)
        self.assertIn("(Lean exit {result.exitCode})", source)
        report = (ROOT / "scripts/project-report.ts").read_text()
        self.assertIn('" failed with " + (signal ?? "exit " + status)', report)

    def main(self, *arguments):
        with (mock.patch.object(check, "check", return_value=0) as called,
              mock.patch.object(sys, "argv", ["", *arguments])):
            self.assertEqual(check.main(), 0)
        return called.call_args.args

    def test_named_files_are_compiled_with_their_imports_and_nothing_else(self):
        jobs, _, _, modules = self.main("tests/ReuseFree.lean")
        self.assertEqual({source for _, source in jobs}, {
            "tests/ReuseFree.lean", "examples/BoundedScalars.lean",
            "examples/openzeppelin/ConfidentialToken.lean"})
        self.assertIn("Noctium.Verification.ReuseEvaluator", modules)
        self.assertTrue(all(name.split(".")[0] == "Noctium" for name in modules))
        self.assertLess(len(modules), len(self.main()[3]))

    def test_a_proof_outside_the_search_roots_names_a_working_location(self):
        with self.assertRaisesRegex(SystemExit, "tests/MyContract/Proof.lean"):
            self.main("build/experiments/OptOut/Proof.lean")

    def test_a_file_that_cannot_be_compiled_alone_is_refused(self):
        for name in ("tests/Missing.lean", *check.PREPARED, *check.LOCAL):
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, re.escape(name)):
                self.main(name)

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
