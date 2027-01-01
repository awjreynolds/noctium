"""Check that the Compact comparison runner refuses programs that show no comparison."""

from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
RUNNER = runpy.run_path(str(ROOT / "scripts/run-compact-comparisons.py"))
IMPORTS = """import assert from 'node:assert/strict';
import { execFileSync, spawn, spawnSync } from 'node:child_process';
import { writeFileSync } from 'node:fs';
import { once } from 'node:events';
const [compactc, runtime, results] = process.argv.slice(2);
assert.match(execFileSync(compactc, ['--version'], { encoding: 'utf8' }), /^0/);
"""
COMPILE = "const output = execFileSync(compactc, ['--skip-zk', 'A.compact', 'out'], " \
    "{ encoding: 'utf8' });\n"
SPAWN = "const done = spawnSync(compactc, ['--skip-zk', 'A.compact', 'out'], " \
    "{ encoding: 'utf8' });\nassert.equal(done.status, 0);\n"
WAIT = "const [status] = await once(spawn(compactc, ['A.compact', 'out']), 'close');\n" \
    "assert.equal(status, 0);\n"
PRINT = "console.log('matched');\n"


class Programs(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)
        self.compiler = self.directory / "compactc"
        self.compiler.write_text('#!/bin/sh\necho "0.38.0 $*"\n')
        self.compiler.chmod(0o755)

    def outcome(self, body, kind="run", detail=None, name="program.mjs",
                imports=IMPORTS):
        program = self.directory / name
        program.write_text(imports + body)
        with patch.dict(RUNNER["run_program"].__globals__, PROGRAMS=self.directory):
            return RUNNER["run_program"](program, (self.compiler, self.directory), (kind, detail))

    def test_a_comparison_after_a_compile_passes(self):
        for body in (COMPILE + "assert.equal(output, '0.38.0 --skip-zk A.compact out\\n');\n",
                     SPAWN + "assert.match(done.stdout, /A.compact/);\n",
                     WAIT + "await assert.rejects(async () => { throw new Error('refused'); });\n"):
            with self.subTest(body=body):
                found, output, counts, *_ = self.outcome(body + PRINT)
                self.assertIsNone(found, output)
                self.assertEqual(counts["compared"], 1 + counts["statusChecks"])

    def test_promisified_compiler_counts_only_source_builds(self):
        body = """import { execFile } from 'node:child_process';
import { promisify } from 'node:util';
const start = promisify(execFile);
await start(compactc, ['--version']);
await start('/bin/echo', ['B.compact']);
"""
        self.assertEqual(self.outcome(body + "assert.ok(true);\n" + PRINT).problem,
                         "compiled no Compact source")
        body += "const { stdout } = await start(compactc, ['A.compact', 'out']);\n"
        self.assertEqual(self.outcome(body + PRINT).problem, "compared nothing")
        result = self.outcome(body + "assert.match(stdout, /A.compact/);\n" + PRINT)
        self.assertIsNone(result.problem, result.output)
        self.assertEqual(result.counts, dict(compiled=1, compared=1, statusChecks=0,
                                             sources=["A.compact"]))

    def test_a_program_without_a_comparison_fails(self):
        for body, message in (
                (PRINT, "compiled no Compact source"),
                ("assert.equal(1, 1);\n" + PRINT, "compiled no Compact source"),
                (COMPILE.replace("compactc", "'/bin/echo'") + "assert.ok(output);\n" + PRINT,
                 "compiled no Compact source"),
                (COMPILE + PRINT, "compared nothing"),
                ("assert.equal(1, 1);\n" + COMPILE + PRINT, "compared nothing"),
                (SPAWN + PRINT, "compared nothing"),
                (SPAWN + SPAWN.replace("done", "again") + PRINT, "compared nothing"),
                (COMPILE + "assert.ok(output);\n", "printed no result"),
                (COMPILE + "assert.ok(output);\nprocess.kill(process.pid, 'SIGKILL');\n",
                 "exited with -9"),
                (COMPILE + "assert.ok(output);\nprocess.reallyExit(0);\n", "gave no counts")):
            with self.subTest(body=body):
                self.assertEqual(self.outcome(body)[0], message)

    def test_a_changed_expected_value_fails(self):
        found, output, *_ = self.outcome(COMPILE + "assert.equal(output, 'other');\n" + PRINT)
        self.assertEqual(found, "exited with 1")
        self.assertIn("other", output)

    def test_a_results_file_counts_as_the_result(self):
        body = COMPILE + "assert.ok(output);\n"
        write = "writeFileSync(results, '{}');\n"
        self.assertIsNone(self.outcome(body + write, kind="runWithResults")[0])
        self.assertEqual(self.outcome(body + PRINT, kind="runWithResults")[0], "printed no result")

    def test_a_program_that_does_not_end_fails(self):
        endless = "setInterval(() => {}, 1000);\n"
        for kind, limits in (("run", {"TIMEOUT_SECONDS": 1}),
                             ("slow", {"SLOW_TIMEOUT_SECONDS": 1})):
            with (self.subTest(kind=kind),
                  patch.dict(RUNNER["run_program"].__globals__, limits)):
                self.assertEqual(self.outcome(endless, kind)[0], "gave no result in 1 s")

    def test_a_contract_is_compiled_before_its_program(self):
        assertions = "import assert from 'node:assert/strict';\n"
        for body in ("assert.match(process.argv[2], /compact$/);\n",
                     "assert.match(process.argv[2], /^0.38.0/);\n// './compact/contract'\n"):
            with self.subTest(body=body):
                found, output, *_ = self.outcome(body + PRINT, "compiled", "A.compact",
                                                   imports=assertions)
                self.assertIsNone(found, output)
        found = self.outcome(PRINT, "compiled", "A.compact", imports="")[0]
        self.assertEqual(found, "compared nothing")
        self.compiler.write_text("#!/bin/sh\necho 'Exception: line 3' >&2\nexit 255\n")
        found, output, *_ = self.outcome("", "compiled", "A.compact", imports="")
        self.assertEqual(found, "did not compile A.compact")
        self.assertIn("line 3", output)

    def test_a_script_gets_its_arguments_and_counts_by_its_exit(self):
        body = f'[ "$1" = "{self.directory}" ] && [ $# -eq 1 ]\n'
        self.assertIsNone(self.outcome(body, "scripts", ["runtime"], "tool.sh", "")[0])
        found = self.outcome(body, "scripts", ["compactc"], "tool.sh", "")[0]
        self.assertEqual(found, "exited with 1")

    def test_a_program_that_starts_noctium_gets_its_path_and_must_compare(self):
        body = COMPILE + "assert.match(results, /bin.noctium$/);\n" + PRINT
        named = ["compactc", "runtime", "noctium"]
        found, output, *_ = self.outcome(body, "withNoctium", named)
        self.assertIsNone(found, output)
        found, *_ = self.outcome(COMPILE + PRINT, "withNoctium", named)
        self.assertEqual(found, "compared nothing")


class Record(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.programs = self.root / "tests/compact"
        self.programs.mkdir(parents=True)
        paths = {"ROOT": self.root, "PROGRAMS": self.programs, "BUILD": self.root / "build",
                 "RECORD": self.root / "runs.json"}
        patched = patch.dict(RUNNER["write_record"].__globals__, paths)
        patched.start()
        self.addCleanup(patched.stop)
        self.write("a.mjs", "// node tests/compact/a.mjs\nread('A.compact', 'tests/value.json')")
        self.write("A.compact", 'include "parts/b.compact";')
        self.write("parts/b.compact", "")
        self.write("../value.json", '["tests/compact/a.mjs"]')

    def write(self, name, text):
        path = self.programs / name
        path.parent.mkdir(exist_ok=True)
        path.write_text(text)

    def recorded(self, name, problem=None, chosen=("a.mjs", "b.mjs"), sources=()):
        outcome = RUNNER["Outcome"](problem, "", {"sources": list(sources)}, 1.2)
        RUNNER["write_record"]({name: outcome}, dict.fromkeys(chosen), "0.38.0 (d542da7d7 x)")
        return json.loads((self.root / "runs.json").read_text())["programs"]

    def test_exit_only_scripts_name_the_limit_in_the_record(self):
        self.write("tool.sh", "exit 0")
        outcome = RUNNER["Outcome"](None, "", None, 1.0)
        record = RUNNER["run_record"](self.programs / "tool.sh", outcome, "version")
        self.assertEqual(record.get("checked"), "exit status only")

    def test_it_holds_the_digests_of_a_program_and_of_the_files_that_it_names(self):
        run = self.recorded("a.mjs")["a.mjs"]
        self.assertEqual([run["result"], run["compactc"], run["seconds"]],
                         ["passed", "0.38.0 (d542da7d7 x)", 1])
        self.assertEqual(run["sha256"], RUNNER["digest"](self.programs / "a.mjs"))
        self.assertEqual(run["inputs"], {
            name: RUNNER["digest"](self.root / name) for name in (
                "tests/compact/A.compact", "tests/compact/parts/b.compact", "tests/value.json")})

    def test_it_holds_the_sources_that_were_compiled(self):
        self.write("b.mjs", "")
        self.write("C.compact", "")
        for source in ("tests/compact/C.compact", str(self.programs / "C.compact"),
                       "/elsewhere/C.compact"):
            with self.subTest(source=source):
                run = self.recorded("b.mjs", sources=[source])["b.mjs"]
                expected = [] if source.startswith("/elsewhere") else ["tests/compact/C.compact"]
                self.assertEqual(list(run["inputs"]), expected)

    def test_it_keeps_other_programs_and_drops_those_that_no_longer_run(self):
        self.write("b.mjs", "")
        self.assertEqual(self.recorded("a.mjs", "exited with 1")["a.mjs"]["result"],
                         "exited with 1")
        self.assertEqual(sorted(self.recorded("b.mjs")), ["a.mjs", "b.mjs"])
        self.assertEqual(sorted(self.recorded("b.mjs", chosen=["b.mjs"])), ["b.mjs"])


class Results(unittest.TestCase):
    """Run the whole command on one program with a printed result."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.programs = self.root / "tests/compact"
        self.programs.mkdir(parents=True)
        self.evidence = self.root / "tests/a-evidence.json"
        self.evidence.write_text("old")
        listed = {**dict.fromkeys(("runWithResults", "slow", "notRun"), []), "run": ["a.mjs", "b.mjs"],
                  **dict.fromkeys(("compiled", "scripts", "withNoctium"), {}),
                  "records": {"a.mjs": "tests/a-evidence.json"}}
        (self.programs / "comparisons.json").write_text(json.dumps(listed))
        for name in ("a.mjs", "b.mjs"):
            (self.programs / name).write_text("")
        self.commits = ["1" * 40, "1" * 40]
        self.outcome = RUNNER["Outcome"](None, "", {"compared": 1, "statusChecks": 0}, 1.0,
                                         '{"input": "é", "sha": "2"}\n')
        self.enterContext(patch.dict(
            RUNNER["main"].__globals__, ROOT=self.root, PROGRAMS=self.programs,
            LIST=self.programs / "comparisons.json", RECORD=self.root / "runs.json",
            RUN={"committed_head": self.committed}, run_program=lambda *_: self.outcome,
            TOOLS={"compact_tools": lambda: ("echo", self.root), "ToolError": KeyError}))

    def committed(self, root):
        self.assertEqual(root, self.root)
        commit = self.commits.pop(0)
        if commit is None:
            raise ValueError("uncommitted source changes")
        return commit

    def run_command(self, *options):
        with patch("sys.argv", ["compare", *options]), redirect_stdout(io.StringIO()):
            RUNNER["main"]()

    def test_a_recorded_run_writes_the_result_with_its_commit(self):
        self.run_command("--record")
        self.assertEqual(self.evidence.read_text(),
                         '{\n  "commit": "' + "1" * 40 + '",\n  "input": "é",\n  "sha": "2"\n}\n')
        self.assertEqual(self.commits, [])

    def test_other_runs_need_no_commit_and_write_nothing(self):
        self.run_command()
        self.assertEqual(len(self.commits), 2)
        self.run_command("--record", "b.mjs")
        self.assertEqual(self.evidence.read_text(), "old")

    def test_uncommitted_sources_a_new_commit_or_a_failure_write_nothing(self):
        for commits, problem, message in (([None], None, "uncommitted"),
                                          (["1" * 40, "2" * 40], None, "checkout changed"),
                                          (["1" * 40, None], None, "uncommitted"),
                                          (["1" * 40] * 2, "exited with 1", "exited with 1")):
            self.commits = commits
            self.outcome = self.outcome._replace(problem=problem)
            with self.subTest(message=message), self.assertRaisesRegex((SystemExit, ValueError), message):
                self.run_command("--record")
            self.assertEqual(self.evidence.read_text(), "old")


LISTED = {"run": ["a.mjs"], "runWithResults": ["b.mjs"], "compiled": {"d.mjs": "D.compact"},
          "scripts": {"tool.py": ["runtime"]}, "slow": ["s.mjs"],
          "withNoctium": {"n.mjs": ["noctium"]}, "records": {"a.mjs": "tests/a-evidence.json"},
          "notRun": [{"reason": "Needs more.", "programs": ["c.mjs"]}]}
PRESENT = {"a.mjs", "b.mjs", "c.mjs", "d.mjs", "n.mjs", "s.mjs", "tool.py"}


class Listing(unittest.TestCase):
    def test_the_list_names_every_program(self):
        listed = json.loads(RUNNER["LIST"].read_text())
        present = {path.name for path in RUNNER["PROGRAMS"].iterdir()
                   if path.suffix in RUNNER["START"]}
        kinds = ("run", "runWithResults", "compiled", "scripts", "slow", "withNoctium")
        self.assertEqual(set(RUNNER["selection"](listed, present)),
                         {name for kind in kinds for name in listed[kind]})
        for source in listed["compiled"].values():
            self.assertTrue((RUNNER["PROGRAMS"] / source).is_file(), source)
        for record in listed["records"].values():
            self.assertTrue((ROOT / record).is_file(), record)

    def test_a_list_that_differs_from_the_directory_is_refused(self):
        self.assertEqual(RUNNER["selection"](LISTED, PRESENT), {
            "a.mjs": ("run", None), "b.mjs": ("runWithResults", None), "s.mjs": ("slow", None),
            "d.mjs": ("compiled", "D.compact"), "tool.py": ("scripts", ["runtime"]),
            "n.mjs": ("withNoctium", ["noctium"])})
        silent = [{"reason": " ", "programs": ["c.mjs"]}]
        for listed, present, message in (
                (LISTED, PRESENT - {"a.mjs"}, "listed but missing: a.mjs"),
                (LISTED, PRESENT - {"c.mjs"}, "listed but missing: c.mjs"),
                (LISTED, PRESENT | {"e.mjs"}, "not in .*: e.mjs"),
                ({**LISTED, "run": ["a.mjs", "c.mjs"]}, PRESENT, "listed twice: c.mjs"),
                ({**LISTED, "run": ["a.mjs", "a.mjs"]}, PRESENT, "listed twice: a.mjs"),
                ({**LISTED, "slow": ["d.mjs"]}, PRESENT, "listed twice: d.mjs"),
                ({**LISTED, "records": {"b.mjs": "b.json"}}, PRESENT, "not in run: b.mjs"),
                ({**LISTED, "notRun": silent}, PRESENT, "needs a reason")):
            with self.subTest(message=message):
                self.assertRaisesRegex(
                    RUNNER["ListError"], message, RUNNER["selection"], listed, present)

    def test_the_shards_cover_each_program_once(self):
        names = [f"{number}.mjs" for number in range(11)]
        parts = [RUNNER["in_shard"](names, f"{index}/4") for index in range(1, 5)]
        self.assertEqual(sorted(name for part in parts for name in part), sorted(names))
        for shard, message in (("0/4", "no shard 0/4"), ("5/4", "no shard 5/4"),
                               ("12/12", "shard 12/12 runs no program")):
            with self.subTest(shard=shard):
                self.assertRaisesRegex(
                    RUNNER["ListError"], message, RUNNER["in_shard"], names, shard)


if __name__ == "__main__":
    unittest.main()
