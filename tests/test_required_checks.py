import contextlib
import io
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
CHECKS = runpy.run_path(str(ROOT / "scripts/required-checks.py"))
QUICK = CHECKS["quick_commands"]
MARK = "EVERY_PULL_REQUEST = True\n"
WHICH = shutil.which
REAL = {name: getattr(QUICK, name) for name in ("LEFT_OUT", "NEEDS", "PART", "PICKED")}
CASE = ("import unittest\n\n{mark}\n\nclass Example(unittest.TestCase):\n    def test_one(self):\n"
        "        self.assertEqual({value}, 1)\n")
STEP = """      - name: {name}
        run: |
          [ "$GITHUB_EVENT_NAME" != pull_request ] || set -- --base HEAD^1
          python3 -B scripts/required-checks.py {job} "$@"
"""


FLOW = """name: x
jobs:
  quick-one:
    steps:
      - name: Whitespace
        run: |
          git diff --check HEAD^1 HEAD
          # why this step exists
          uv sync
          for file in one two; do
            oddly "$file" ;;
          done
          python3 -m py_compile "$file"
      - if: ${{ always() }}
        run: 'last "$RESULTS"'
      - name: With uv
        env:
          UV_LOCKED: 'true'
        run: |
          uv run --project here python -B -m unittest tests/test_{u1,u2}.py
          uv run --project here scripts/check-one.py "$@"
      - run: python3 scripts/check-one.py "$@"
      - name: Listed
        run: |
          python3 -B -m unittest tests/test_{a,b}.py
          python3 -B scripts/run-python-tests.py \\
            tests/test_c*.py \\
            tests/test_{slow,tool}.py
          python3 -B scripts/pending_evidence.py "$@"
  other:
    steps:
      - run: python3 -B tests/test_not_here.py
"""


class RequiredChecks(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name) / "project"
        (self.root / "scripts/proofs").mkdir(parents=True)
        (self.root / "tests").mkdir()
        shutil.copy(ROOT / "scripts/run-python-tests.py", self.root / "scripts")
        for name in (*CHECKS["SCRIPTS"], "scripts/pending_evidence.py"):
            (self.root / name).write_text("import sys\nprint('ran', *sys.argv[1:])\n")
        (self.root / CHECKS["NOTES"][0]).write_text("")
        self.flow = self.root / ".github/workflows/ci.yml"
        self.flow.parent.mkdir(parents=True)
        self.flow.write_text(FLOW)
        (self.root / "scripts/check-one.py").write_text("import sys\nprint('ran', *sys.argv[1:])\n")
        for name in ("a", "b", "c1", "c2", "slow", "tool", "u1", "u2"):
            (self.root / f"tests/test_{name}.py").write_text(CASE.format(mark="", value=1))
        listed = {"LEFT_OUT": {"tests/test_slow.py": "slow"}, "NEEDS": {"tests/test_tool.py": "no-such-tool"},
                  "PART": {}, "PICKED": {}}
        for name, value in listed.items():
            self.enterContext(patch.object(QUICK, name, value))
        self.enterContext(patch.object(QUICK.shutil, "which", lambda tool: None if tool == "uv" else WHICH(tool)))
        self.test = self.root / "tests/test_page.py"
        self.test.write_text(CASE.format(mark=MARK, value=1))
        self.git("init", "-q", "-b", "next")
        self.commit()
        self.git("update-ref", "refs/remotes/origin/next", "HEAD")

    def git(self, *arguments):
        subprocess.run(["git", "-c", "user.name=T", "-c", "user.email=t@example.invalid", *arguments],
                       cwd=self.root, check=True, capture_output=True)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "change", "--allow-empty")

    def outcome(self, jobs=("links", "pins", "quick"), base=None, root=None):
        with contextlib.redirect_stdout(io.StringIO()) as output:
            code = CHECKS["run"](root or self.root, list(jobs), base)
        return code, output.getvalue()

    def expect(self, code, text, **options):
        found, output = self.outcome(**options)
        self.assertEqual(found, code, output)
        self.assertIn(text, output)
        self.assertEqual("REQUIRED CHECKS GREEN" in output, not code and "jobs" not in options)

    def test_both_workflows_run_this_program_and_nothing_else(self):
        for file, job, title in (("links.yml", "links", "Relative links and anchors"),
                                 ("evidence-pins.yml", "pins", "Pinned files and open evidence")):
            text = (ROOT / ".github/workflows" / file).read_text()
            with self.subTest(file=file):
                self.assertEqual(re.findall(r"^    name: (.*)$", text, re.M), [title])
                name = re.search(r"^      - name: (.*)$", text, re.M)[1]
                if job == "links":
                    setup = (r"^      - uses: actions/setup-node@[0-9a-f]{40} # v6\n"
                             r"        with:\n          node-version: '24'\n"
                             r"          package-manager-cache: false\n")
                    text, count = re.subn(setup, "", text, flags=re.M)
                    self.assertEqual(count, 1)
                self.assertTrue(text.endswith("          fetch-depth: 0\n" + STEP.format(name=name, job=job)))
                self.assertEqual(len(re.findall(r"^ +(?:- )?(?:run|uses):", text, re.M)), 2)

    def test_the_real_list_holds_the_page_tests(self):
        marked = CHECKS["marked_tests"]()
        self.assertLessEqual({"tests/test_reader_pages.py", "tests/test_markdown_links.py",
                              "tests/test_required_checks.py", "tests/test_compact_page.py"}, set(marked))

    def test_everything_passes(self):
        self.expect(0, "PASS tests/test_page.py: 1 passed, 0 skipped", base="HEAD")
        self.expect(0, "PASS scripts/pending_evidence.py --base HEAD", base="HEAD")

    def test_a_marked_test_really_runs(self):
        self.test.write_text(CASE.format(mark=MARK, value=2))
        self.commit()
        self.expect(1, "FAIL tests/test_page.py failed")
        self.test.write_text(f"import unittest\n{MARK}")
        self.commit()
        self.expect(1, "FAIL tests/test_page.py has no tests")

    def test_a_failing_script_is_red(self):
        for name in (*CHECKS["SCRIPTS"], "scripts/pending_evidence.py"):
            text = (self.root / name).read_text()
            (self.root / name).write_text("raise SystemExit('the reason')\n")
            self.commit()
            with self.subTest(script=name):
                self.expect(1, f"FAIL {name}\nthe reason")
            (self.root / name).write_text(text)
            self.commit()

    def test_a_note_is_shown_whole_and_is_not_red(self):
        notes = self.root / CHECKS["NOTES"][0]
        self.expect(0, "PASS scripts/proofs/stop-trace.py stale\n")
        lines = "::warning title=x::first\n" + "more\n" * (CHECKS["SHOWN"] + 1)
        notes.write_text(f"import sys\nassert sys.argv[1:] == ['stale']\nprint({lines!r}, end='')\n")
        self.commit()
        self.expect(0, f"NOTE scripts/proofs/stop-trace.py stale\n{lines}")
        notes.write_text("print('a note')\nraise SystemExit('no such commit')\n")
        self.commit()
        self.expect(1, "FAIL scripts/proofs/stop-trace.py stale\n")

    def test_an_empty_list_is_refused(self):
        self.test.write_text(CASE.format(mark="", value=1))
        self.commit()
        self.expect(1, "FAIL no test file has the mark")

    def test_a_mark_in_another_form_is_refused(self):
        for mark in ("EVERY_PULL_REQUEST = 1\n", "EVERY_PULL_REQUEST: bool = True\n", MARK + MARK):
            (self.root / "tests/test_other.py").write_text(CASE.format(mark=mark, value=1))
            self.commit()
            with self.subTest(mark=mark):
                self.expect(1, "FAIL write the mark once, as EVERY_PULL_REQUEST = True: tests/test_other.py")

    def test_a_lost_mark_is_red_and_a_removed_file_is_not(self):
        (self.root / "tests/test_other.py").write_text(CASE.format(mark=MARK, value=1))
        self.commit()
        self.test.write_text(CASE.format(mark="", value=1))
        self.commit()
        self.expect(1, "FAIL tests/test_page.py lost its mark", base="HEAD^1")
        self.test.unlink()
        self.commit()
        self.expect(0, "PASS tests/test_other.py", base="HEAD~2")

    def test_what_did_not_run_is_named_and_not_green(self):
        self.expect(2, "NOT RUN pins: the base origin/missing is missing", base="origin/missing")
        self.git("branch", "ahead")
        self.git("checkout", "-q", "ahead")
        self.commit()
        self.git("checkout", "-q", "next")
        self.expect(2, "NOT RUN links: HEAD does not hold the newest ahead. Merge it first", base="ahead")
        (self.root / "new").write_text("")
        self.expect(2, "commit or remove these changes first:\n?? new")

    def test_a_shallow_copy_is_not_green(self):
        copy = self.root.parent / "copy"
        self.commit()
        subprocess.run(["git", "clone", "-q", "--depth", "1", f"file://{self.root}", str(copy)], check=True)
        self.expect(2, "the full history is missing. Run: git fetch --unshallow", root=copy)

    def test_one_job_alone_does_not_claim_both(self):
        self.expect(0, "NOT RUN pins: not asked for\nNOT RUN quick: not asked for\nlinks passed", jobs=["links"])

    def test_the_quick_jobs_are_read_from_the_workflow(self):
        with patch.object(QUICK.shutil, "which", lambda tool: None):
            code, output = self.outcome(jobs=["quick"], base="HEAD")
        self.assertEqual(code, 0, output)
        run = [line for line in output.splitlines() if line.startswith("PASS")]
        self.assertEqual(run, ["PASS git diff --check HEAD HEAD", "PASS scripts/check-one.py --base HEAD"]
                         + [f"PASS tests/test_{name}.py: 1 passed, 0 skipped" for name in ("a", "b", "c1", "c2")])
        named = [line.removesuffix(": not one Python or Node command") for line in output.splitlines()
                 if line.endswith(": not one Python or Node command")]
        self.assertEqual(named, ["LEFT OUT uv sync", 'LEFT OUT oddly "$file" ;;',
                                 'LEFT OUT python3 -m py_compile "$file"', 'LEFT OUT last "$RESULTS"'])
        for file in ("tests/test_u1.py", "tests/test_u2.py", "scripts/check-one.py"):
            self.assertIn(f"LEFT OUT {file}: needs uv\n", output)
        self.assertIn("LEFT OUT tests/test_slow.py: slow\n", output)
        self.assertIn("LEFT OUT tests/test_tool.py: needs no-such-tool\n", output)
        self.assertIn("9 commands of ci.yml did not run here", output)

    def test_uv_runs_its_commands_as_the_workflow_does(self):
        tools = self.root.parent / "tools"
        tools.mkdir()
        (tools / "uv").write_text('#!/bin/sh\necho "$UV_LOCKED" "$@" >> "$UV_LOG"\ncase "$*" in *u2*) exit "$UV_CODE";; esac\n')
        (tools / "uv").chmod(0o755)
        log = self.root.parent / "log"
        for code in ("0", "3"):
            log.write_text("")
            path = f"{tools}:{os.environ['PATH']}"
            with (patch.object(QUICK.shutil, "which", WHICH),
                  patch.dict(os.environ, {"PATH": path, "UV_LOG": str(log), "UV_CODE": code})):
                found, output = self.outcome(jobs=["quick"], base="HEAD")
            self.assertEqual(found, int(code != "0"), output)
            self.assertEqual("FAIL uv run --project here python -B -m unittest tests/test_u2.py" in output, code != "0")
            self.assertEqual(set(log.read_text().splitlines()), {
                "true run --project here python -B -m unittest tests/test_u1.py",
                "true run --project here python -B -m unittest tests/test_u2.py",
                "true run --project here scripts/check-one.py --base HEAD"})

    def add_node(self, *steps):
        self.flow.write_text(FLOW.replace("  other:\n", "".join(f"      - run: {step}\n" for step in steps) + "  other:\n"))

    def test_node_commands_run_with_a_base_and_a_red_one_is_red(self):
        self.add_node("node tests/one.mjs", "node --test tests/{two,three}.test.mjs")
        good = "import test from 'node:test';\ntest('the name', () => {});\n"
        for name, text in (("one.mjs", ""), ("two.test.mjs", good), ("three.test.mjs", good)):
            (self.root / "tests" / name).write_text(text)
        self.commit()
        tested = "node --test tests/two.test.mjs tests/three.test.mjs"
        output = self.outcome(jobs=["quick"], base="HEAD")[1]
        self.assertIn("PASS node tests/one.mjs\n", output)
        self.assertIn(f"PASS {tested}\n", output)
        output = self.outcome(jobs=["quick"])[1]
        for command in ("node tests/one.mjs", tested):
            self.assertIn(f"LEFT OUT {command}: {QUICK.BASED}\n", output)
        with patch.object(QUICK.shutil, "which", lambda tool: None):
            self.assertIn("LEFT OUT node tests/one.mjs: needs node\n", self.outcome(jobs=["quick"], base="HEAD")[1])
        (self.root / "tests/three.test.mjs").write_text(good.replace("{}", "{ throw new Error('no'); }"))
        self.commit()
        self.expect(1, f"FAIL {tested}\n", jobs=["quick"], base="HEAD")
        self.assertIn("the name", self.outcome(jobs=["quick"], base="HEAD")[1])

    def test_a_slow_test_runs_with_a_base_and_is_named_without(self):
        with patch.object(QUICK, "LEFT_OUT", {"tests/test_slow.py": QUICK.SLOW}):
            self.expect(0, "PASS tests/test_slow.py: 1 passed", jobs=["quick"], base="HEAD")
            self.expect(0, f"LEFT OUT tests/test_slow.py: {QUICK.SLOW}\n", jobs=["quick"])

    def test_what_needs_npm_packages_runs_in_a_clean_clone(self):
        tools = self.root.parent / "tools"
        tools.mkdir()
        (tools / "npm").write_text('#!/bin/sh\n[ -z "$NPM_RED" ] || { echo offline; exit 1; }\necho "$@" > "$3/installed"\n')
        (tools / "npm").chmod(0o755)
        self.add_node("node sdk/one.mjs", "node --test sdk/two.test.mjs tests/three.test.mjs")
        (self.root / "sdk").mkdir()
        (self.root / "sdk/one.mjs").write_text("import { readFileSync } from 'node:fs';\n"
                                               "if (!readFileSync('sdk/installed', 'utf8').includes('--ignore-scripts')) process.exit(1);\n")
        for name in ("sdk/two.test.mjs", "tests/three.test.mjs"):
            (self.root / name).write_text("")
        grouped = "node --test sdk/two.test.mjs tests/three.test.mjs"
        (self.root / "tests/test_a.py").write_text(CASE.format(mark="", value="len(__import__('glob').glob('sdk/installed'))"))
        self.commit()
        needy = {"sdk/one.mjs": QUICK.NPM + "sdk", "sdk/two.test.mjs": QUICK.NPM + "sdk", "tests/test_a.py": QUICK.NPM + "sdk"}
        quick = {"jobs": ["quick"], "base": "HEAD"}
        with (patch.object(QUICK, "LEFT_OUT", needy),
              patch.object(QUICK.shutil, "which", lambda tool: None if tool == "uv" else WHICH(tool)),
              patch.dict(os.environ, PATH=f"{tools}:{os.environ['PATH']}")):
            output = self.outcome(**quick)[1]
            self.assertRegex(output, r"PASS (?=.*node sdk/one\.mjs)(?=.*tests/test_a\.py: 1 passed)")
            self.assertFalse((self.root / "sdk/installed").exists())
            with patch.dict(os.environ, NPM_RED="1"):
                found, output = self.outcome(**quick)
                self.assertEqual((found, "NOT RUN npm ci --prefix sdk" in output), (2, True), output)
            self.expect(0, "LEFT OUT node sdk/one.mjs: " + QUICK.NPM + "sdk\n", jobs=["quick"])
            (self.root / "sdk/one.mjs").write_text("process.exit(1);\n")
            self.commit()
            self.expect(1, "FAIL node sdk/one.mjs\n", **quick)
        with (patch.object(QUICK, "LEFT_OUT", needy),
              patch.object(QUICK.shutil, "which", lambda tool: None if tool in ("npm", "uv") else WHICH(tool))):
            self.expect(0, "LEFT OUT node sdk/one.mjs: " + QUICK.NPM + "sdk\n", **quick)
            self.expect(0, f"LEFT OUT {grouped}: {QUICK.NPM}sdk\n", **quick)

    def test_the_clone_with_packages_gets_no_path_into_this_checkout(self):
        (self.root / "here").mkdir()
        (self.root / "here/only_here.py").write_text("")
        (self.root / ".gitignore").write_text("here/\n")
        for name in ("tests/test_a.py", "scripts/check-one.py"):
            (self.root / name).write_text("import only_here\n" + CASE.format(mark="", value=1))
        (self.root / "tests/one.mjs").write_text("process.exit(process.env.PYTHONPATH ? 1 : 0);\n")
        self.commit()
        needy = {name: QUICK.NPM + "sdk" for name in ("tests/test_a.py", "scripts/check-one.py", "tests/one.mjs")}
        commands = {"tests/test_a.py": (QUICK.RUNNER, "tests/test_a.py"), "scripts/check-one.py": ("scripts/check-one.py",),
                    "tests/one.mjs": ("node", "tests/one.mjs")}
        tools = self.root.parent / "tools"
        tools.mkdir()
        (tools / "npm").write_text("#!/bin/sh\n")
        (tools / "npm").chmod(0o755)
        with (patch.object(QUICK, "LEFT_OUT", needy),
              patch.dict(os.environ, PYTHONPATH=str(self.root / "here"), PATH=f"{tools}:{os.environ['PATH']}")):
            for name, command in commands.items():
                with self.subTest(name=name):
                    state, _, output = CHECKS["with_packages"](self.root, [command])
                    self.assertEqual(state, "PASS" if name.endswith(".mjs") else "FAIL", output)
                    self.assertEqual("No module named 'only_here'" in output, state == "FAIL", output)

    def test_a_node_command_that_hangs_is_red_with_its_name_and_leaves_no_process(self):
        self.add_node("node tests/one.mjs")
        late = self.root.parent / "late"
        (self.root / "tests/one.mjs").write_text(
            "import { spawn } from 'node:child_process';\nconsole.log('started');\n"
            f"spawn('sh', ['-c', 'sleep 3; touch {late}'], {{ stdio: 'inherit' }});\n")
        self.commit()
        with patch.dict(CHECKS["run_node"].__globals__, NODE_LIMIT=1):
            self.expect(1, "FAIL node tests/one.mjs: stopped after 1 s\nstarted\n", jobs=["quick"], base="HEAD")
        time.sleep(3)
        self.assertFalse(late.exists())

    def test_a_command_of_uv_can_need_a_second_program(self):
        with (patch.object(QUICK.shutil, "which", lambda tool: tool if tool == "uv" else None),
              patch.object(QUICK, "NEEDS", {"scripts/check-one.py": "cargo"})):
            self.assertEqual(QUICK.choose(("uv", "run", "scripts/check-one.py")),
                             (None, "scripts/check-one.py: needs cargo"))
            self.assertEqual(QUICK.choose(("uv", "run", "tests/test_a.py"))[1], None)

    def test_pins_rebuild_changed_bundle_inputs_and_refuse_stale_pins(self):
        checker = "sdk/typescript/test/check-bundle-pins.py"
        script = self.root / checker
        script.parent.mkdir(parents=True)
        script.write_text("import sys\nassert sys.argv[1:] == ['--report-pending']\nraise SystemExit('stale adapter')")
        (self.root / QUICK.PACKAGES).mkdir()
        self.commit()
        self.git("update-ref", "refs/remotes/origin/next", "HEAD")
        for path in ("sdk/typescript/src/binding.ts", "sdk/web/transaction.mjs", "sdk/node/transaction.mjs",
                     "sdk/typescript/test/proof/app.ts", "sdk/typescript/test/generated/TypedWitness.ScalarWitness.claim.ts",
                     "sdk/typescript/package-lock.json", "sdk/typescript/test/replay_corpus.py"):
            with self.subTest(path=path):
                source = self.root / path
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text("changed")
                self.commit()
                self.expect(1, f"FAIL {checker} --report-pending\nstale adapter", jobs=["pins"], base="HEAD^")
        (self.root / "sdk/typescript/README.md").write_text("unrelated")
        self.commit()
        self.expect(1, "stale adapter", jobs=["pins"])
        self.assertNotIn(checker, self.outcome(["pins"], base="HEAD^")[1])
        self.assertNotIn(checker, self.outcome(["links"])[1])

    def test_links_check_a_guide_change_since_the_branch_point(self):
        page = self.root / "docs/guide/testing.md"
        page.parent.mkdir(parents=True)
        page.write_text("changed")
        reason = "claim without reviewed row on testing/index.html"
        (self.root / CHECKS["GUIDE"]).write_text(f"raise SystemExit({reason!r})")
        self.commit()
        self.commit()
        with patch.object(QUICK.shutil, "which", return_value="pandoc"):
            self.expect(1, reason, jobs=["links"])
            self.expect(1, reason, jobs=["links"], base="HEAD~2")
            self.assertNotIn(CHECKS["GUIDE"], self.outcome(["links"], base="HEAD^")[1])

    def test_links_check_workflow_readers_only_for_changed_workflows(self):
        workflow = self.flow.with_name("example-tests.yml")
        workflow.write_text(FLOW)
        self.commit()
        self.commit()
        reader = "tests/test_rehearse_quick.py"
        step = "Reading.test_example_replay_follows_the_sources_and_script"
        (self.root / reader).write_text(f"import sys\nif {step!r} in sys.argv: raise SystemExit('wrong steps Reading')")
        self.commit()
        self.expect(1, "wrong steps Reading", jobs=["links"])
        self.expect(1, "wrong steps Reading", jobs=["links"], base="HEAD~3")
        self.assertNotIn(reader, self.outcome(["links"], base="HEAD^")[1])
        for name, *_ in CHECKS["WORKFLOW_TESTS"]:
            (self.root / name).write_text("")
        self.commit()
        self.expect(0, f"PASS {reader}", jobs=["links"])

    def test_the_pages_of_the_guide_are_compared(self):
        page = self.root / CHECKS["GUIDE"]
        for text, tool, code, line in (
                ("print('PASS')", "pandoc", 0, "PASS {}\n"), ("raise ValueError('unreviewed file: a')", "pandoc", 1, "FAIL {}\n"),
                ("raise ValueError('expected pandoc 3.9')", "pandoc", 0, "LEFT OUT {}: needs pandoc 3.9\n"),
                ("raise ValueError('not started')", None, 0, "LEFT OUT {}: needs pandoc\n")):
            page.write_text(text)
            self.commit()
            with patch.object(QUICK.shutil, "which", lambda name: tool if name == "pandoc" else None if name == "uv" else WHICH(name)):
                self.expect(code, line.format(CHECKS["GUIDE"]), base="HEAD")
        self.assertTrue((ROOT / CHECKS["GUIDE"]).is_file())

    def test_green_without_the_code_rules_says_so(self):
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.root, text=True).strip()
        self.assertTrue(self.outcome(base="HEAD")[1].endswith(f"\nREQUIRED CHECKS GREEN {head}\n"))
        with patch.dict(CHECKS["run"].__globals__, RULES="scripts/check-one.py"):
            self.assertTrue(self.outcome(base="HEAD")[1].endswith(
                f"\nREQUIRED CHECKS GREEN {head}, but the code rules did not run\n"))
        self.assertIn(f'{CHECKS["RULES"]}"', (ROOT / "scripts/quick_commands.py").read_text())

    def test_the_toolchain_of_the_project_gives_the_missing_rust(self):
        tools = self.root.parent / "rust"
        tools.mkdir()
        (tools / "cargo").write_text("#!/bin/sh\n")
        (tools / "cargo").chmod(0o755)
        script = self.root / CHECKS["TOOLCHAIN"]
        self.assertTrue((ROOT / CHECKS["TOOLCHAIN"]).is_file())
        plain = os.pathsep.join(str(Path(WHICH(tool)).parent) for tool in ("bash", "env"))
        with patch.object(QUICK.shutil, "which", WHICH), patch.dict(os.environ, {"PATH": plain}):
            self.assertIsNone(WHICH("cargo"))
            CHECKS["use_toolchain"](self.root)
            script.write_text("exit 3\n")
            CHECKS["use_toolchain"](self.root)
            self.assertIsNone(WHICH("cargo"))
            script.write_text(f'echo loaded\nexport PATH="{tools}:$PATH" MODE="a=b"\n')
            CHECKS["use_toolchain"](self.root)
            self.assertEqual((WHICH("cargo"), os.environ["MODE"]), (str(tools / "cargo"), "a=b"))
            self.assertFalse([name for name in os.environ if "loaded" in name])
            script.write_text("export MODE=again\n")
            CHECKS["use_toolchain"](self.root)
            self.assertEqual(os.environ["MODE"], "a=b")

    def test_a_red_quick_command_is_red(self):
        for name, text in (("tests/test_c2.py", CASE.format(mark="", value=2)),
                           ("scripts/check-one.py", "raise SystemExit('the reason')\n")):
            good = (self.root / name).read_text()
            (self.root / name).write_text(text)
            self.commit()
            with self.subTest(name=name):
                code, output = self.outcome(jobs=["quick"])
                self.assertEqual(code, 1)
                self.assertRegex(output, f"FAIL .*{name}")
            (self.root / name).write_text(good)
        self.test.write_text(CASE.format(mark=MARK, value=1) + "x = 1 \n")
        self.commit()
        code, output = self.outcome(jobs=["quick"], base="HEAD^1")
        self.assertEqual(code, 1)
        self.assertIn("FAIL git diff --check HEAD^1 HEAD", output)

    def test_a_test_that_a_join_lost_is_red(self):
        self.git("branch", "work")
        path = self.root / "tests/test_a.py"
        old = path.read_text()
        path.write_text(old + "\n    def test_new(self):\n        pass\n")
        self.commit()
        self.git("switch", "-q", "work")
        self.commit()
        self.git("merge", "-q", "--no-ff", "--no-commit", "next")
        path.write_text(old)
        self.commit()
        (self.root / "scripts/join-next.py").write_text(
            f"import runpy, sys\nsys.path.insert(0, {str(ROOT / 'scripts')!r})\n"
            f"runpy.run_path({str(ROOT / 'scripts/join-next.py')!r}, run_name='__main__')\n")
        self.commit()
        self.expect(1, "LOST tests/test_a.py: Example.test_new is in ", base="next")
        path.write_text(old + "\n    def test_new(self):\n        pass\n")
        self.commit()
        self.expect(0, "PASS scripts/join-next.py --lost HEAD --since next", base="next")

    def test_quick_runs_the_changed_part_without_an_explicit_base(self):
        (self.root / "tests/known-red-tests.json").write_text("{}")
        (self.root / "docs/compatibility").mkdir(parents=True)
        (self.root / "docs/compatibility/pending-evidence.json").write_text('{"pending": []}')
        (self.root / CHECKS["OTHERS"]).write_text(f"import runpy\nglobals().update(runpy.run_path({str(ROOT / CHECKS['OTHERS'])!r}))\n"
                                                  "def selection(root): return ['tests/test_related.py'], []\n")
        (self.root / "tests/test_related.py").write_text(CASE.format(mark="", value=2))
        self.commit()
        self.expect(1, "FAIL tests/test_related.py", jobs=["quick"])

    def test_files_without_a_step_run_without_the_build_of_this_computer(self):
        others = self.root / CHECKS["OTHERS"]
        others.write_text("""import os, pathlib, sys
if "--list" in sys.argv:
    print(end=pathlib.Path("names").read_text())
elif pathlib.Path("build/noctium").exists() or "LAKE_CACHE_DIR" in os.environ:
    print("PASS with a build")
else:
    print(pathlib.Path("outcome").read_text(), *sys.argv[1:])
    sys.exit("FAIL" in pathlib.Path("outcome").read_text())
""")
        (self.root / ".gitignore").write_text("build/\n")
        (self.root / "build").mkdir()
        (self.root / "build/noctium").write_text("built")
        self.enterContext(patch.dict(os.environ, LAKE_CACHE_DIR="shared"))
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.root, text=True).strip()
        label = f"{CHECKS['OTHERS']} in a clean clone: "
        for names, outcome, code, text in (
                ("", "FAIL", 0, f"PASS {label}0 files"),
                ("a\n", "PASS a", 0, f"PASS {label}1 files"),
                ("a\n", "NOT JUDGED a", 0, f"NOTE {label}1 files\nNOT JUDGED a --base {head}\n"),
                ("a\nb\n", "FAIL a", 1, f"FAIL {label}2 files\nFAIL a --base {head}\n")):
            with self.subTest(outcome=outcome, names=names):
                (self.root / "names").write_text(names)
                (self.root / "outcome").write_text(outcome)
                self.commit()
                self.expect(code, text, base=head)
        (self.root / "outcome").write_text("FAIL a\n" + "line\n" * CHECKS["SHOWN"])
        self.commit()
        self.expect(1, f"--base {head}\nFAIL a\n", base=head)

    def test_the_clean_clone_gets_no_path_into_this_checkout(self):
        link = self.root.parent / f"{self.root.name}-link"
        link.symlink_to(self.root)
        self.addCleanup(link.unlink)
        given = {"PYTHONPATH": "/elsewhere", "NODE_PATH": "/elsewhere", "OWN": f"{self.root}/build", "HERE": str(self.root),
                 "LINKED": f"{link}/build", "FLAG": f"-L{self.root}/build", "PATH": f"{self.root}/build:/usr/bin:{self.root}/cargo/bin",
                 "CARGO_HOME": f"{self.root}/cargo", "PLAIN": "https://example.invalid:1/x", "EMPTY": "", "NEAR": f"{self.root}-2"}
        with patch.dict(os.environ, given, clear=True):
            self.assertEqual(CHECKS["clean_environment"](self.root), {
                "PATH": f"/usr/bin:{self.root}/cargo/bin", **{name: given[name] for name in ("CARGO_HOME", "PLAIN", "EMPTY", "NEAR")}})

    def test_a_tool_that_is_here_and_a_part_without_it(self):
        with patch.object(QUICK, "NEEDS", {"tests/test_tool.py": "git"}):
            self.assertIn("PASS tests/test_tool.py: 1 passed", self.outcome(jobs=["quick"])[1])
        with patch.object(QUICK, "PART", {"tests/test_tool.py": "Example"}):
            output = self.outcome(jobs=["quick"])[1]
        self.assertIn("LEFT OUT tests/test_tool.py without Example: needs no-such-tool", output)
        self.assertIn("PASS tests/test_tool.py Example", output)

    def test_a_tool_that_nobody_listed_is_not_run_and_not_green(self):
        path = self.root / "tests/test_a.py"
        path.write_text(CASE.format(mark="", value=1) + "\n    def test_tool(self):\n"
                        "        import subprocess\n        subprocess.run(['no-such-tool'])\n")
        self.commit()
        code, output = self.outcome(jobs=["quick"])
        self.assertEqual(code, 2, output)
        self.assertIn("NOT RUN tests/test_a.py: needs no-such-tool. Add it to NEEDS", output)
        path.write_text(path.read_text().replace("subprocess.run(['no-such-tool'])", "self.fail('no-such-tool')"))
        self.commit()
        self.assertEqual(self.outcome(jobs=["quick"])[0], 1)

    def test_what_the_workflow_no_longer_has_is_refused(self):
        for text, reason in ((FLOW.replace("{slow,tool}", "tool"), "no quick job of ci.yml runs tests/test_slow.py"),
                             (FLOW.replace("quick-one", "fast"), "has no job whose key starts with quick"),
                             (FLOW.replace("{a,b}", "{a,gone}"), "names a file that is not here: tests/test_gone.py"),
                             (FLOW.replace("test_c*", "test_d*"), r"names a file that is not here: tests/test_d\*.py")):
            self.flow.write_text(text)
            self.commit()
            with self.subTest(reason=reason):
                code, output = self.outcome(jobs=["quick"])
                self.assertEqual(code, 1, output)
                self.assertRegex(output, reason)

    def test_the_real_workflow_is_read(self):
        with contextlib.ExitStack():
            for name, value in REAL.items():
                self.enterContext(patch.object(QUICK, name, value))
            commands, other = QUICK.read(ROOT, "HEAD")
            self.assertEqual(QUICK.stale(commands), [])
        files = {QUICK.file_of(command) for command in commands}
        self.assertIn(("tests/test_unrun_lean.py",
                       "UnrunLeanTests.test_all_selects_named_files_but_not_prepared_ones",
                       "UnrunLeanTests.test_every_lean_file_of_this_repository_is_compiled"), commands)
        self.assertLessEqual({"scripts/proofs/check-export-pins.py", "tests/test_replay_native_220.py"}, files)
        self.assertGreater(len(files), 100)
        self.assertTrue(any("py_compile" in line for line in other), other)
        self.assertFalse(any(line.startswith(("python3 -B ", "node ")) for line in other), other)
        self.assertIn("scripts/check-code-rules.py", files)


if __name__ == "__main__":
    unittest.main()
