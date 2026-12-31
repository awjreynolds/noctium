"""Check that the rehearsal reads every pull request job and calls nothing green that did not run."""
import contextlib
import copy
import importlib
import io
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
reader = importlib.import_module("pull_request_steps")
QUICK = runpy.run_path(str(ROOT / "scripts/rehearse-quick.py"))
FILES = ["examples/EitherKey/Tests.lean", "Noctium/IR.lean", "docs/guide/first.md", "AGENTS.md"]
JOB = "on: {pull_request: }\njobs:\n  a:\n    runs-on: ubuntu-24.04\n    steps:\n"
SHA = "@" + "0" * 40


def all_documents():
    files = sorted(str(path) for path in (ROOT / reader.WORKFLOWS).iterdir())
    return json.loads(subprocess.check_output(["ruby", "-ryaml", "-rjson", "-e", reader.QUERY, *files]))


class Reading(unittest.TestCase):
    def workflow(self, text, name="a.yml"):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        (root / reader.WORKFLOWS).mkdir(parents=True)
        (root / reader.WORKFLOWS / name).write_text(text)
        return root

    def read(self, text, changed=("a",)):
        return reader.read(self.workflow(text), list(changed))

    def test_every_run_of_a_pull_request_job_is_a_step(self):
        reading = reader.read(ROOT, FILES)
        self.assertEqual(reading.unknown, [])
        expected = sum("run" in step for document, _ in all_documents().values() if "pull_request" in document["true"]
                       for job in document["jobs"].values() if job.get("if") != "${{ always() }}"
                       if not job.get("if", "").startswith(("github.event_name == 'workflow_d", "github.ref == 'refs/heads/main'"))
                       or "||" in job["if"] for step in job["steps"])
        self.assertEqual(len(reading.steps), expected)
        self.assertEqual({step.job.split(":")[0] for step in reading.steps},
                         {"ci.yml", "evidence-pins.yml", "example-tests.yml", "links.yml", "midnight-versions.yml",
                          "pages.yml", "planted-faults.yml", "rust-function-length.yml"})
        commands = reader.commands(reading.steps, ROOT)
        for name in QUICK["SLOW"]:
            self.assertTrue(any(name in command.text for command in commands), name)
        for step in reading.steps:
            self.assertNotRegex("\n".join(step.blocks), r"git fetch|pipx install|toolchain install|component add|curl ")

    def test_the_vocabulary_holds_nothing_that_no_workflow_uses(self):
        reading, text = reader.read(ROOT, FILES), []
        jobs = [job for document, _ in all_documents().values() if "pull_request" in document["true"]
                for job in document["jobs"].values() if job.get("if") != "${{ always() }}"]
        for job in jobs:
            text += [job.get("if")] + [step.get("if") for step in job["steps"]]
        self.assertLessEqual(reader.CONDITIONS.keys(), set(text))
        held = [job for job in jobs if reader.CONDITIONS.get(job.get("if"), True)]
        steps = [step for job in held for step in job["steps"]]
        self.assertEqual(set().union(*held), reader.JOB_KEYS)
        self.assertEqual(set().union(*(step for step in steps if "run" in step)), reader.RUN_KEYS)
        self.assertEqual(set().union(*(step for step in steps if "uses" in step)), reader.USES_KEYS)
        self.assertEqual({key for step in steps for key in step.get("env", {})}, reader.VARIABLES)
        self.assertEqual({step.get("shell") for step in steps}, reader.SHELLS.keys())
        self.assertEqual({step.folder for step in reading.steps}, reader.FOLDERS)
        self.assertEqual({tool for step in reading.steps for tool in step.needs}, reader.PROBES.keys())
        inputs = [f"{step['uses'].split('@')[0]} {step['with']}" for step in steps if "uses" in step]
        self.assertEqual(set(inputs), {f"{name} {item}" for name, items in reader.ACTIONS.items() for item in items}
                         | {item for item in inputs if "'fetch-depth': 0" in item})
        tools = set(reader.PROBES.values())
        lines = [line for step in reading.steps for block in step.blocks if block not in tools
                 for line in reader.programs(block)]
        for form in reader.COMMANDS:
            with self.subTest(form), patch.object(reader, "COMMANDS", [other for other in reader.COMMANDS if other != form]):
                self.assertTrue(any(reader.unread(block) for step in reading.steps for block in step.blocks
                                    if block not in tools), lines)

    def test_a_filter_decides_as_on_the_hosted_computer(self):
        jobs = {step.job.split(":")[0] for step in reader.read(ROOT, ["docs/glossary/a.md"]).steps}
        self.assertEqual(jobs, {"evidence-pins.yml", "links.yml", "midnight-versions.yml", "rust-function-length.yml"})
        for name, form, same in (("a/b.md", "**/*.md", True), ("b.md", "**/*.md", True), ("a/b/c", "a/*", False),
                                 ("a/b/c", "a/**", True), ("axb", "a.b", False)):
            self.assertEqual(reader.matches(name, form), same, (name, form))

    def test_example_replay_follows_the_sources_and_script(self):
        expected = [("tests/example-tests.sh",), (
            "npm ci --prefix sdk/typescript --ignore-scripts --no-audit --no-fund", "sh examples/CheckIn/build.sh",
            "node --test tests/check-in-documented.test.mjs tests/constructor-message.test.mjs"),
            ("python3 -B tests/test_guide_client.py",)]
        for path in ("examples/EitherKey/Tests.lean", "examples/DoubleBooking/Contract.lean",
                     "tests/example-tests.sh", "examples/CheckIn/app.ts", "scripts/project-app.mjs",
                     "examples/Owned/Contract.lean", "sdk/typescript/examples/owner.mts",
                     "tests/test_guide_client.py", "sdk/typescript/README.md",
                     "tests/constructor-message.test.mjs", "examples/EitherKey/CLAIM.md", "examples/CheckIn/README.md"):
            steps = [step.blocks for step in reader.read(ROOT, [path]).steps if step.job == "example-tests.yml:examples"]
            excluded = path in ("examples/EitherKey/CLAIM.md", "examples/CheckIn/README.md")
            self.assertEqual(steps, [] if excluded else expected, path)

    def test_what_is_outside_the_vocabulary_is_named(self):
        run = "      - run: python3 scripts/a.py\n"
        event = "pull_request: "
        for text, reason in (
                (JOB + run + "        if: failure()\n", "condition 'failure()'"),
                (JOB + run + "        continue-on-error: true\n", "key 'continue-on-error'"),
                (JOB + run + "        env: {MODE: bad}\n", "variable MODE='bad'"),
                (JOB + run + "        env: {UV_LOCKED: true}\n", "variable UV_LOCKED=True"),
                (JOB + run + "        shell: sh\n", "shell 'sh'"),
                (JOB + run + "        working-directory: sdk\n", "folder 'sdk'"),
                (JOB + run + "        run: python3 scripts/b.py\n", "repeated or merged key 'run'"),
                (JOB + "      - name: a\n", "no key 'run'"),
                (JOB + f"      - uses: example/check{SHA}\n", "action example/check"),
                (JOB + f"      - uses: actions/checkout{SHA}\n", "action actions/checkout"),
                (JOB + "      - uses: actions/checkout@v4\n        with: {persist-credentials: false}\n", "action actions/checkout"),
                (JOB.replace("ubuntu-24.04", "windows-2025") + run, "computer 'windows-2025'"),
                (JOB.replace("    steps", "    strategy: {}\n    steps") + run, "key 'strategy'"),
                ("env: {MODE: bad}\n" + JOB + run, "key 'env'"),
                ("defaults: {run: {shell: sh}}\n" + JOB + run, "key 'defaults'"),
                ("permissions: write-all\n" + JOB + run, "permissions write-all"),
                ("permissions: {contents: read, actions: write}\n" + JOB + run, "'actions': 'write'"),
                (JOB.replace("    steps", "    env: {MODE: bad}\n    steps") + run, "environment {'MODE': 'bad'}"),
                ("permissions: {contents: read, actions: read}\n" + JOB + run, "environment None"),
                (JOB.replace("    steps", "    env: {GH_TOKEN: '${{ secrets.A }}'}\n    steps") + run, "secrets.A"),
                ("on: pull_request\n" + JOB.partition("\n")[2] + run, "its form"),
                (JOB.replace(event, "pull_request_target: ") + run, "key 'pull_request_target'"),
                (JOB.replace(event, "pull_request: {types: [opened]}") + run, "key 'types'"),
                (JOB.replace(event, "pull_request: {paths: ['src/[ab].py']}") + run, "path pattern 'src/[ab].py'"),
                (JOB.replace(event, "pull_request: {paths: ['**', '!a']}") + run, "path pattern '!a'"),
                (JOB.replace(event, "pull_request: {paths: a}") + run, "paths 'a'"),
                (JOB.replace(event, "pull_request: {paths: [a], paths-ignore: [b]}") + run, "two filters"),
                (JOB.replace(event, "pull_request: , push: ") + run, "branches None"),
                (JOB + run + "---\na: b\n", "key '---'")):
            with self.subTest(reason):
                self.assertIn(reason, "\n".join(self.read(text).unknown))

    def test_the_last_job_requires_every_part(self):
        [document] = [document for document, _ in all_documents().values() if "quick" in document["jobs"]]

        def unknown(plant):
            changed = copy.deepcopy(document)
            plant(changed["jobs"])
            return [what for what in reader.Reading({"ci.yml": (changed, [])}, []).unknown if "the last one of all parts" in what]

        self.assertEqual(unknown(lambda jobs: None), [])
        for plant in (lambda jobs: jobs["quick"]["needs"].pop(), lambda jobs: jobs.update({"quick-new": jobs["quick-rules"]}),
                      lambda jobs: jobs["quick"].pop("if"), lambda jobs: jobs["quick"]["steps"][0].update(run="true"),
                      lambda jobs: jobs["quick"]["steps"].append({"run": "python3 scripts/a.py"}),
                      lambda jobs: jobs["quick-rules"].update(needs=["quick-records"])):
            self.assertTrue(unknown(plant))
        without = copy.deepcopy(document)
        del without["jobs"]["quick"]
        before, after = (reader.Reading({"ci.yml": (item, [])}, []) for item in (document, without))
        self.assertIn("ci.yml:quick requires every part", reader.dropped(before, after, ROOT))

    def test_only_known_commands_are_read(self):
        for line in ("python3 scripts/a.py && false", "pipx install uv==0.15.0", "pipx install uv==0.14.0 --force",
                     "python3 scripts/a.py; curl x", "if true; then curl x; fi", "python3 scripts/a.py | tee x",
                     "python3 -m pip install x", "python3 -c x", "python3 scripts/a.py > x", "python3 scripts/a.py &",
                     "python3 scripts/a.py $(touch x)", "python3 scripts/a.py `touch x`", 'python3 scripts/a.py "$(touch x)"',
                     "python3 scripts/a.py $GITHUB_SHA", "python3 scripts/a.py ${{ github.sha }}", "PATH=x python3 scripts/a.py",
                     "npm ci --prefix sdk/typescript", "npm install", "python3 scripts/a.py 'open",
                     "cargo +1.100.0 check --locked --workspace --all-features --all-targets --config a.toml",
                     "cargo clippy --locked --workspace --all-features --lib --bins --fix"):
            with self.subTest(line):
                self.assertTrue(self.read(JOB + "      - run: |\n          " + line + "\n").unknown)

    def test_every_command_after_an_installation_still_counts(self):
        whole = JOB.replace("steps:\n", "steps:\n      - run: |\n")
        for tool, folder, lines in reader.INSTALLATIONS:
            text = whole + "".join(f"          {line}\n" for line in lines)
            place = f"        working-directory: {folder}\n"
            with self.subTest(tool):
                reading = self.read(text + place)
                self.assertEqual((reading.unknown, reading.steps[0].blocks, reading.steps[0].needs),
                                 ([], (reader.PROBES[tool],), (tool,)))
                self.assertIn("the command 'false'", self.read(text + "          false\n" + place).unknown[0])
                self.assertTrue(self.read(text.replace(lines[0], lines[0] + " --more") + place).unknown)
                self.assertTrue(self.read(text + "        working-directory: sdk\n").unknown)
                if len(lines) > 1:
                    self.assertTrue(self.read(text.replace(f"          {lines[1]}\n", "") + place).unknown)

    def test_both_file_endings_are_read(self):
        root = self.workflow(JOB + "      - run: python3 scripts/a.py\n")
        (root / reader.WORKFLOWS / "b.yaml").write_text(JOB + "      - run: python3 scripts/b.py\n")
        self.assertEqual([step.job for step in reader.read(root, []).steps], ["a.yml:a", "b.yaml:a"])

    def test_reading_executes_nothing(self):
        place = Path(self.enterContext(tempfile.TemporaryDirectory())) / "made"
        for tail in (f"&& touch {place}", f"$(touch {place})", f"`touch {place}`", f"; touch {place}", f"| touch {place}"):
            reading = self.read(JOB + f"      - run: \"python3 -m unittest tests/test_site.py {tail}\"\n")
            with patch.dict(os.environ, BASH_ENV=str(ROOT / "scripts/none")):
                found = reader.commands(reading.steps, ROOT)
            self.assertEqual([command.text for command in found], [f"python3 -m unittest tests/test_site.py {tail}"])
            self.assertFalse(place.exists())

    def test_a_list_of_files_and_an_installation_are_followed(self):
        npm = "npm ci --prefix sdk/typescript --ignore-scripts --no-audit --no-fund"
        text = JOB + ("      - run: |\n          set -- --base HEAD^1\n          python3 -B scripts/a.py \"$@\"\n"
                      "          python3 -B -m unittest tests/test_{impact,families}.py \\\n            tests/test_sit*.py tests/no*.py\n"
                      f"      - run: |\n          {npm}\n          for a in b; do\n            git diff x\n          done\n")
        reading = self.read(text)
        found = reader.commands(reading.steps, ROOT)
        self.assertEqual(reading.unknown, [])
        self.assertEqual([command.label for command in found], [
            'scripts/a.py "$@"', "tests/test_impact.py", "tests/test_families.py", "tests/test_site.py", "tests/test_site_lemma.py",
            "tests/no*.py", npm, "for a in b; do git diff x done"])
        self.assertTrue(found[0].text.startswith("set -- --base HEAD^1\n"))
        self.assertEqual([command.after for command in found], [()] * 7 + [(found[6].key,)])
        for word in ("tests/a{b", "tests/{1..3}.py", "tests/[ab].py", "tests/a.py -v", "tests/$a.py", "tests/~a"):
            self.assertEqual(reader.expanded(word, ROOT), [], word)

    def test_the_same_command_with_other_settings_runs_again(self):
        line = "      - run: python3 scripts/a.py\n"
        reading = self.read(JOB + line + line + "        env: {UV_LOCKED: 'false'}\n" + line + "        shell: bash\n")
        self.assertEqual(len(reader.commands(reading.steps, ROOT)), 3)

    def test_a_dropped_part_is_named_unless_its_file_is_gone(self):
        checkout = f"      - uses: actions/checkout{SHA}\n        with: {{persist-credentials: false, fetch-depth: 0}}\n"
        before = self.read(JOB + checkout + "      - run: |\n          python3 scripts/check-branding.py\n"
                           "          python3 scripts/none.py\n          echo b\n")
        after = self.read(JOB + checkout.replace(", fetch-depth: 0", "") + "      - run: echo a\n")
        lost = reader.dropped(before, after, ROOT)
        self.assertEqual(lost[:2], ["scripts/check-branding.py", "echo b"])
        self.assertIn('"fetch-depth": 0', lost[2])
        self.assertEqual(len(lost), 3)
        self.assertEqual(reader.dropped(before, before, ROOT), [])
        for old, new, lost in (("", "{paths: [a]}", ["every other file"]), ("{paths: [a, b]}", "{paths: [b, c]}", ["a"]),
                               ("{paths-ignore: [a]}", "{paths-ignore: [a, b]}", ["b"]), ("{paths: [a]}", "", []),
                               ("{paths-ignore: [a, b]}", "{paths-ignore: [a]}", [])):
            pair = [self.read(JOB.replace("pull_request: ", f"pull_request: {form}")) for form in (old, new)]
            self.assertEqual(reader.dropped(*pair, ROOT), [f"a.yml for {form}" for form in lost], (old, new))

    def test_a_slow_command_runs_for_a_file_behind_its_scripts(self):
        commands = {command.label: command for command in reader.commands(reader.read(ROOT, FILES).steps, ROOT)}
        native = next(command for label, command in commands.items() if "test_run_native_checks" in label)
        for changed, runs in (("docs/compatibility/runtime-suites.json", True), ("scripts/native_preflight.py", True),
                              ("docs/glossary/a.md", False)):
            self.assertEqual(QUICK["reached"](native, [changed], ROOT), runs, changed)
        rules = commands["tests/test_code_rules.py"]
        self.assertTrue(QUICK["reached"](rules, ["scripts/code_rules/lean.py"], ROOT))
        self.assertTrue(QUICK["reached"](commands["scripts/check-branding.py"], [], ROOT))
        self.assertTrue(QUICK["reached"](native._replace(text=native.text + " tests/gone.py"), ["tests/gone.py"], ROOT))


class Faults(unittest.TestCase):
    """Remove, add and change each key of the workflow files once. None may be lost."""

    def faults(self, value, path=()):
        """Return each fault as its path, its kind and the function that plants it."""
        items = value.items() if isinstance(value, dict) else enumerate(value) if isinstance(value, list) else ()
        if isinstance(value, dict):
            yield (*path, "added"), "add", lambda parent: parent.update(added="x")
        for key, item in items:
            yield (*path, key), "remove", lambda parent, key=key: parent.pop(key)
            if not isinstance(item, (dict, list)):
                other = not item if isinstance(item, bool) else f"{item} changed"
                yield (*path, key), "change", lambda parent, key=key, other=other: parent.update({key: other}) if isinstance(
                    parent, dict) else parent.__setitem__(key, other)
            yield from self.faults(item, (*path, key))

    def outcome(self, before, after, kind, path):
        view = [[(step.job, *step[1:]) for step in reading.every] for reading in (before, after)]
        if after.unknown:
            return "refused"
        if reader.dropped(before, after, ROOT):
            return "dropped"
        if view[0] != view[1]:
            return "run"
        if set(path) & {*reader.HOSTED_ONLY}:
            return "hosted only"
        if path[0] == "true" and path[1] in {"push", "workflow_dispatch"}:
            return "other event"
        if kind == "remove" and (path[-1] == "if" or path[:2] == ("true", "pull_request")):
            return "still runs"
        return "lost"

    def test_no_fault_in_a_workflow_file_is_lost(self):
        documents, seen = all_documents(), {}
        for file, (document, _) in documents.items():
            if "pull_request" not in document["true"]:
                continue
            before = reader.Reading({file: (document, [])}, [])
            for path, kind, plant in self.faults(document):
                job = document["jobs"].get(path[1], {}) if path[0] == "jobs" and len(path) > 1 else {}
                if not reader.CONDITIONS.get(job.get("if"), True) and path[2:] != ("if",):
                    continue
                changed = copy.deepcopy(document)
                parent = changed
                for key in path[:-1]:
                    parent = parent[key]
                plant(parent)
                after = reader.Reading({file: (changed, [])}, [])
                seen.setdefault(self.outcome(before, after, kind, path), []).append((Path(file).name, kind, *path))
        self.assertGreater(sum(map(len, seen.values())), 500)
        self.assertEqual(seen.get("lost", []), [])
        self.assertGreater(min(len(seen[name]) for name in ("refused", "dropped", "run", "hosted only")), 10)


class Outcome(unittest.TestCase):
    """Run small workflows in a repository of their own."""

    def setUp(self):
        self.enterContext(patch.object(reader, "COMMANDS", (*reader.COMMANDS, "echo .*", "false", "grep .*", "curl .*")))

    def rehearse(self, steps, *, base=None, full=True, dropped=(), staged=None, hook=False, head=JOB, move=None, lean="a"):
        folder = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        root = folder / "source"
        place = root / reader.WORKFLOWS / "a.yml"
        place.parent.mkdir(parents=True)

        def git(*args):
            subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.invalid", *args], cwd=root,
                           check=True, capture_output=True)

        git("init", "-q")
        (root / ".gitignore").write_text("build/\n")
        if move:
            (root / move[0]).write_text("the same text\n" * 9)
        for text in (base or steps, steps):
            if move and (root / ".git/logs/HEAD").exists():
                git("mv", *move)
            place.write_text(head + "".join(f"      - run: {step}\n" for step in text))
            (root / "a.lean").write_text("a" if text is not steps else lean)
            git("add", ".")
            git("commit", "-q", "--allow-empty", "-m", "a")
        if staged:
            (root / "a.txt").write_text(staged)
            git("add", ".")
            (root / "a.txt").write_text("not staged")
        scope, output = QUICK["main"].__globals__, io.StringIO()
        start = subprocess.check_output(["git", "rev-parse", "HEAD^"], cwd=root, text=True).strip()
        outer = {"GIT_DIR": str(root / ".git"), "GIT_INDEX_FILE": str(root / ".git/index")} if hook else {}
        with patch.dict(os.environ, outer), patch.dict(scope, ROOT=root, main_base=lambda _: start), contextlib.redirect_stdout(output):
            code = QUICK["rehearse"](Namespace(full=full, logs=folder / "logs", dropped=[*dropped]))
        return code, output.getvalue()

    def test_only_a_full_pass_is_green(self):
        code, output = self.rehearse(["echo a"])
        self.assertEqual((code, "SHORT CHECKS GREEN" in output), (0, True))
        code, output = self.rehearse(["echo a"], full=False)
        self.assertEqual((code, "GREEN" in output, "not a READY" in output), (0, False, True))

    def test_a_failure_is_red_and_the_other_steps_still_run(self):
        for full in (True, False):
            code, output = self.rehearse(["echo one && false", "echo two"], full=full)
            self.assertEqual(code, 1)
            self.assertIn("1 PASS, 1 FAIL, 0 NOT RUN", output)
            self.assertIn("SHORT CHECKS NOT GREEN", output)
            self.assertIn("    one", output)

    def test_a_missing_tool_is_not_green_and_stops_its_job(self):
        with patch.dict(reader.PROBES, {"a tool": "false"}), patch.object(
                reader, "INSTALLATIONS", (("a tool", ".", ("get-tool",)),)):
            for full in (True, False):
                code, output = self.rehearse(["get-tool", "echo a"], full=full)
                self.assertEqual(code, 2)
                self.assertIn("(needs a tool)", output)
                self.assertIn("0 PASS, 0 FAIL, 2 NOT RUN", output)
                self.assertNotIn("CHECKS GREEN", output)
        with patch.object(shutil, "which", return_value=None):
            code, output = self.rehearse(["echo a"])
        self.assertEqual((code, "0 PASS, 0 FAIL, 1 NOT RUN" in output), (2, True))

    def test_a_tool_that_github_lacks_too_is_not_required(self):
        find = shutil.which
        with patch.object(shutil, "which", side_effect=lambda name, **rest: None if name == "zsh" else find(name, **rest)):
            for full in (True, False):
                code, output = self.rehearse(["echo a"], full=full)
                self.assertEqual((code, "1 PASS, 0 FAIL, 0 NOT RUN" in output), (0, True), output)

    def test_what_it_does_not_know_is_not_run_and_stops_everything(self):
        for full in (True, False):
            for steps in (["echo a", "pipx install uv==0.15.0"], ["echo a", "echo b\n        shell: pwsh"],
                          ["echo a", f"echo b\n      - uses: example/check{SHA}"]):
                code, output = self.rehearse(steps, full=full)
                self.assertEqual((code, output.count("NOT RUN "), "PASS" in output), (2, 1, False), output)
                self.assertIn("SHORT CHECKS NOT GREEN", output)

    def test_the_real_installation_of_the_guide_is_one_probe(self):
        document = all_documents()[str(ROOT / reader.WORKFLOWS / "pages.yml")][0]
        step = next(step for step in document["jobs"]["build"]["steps"] if "Pandoc" in step.get("name", ""))
        text = json.dumps(step["run"]) + f"\n        working-directory: {step['working-directory']}"
        for probe, code in (("true", 0), ("false", 2)):
            for full in (True, False):
                with patch.dict(reader.PROBES, {"Pandoc 3.9.0.2": probe}):
                    result, output = self.rehearse([text], full=full)
                self.assertEqual((result, f"{1 - code // 2} PASS, 0 FAIL, {code // 2} NOT RUN" in output), (code, True), output)

    def test_a_dropped_step_is_red_until_it_is_named(self):
        for full in (True, False):
            code, output = self.rehearse(["echo a"], base=["echo a", "echo b"], full=full)
            self.assertEqual((code, "DROPPED echo b" in output), (1, True))
            self.assertEqual(self.rehearse(["echo a"], base=["echo a", "echo b"], dropped=["echo b"], full=full)[0], 0)
            with patch.dict(os.environ, NOCTIUM_DROPPED="echo c\necho b"):
                self.assertEqual(self.rehearse(["echo a"], base=["echo a", "echo b"], full=full)[0], 0)

    def test_a_renamed_file_counts_with_both_paths(self):
        for form in ("old.md", "new.md"):
            head = JOB.replace("pull_request: ", f"pull_request: {{paths: [{form}]}}")
            for full in (True, False):
                self.assertEqual(self.rehearse(["echo a"], head=head, move=("old.md", "new.md"), full=full)[0], 0, form)

    def test_a_download_finds_no_network(self):
        code, output = self.rehearse(["curl --silent --show-error --max-time 5 http://192.0.2.1/"])
        self.assertEqual((code, "127.0.0.1" in output), (1, True), output)

    def test_the_shell_is_the_one_of_the_step(self):
        self.assertEqual(self.rehearse(["false | echo a"])[0], 0)
        self.assertEqual(self.rehearse(["false | echo a\n        shell: bash"])[0], 1)

    def test_a_changed_lean_file_needs_the_comparison_of_the_theorems(self):
        def compared(command, lean="b", full=True):
            step = QUICK["THEOREMS"]._replace(blocks=(command,))
            with patch.dict(QUICK["main"].__globals__, THEOREMS=step):
                return self.rehearse(["echo a"], base=["echo b", "echo a"], dropped=["echo b"], lean=lean, full=full)

        code, output = compared("grep -qx b a.lean")
        self.assertEqual((code, "2 PASS, 0 FAIL" in output, "SHORT CHECKS GREEN" in output), (0, True, True), output)
        code, output = compared("echo a changed theorem && false")
        self.assertEqual((code, "    a changed theorem" in output, "SHORT CHECKS NOT GREEN" in output), (1, True, True), output)
        code, output = compared("false", full=False)
        self.assertEqual((code, "LATER Compare the published theorems waits for --full" in output), (0, True), output)
        code, output = compared("false", lean="a")
        self.assertEqual((code, "theorems" in output), (0, False), output)

    def test_each_file_of_the_comparison_wakes_it(self):
        for name in ("Noctium/IR.lean", "proofs/HelperCalls.lean", "lakefile.lean", "lean-toolchain", "lake-manifest.json",
                     "docs/proofs.md", "docs/compiler.md", "docs/trust.md", "docs/review/published-statements.json",
                     "scripts/proofs/published-statements.py", "scripts/check-reader-pages.py", "scripts/check-unrun-lean.py"):
            self.assertTrue(QUICK["theorems_reached"]([name], ROOT), name)
            self.assertTrue((ROOT / name).is_file(), name)
        self.assertFalse(QUICK["theorems_reached"](["runtime/src/lib.rs", "docs/guide/first.md"], ROOT))

    def test_the_staged_content_is_checked(self):
        code, output = self.rehearse(["grep -qx good a.txt"], staged="good")
        self.assertEqual((code, "no commit yet" in output), (0, True))
        for hook in (False, True):
            code, output = self.rehearse(["git diff --check HEAD^1 HEAD"], staged="a\n\n", full=False, hook=hook)
            self.assertEqual((code, "new blank line at EOF" in output), (1, True))
            self.assertEqual(self.rehearse(["grep -qx good a.txt"], staged="good", full=False, hook=hook)[0], 0)

    def test_only_the_staged_files_wake_a_slow_command(self):
        with patch.dict(QUICK["main"].__globals__, SLOW={"slow"}):
            for staged in (None, "a"):
                output = self.rehearse(["echo slow .github/workflows/a.yml", "echo slow a.txt", "echo b"], full=False,
                                       base=["echo b"], staged=staged)[1]
                self.assertIn("PASS 0.0s echo slow a.txt" if staged else "PASS 0.0s echo slow .github", output)
                self.assertIn(f"LATER 1 slow commands wait for --full:\n    echo slow {'.github' if staged else 'a.txt'}",
                              output)


if __name__ == "__main__":
    unittest.main()
