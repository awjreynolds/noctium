"""Test the split, the results and the limits of the long checks on GitHub's machines."""

from contextlib import redirect_stdout
from copy import deepcopy
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github/workflows/long-checks.yml"
SPEC = importlib.util.spec_from_file_location("long_checks", ROOT / "scripts/long-checks.py")
checks = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(checks)
EVERY_PULL_REQUEST = True
COMMIT = "a" * 40
INPUTS = {
    "commit": {"type": "string", "required": True},
    "suite": {"type": "choice", "required": True, "options": list(checks.SUITES)},
    "first_seed": {"type": "string", "required": False},
    "request": {"type": "string", "required": False},
}
NAME = ("long-checks ${{ inputs.suite }} ${{ inputs.commit }}"
        "${{ inputs.request && format(' {0}', inputs.request) }}")
PUBLIC = "github.event.repository.private == false"
SETTINGS = {
    "run-name": NAME,
    "permissions": {"contents": "read"},
    "cache-mode": "none",
    "concurrency": {
        "group": "long-checks-${{ inputs.suite }}-${{ inputs.commit }}",
        "cancel-in-progress": False,
        "queue": "max",
    },
    "defaults": {"run": {"shell": "bash"}},
}
JOBS = {
    "plan": {
        "if": PUBLIC,
        "timeout-minutes": "${{ (inputs.suite == 'lean-files' || inputs.suite == 'random-contracts') && 60 || 10 }}",
        "outputs": {
            "build": "${{ steps.build.outputs.digest }}",
            **{name: f"${{{{ steps.plan.outputs.{name} }}}}" for name in ("parts", "count", "machines")},
        },
    },
    "part": {
        "if": PUBLIC,
        "timeout-minutes": "${{ inputs.first_seed && 59 || 90 }}",
        "needs": "plan",
        "strategy": {
            "fail-fast": False,
            "max-parallel": "${{ fromJSON(needs.plan.outputs.machines) }}",
            "matrix": {"part": "${{ fromJSON(needs.plan.outputs.parts) }}"},
        },
    },
    "join": {"timeout-minutes": 10, "needs": ["plan", "part"], "if": f"always() && {PUBLIC}"},
}
HISTORY = "${{ !contains(fromJSON('[\"all-tests\", \"stop-network\"]'), inputs.suite) && 1 || 0 }}"
ACTIONS = {
    "actions/checkout": [
        {"persist-credentials": False, "fetch-depth": 0},
        {"persist-credentials": False, "ref": "${{ inputs.commit }}"},
        {"persist-credentials": False},
        {
            "persist-credentials": False,
            "ref": "${{ inputs.commit }}",
            "fetch-depth": HISTORY,
        },
        {"persist-credentials": False},
        {
            "persist-credentials": False,
            "ref": "${{ inputs.commit }}",
            "path": "tested",
            "fetch-depth": HISTORY,
        },
    ],
    "leanprover/lean-action": [
        {
            name: False
            for name in (
                "auto-config", "build", "test", "lint", "use-mathlib-cache", "use-github-cache",
            )
        }
    ] * 2,
    "actions/setup-node": [{"node-version": "24", "package-manager-cache": False}],
    "actions/upload-artifact": [
        {
            "name": "lean-build-${{ github.run_id }}",
            "path": "${{ runner.temp }}/lean.tar.zst",
            "if-no-files-found": "error",
            "retention-days": 3,
            "compression-level": 0,
            "overwrite": True,
        },
        {
            "name": "long-checks-${{ inputs.suite }}-${{ matrix.part }}"
            "-of-${{ needs.plan.outputs.count }}",
            "path": "${{ runner.temp }}/result/result.json\n"
            "${{ runner.temp }}/result/details.json\n"
            "${{ runner.temp }}/result/faults.json\n"
            "${{ runner.temp }}/result/lean-files.json\n"
            "${{ runner.temp }}/result/release-live.json\n"
            "${{ runner.temp }}/result/either-key-live.json\n"
            "${{ runner.temp }}/result/host-run.json\n"
            "${{ runner.temp }}/result/bounded-live.json\n"
            "${{ runner.temp }}/result/usual-live.json\n"
            "${{ runner.temp }}/result/client-live.json\n",
            "if-no-files-found": "error",
            "retention-days": 3,
            "overwrite": True,
        }
    ],
    "actions/download-artifact": [
        {"name": "lean-build-${{ github.run_id }}", "path": "${{ runner.temp }}/lean-build"},
        {"pattern": "long-checks-*", "path": "${{ runner.temp }}/results"}
    ],
}
PINNED = re.compile(r"^\s+(?:- )?uses: [\w/-]+@[0-9a-f]{40} # v\d+\.\d+\.\d+$")


def loaded():
    script = "puts JSON.dump(YAML.safe_load(File.read(ARGV[0]), aliases: true))"
    text = subprocess.check_output(["ruby", "-ryaml", "-rjson", "-e", script, WORKFLOW], text=True)
    workflow = json.loads(text)
    workflow["on"] = workflow.pop("true")
    return workflow


def step_problems(steps):
    """Compare each use of an action, and refuse an expression inside a shell text."""
    found, used = [], {}
    for step in steps:
        if set(step) - {"name", "id", "if", "uses", "with", "env", "run", "working-directory"}:
            found.append("unknown step setting")
        if "uses" in step:
            used.setdefault(step["uses"].partition("@")[0], []).append(step.get("with"))
        elif "run" not in step or "${{" in step["run"]:
            found.append("an expression stands in a shell text")
    return found if used == ACTIONS else [*found, "other actions or settings of actions"]


def workflow_problems(workflow):
    """Refuse every trigger, permission, machine, limit and setting that was not approved."""
    found = []
    if set(workflow) != {"name", "on", "jobs", *SETTINGS}:
        found.append("other top settings")
    found += [name for name, value in SETTINGS.items() if workflow.get(name) != value]
    inputs = deepcopy(workflow.get("on"))
    for row in ((inputs or {}).get("workflow_dispatch") or {}).get("inputs", {}).values():
        row.pop("description", None)
    if inputs != {"workflow_dispatch": {"inputs": INPUTS}}:
        found.append("other triggers or inputs")
    jobs = workflow.get("jobs", {})
    for name in JOBS.keys() | jobs.keys():
        job = {key: value for key, value in jobs.get(name, {}).items() if key not in ("name", "steps")}
        if job != {"runs-on": "ubuntu-24.04"} | JOBS.get(name, {}):
            found.append(f"other settings of the job {name}")
    return found + step_problems([s for job in jobs.values() for s in job.get("steps", [])])


def places(value, path=()):
    """Name every setting of the workflow, at every depth."""
    rows = value.items() if isinstance(value, dict) else enumerate(value)
    for key, inner in rows:
        yield (*path, key)
        if isinstance(inner, (dict, list)):
            yield from places(inner, (*path, key))


def unchecked(path):
    """These settings change no limit: the names people read, and what a step runs or reads."""
    step = "steps" in path and path[-1] in ("name", "id", "run", "if", "working-directory")
    environment = "steps" in path and "env" in path
    inner = "steps" in path and path.index("steps") == len(path) - 2
    return (step and "with" not in path) or environment or inner or (
        path[-1] in ("name", "description") and "with" not in path)


class Workflow(unittest.TestCase):
    def test_the_workflow_stays_inside_what_was_approved(self):
        self.assertEqual(workflow_problems(loaded()), [])

    def test_a_run_waits_only_for_the_same_suite_and_commit(self):
        for group in ("long-checks", "long-checks-${{ inputs.suite }}"):
            changed = loaded()
            changed["concurrency"]["group"] = group
            with self.subTest(group=group):
                self.assertIn("concurrency", workflow_problems(changed))

    def test_no_job_runs_in_a_private_repository(self):
        for name in JOBS:
            changed = loaded()
            changed["jobs"][name]["if"] = "always()"
            with self.subTest(job=name):
                self.assertIn(f"other settings of the job {name}", workflow_problems(changed))

    def test_the_request_stands_at_the_end_of_the_name(self):
        for name in (NAME.partition("${{ inputs.request")[0], NAME.replace("' {0}'", "'{0}'")):
            changed = loaded() | {"run-name": name}
            with self.subTest(name=name):
                self.assertIn("run-name", workflow_problems(changed))

    def test_the_plan_gives_only_a_divided_suite_more_than_one_machine(self):
        for suite in checks.SUITES:
            said = io.StringIO()
            with self.subTest(suite=suite), redirect_stdout(said), mock.patch.object(
                    checks, "request_problem", return_value=None):
                checks.plan(mock.Mock(commit=COMMIT, suite=suite))
                count = checks.MACHINES if suite in checks.DIVIDED else 1
                if suite in ("lean-files", "random-contracts"):
                    count = 4
                self.assertEqual(said.getvalue().splitlines()[-1], f"machines={count}")

    def test_the_suites_that_read_older_commits_get_the_history_in_both_checkouts(self):
        for job in ("part", "join"):
            [checkout] = [step["with"] for step in loaded()["jobs"][job]["steps"]
                          if step.get("with", {}).get("ref")]
            suites, others, own = re.fullmatch(
                r"\$\{\{ !contains\(fromJSON\('(.*)'\), inputs\.suite\) && (\d) \|\| (\d) \}\}",
                checkout["fetch-depth"]).groups()
            self.assertEqual((json.loads(suites), others, own),
                             (["all-tests", "stop-network"], "1", "0"))
            self.assertLessEqual(set(json.loads(suites)), set(checks.SUITES))

    def test_the_script_starts_where_the_workflow_copies_it(self):
        with TemporaryDirectory() as name:
            alone = shutil.copy(ROOT / "scripts/long-checks.py", name)
            started = subprocess.run([sys.executable, "-B", alone, "--help"], cwd=name,
                                     capture_output=True, text=True, check=False)
        self.assertEqual(started.returncode, 0, started.stderr)

    def test_every_removed_or_changed_setting_is_refused(self):
        workflow, tried = loaded(), 0
        for path in places(workflow):
            if unchecked(path):
                continue
            for planted in ("removed", "changed"):
                changed = deepcopy(workflow)
                holder = changed
                for key in path[:-1]:
                    holder = holder[key]
                if planted == "removed":
                    del holder[path[-1]]
                elif isinstance(holder[path[-1]], (dict, list)):
                    continue
                else:
                    holder[path[-1]] = "planted"
                tried += 1
                with self.subTest(path=path, planted=planted):
                    self.assertNotEqual(workflow_problems(changed), [])
        self.assertGreater(tried, 100)

    def test_every_added_setting_is_refused(self):
        workflow = loaded()
        for path in [(), *places(workflow)]:
            changed = deepcopy(workflow)
            holder = changed
            for key in path:
                holder = holder[key]
            if not isinstance(holder, dict) or "env" in path:
                continue
            holder["planted"] = {"contents": "write"}
            with self.subTest(path=path):
                self.assertNotEqual(workflow_problems(changed), [])

    def test_every_action_has_a_full_id_and_a_version(self):
        lines = [line for line in WORKFLOW.read_text().splitlines() if "uses:" in line]
        self.assertEqual([line for line in lines if not PINNED.match(line)], [])
        self.assertIsNone(PINNED.match("      - uses: actions/checkout@v7"))

    def test_client_network(self):
        suite = "client-network"
        self.assertEqual(checks.SUITES[suite][-1], "python3 -B scripts/proofs/replay-usual-localnet.py"
                         f" --client --output {checks.RESULT_LINK}/client-live.json")
        self.assertEqual(checks.RECORDS[suite], "python3 -B scripts/proofs/usual-trace.py client")
        self.assertEqual(checks.EVIDENCE[suite], "client-live.json")
        self.assertIn(suite, checks.NAMES_COMMIT)

    def test_the_network_run_takes_the_pinned_images_first_and_keeps_its_record(self):
        pins = json.loads(subprocess.check_output(
            [sys.executable, "-B", ROOT / "scripts/project_pins.py"], text=True))
        for suite in ("release-network", "stop-network", "host-recovery", "bounded-network", "usual-network", "client-network"):
            commands, record = checks.SUITES[suite], checks.EVIDENCE[suite]
            self.assertEqual(commands[:2], ["bash scripts/proofs/pull-localnet-images.sh "
                                            f"{pins['node']} {pins['relay']}", checks.FETCH_PARAMETERS])
            self.assertIn(f"/result/{record}\n", WORKFLOW.read_text())
            self.assertTrue(commands[-1].endswith(f"{checks.RESULT_LINK}/{record}"))

    def test_the_workflow_names_no_secret(self):
        text = WORKFLOW.read_text()
        for word in ("secrets", "github.token", "GITHUB_TOKEN", "actions/cache"):
            self.assertNotIn(word, text)

    def test_the_kept_script_is_used_and_not_the_one_of_the_tested_commit(self):
        steps = loaded()["jobs"]["part"]["steps"]
        runs = [step.get("run", "") for step in steps]
        copied = next(i for i, text in enumerate(runs) if text.startswith("cp scripts/long-checks"))
        tested = next(i for i, step in enumerate(steps) if "ref" in step.get("with", {}))
        self.assertLess(copied, tested)
        after = "\n".join(runs[tested:])
        self.assertIn('"$RUNNER_TEMP/long-checks.py" run', after)
        self.assertNotIn("scripts/long-checks.py", after)
        self.assertEqual(steps[-1]["if"], "always()")


    def test_the_faults_are_joined_in_the_tested_checkout_also_after_a_failure(self):
        *_, checkout, joiner = loaded()["jobs"]["join"]["steps"]
        for step in (checkout, joiner):
            suites = re.search(r"^always\(\) && contains\(fromJSON\('(.*)'\), inputs.suite\)$", step["if"])
            self.assertEqual(json.loads(suites[1]), list(checks.RECORDS))
        self.assertEqual(checkout["with"]["path"], joiner["working-directory"])
        self.assertIn('../scripts/long-checks.py records "$SUITE" "$RUNNER_TEMP/results"', joiner["run"])


class Split(unittest.TestCase):
    def test_the_parts_hold_every_seed_once(self):
        parts = [checks.seeds_of(part) for part in range(1, checks.RANDOM_PARTS + 1)]
        self.assertEqual(checks.seed_problems(parts), [])
        self.assertEqual(sum(count for _, count in parts), 2400)
        self.assertEqual((parts[0][0], sum(parts[-1]) - 1), (1001, 3400))

    def test_another_number_of_machines_still_holds_every_seed_once(self):
        for machines in range(1, 17):
            with self.subTest(machines=machines), mock.patch.object(checks, "RANDOM_PARTS", machines):
                parts = [checks.seeds_of(part) for part in range(1, machines + 1)]
                self.assertEqual(checks.seed_problems(parts), [])

    def test_planted_faults_of_the_split_are_found(self):
        good = [checks.seeds_of(part) for part in range(1, checks.RANDOM_PARTS + 1)]
        for index, (first, count) in enumerate(good):
            rest = [*good[:index], *good[index + 1:]]
            for title, parts, words in (
                ("part missing", rest, "did not pass"),
                ("part twice", [*good, good[index]], "ran twice"),
                ("first seed missing", [*rest, (first + 1, count - 1)], "did not pass"),
                ("last seed missing", [*rest, (first, count - 1)], "did not pass"),
            ):
                with self.subTest(title=title, part=index + 1):
                    [problem] = checks.seed_problems(parts)
                    self.assertIn(words, problem)
        self.assertIn("1 seeds ran twice", checks.seed_problems([*good, (2000, 1)])[0])
        self.assertIn("are foreign", checks.seed_problems([*good, (3401, 1)])[0])


class PlantedFaults(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.folder = Path(directory.name)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(ROOT)

    def test_each_machine_runs_its_own_part_with_the_real_options(self):
        sys.path.insert(0, str(ROOT / "scripts"))
        self.addCleanup(sys.path.remove, str(ROOT / "scripts"))
        faults = runpy.run_path(str(ROOT / "scripts/lean-mutations.py"))
        self.assertEqual(checks.parts_of("planted-faults"), checks.MACHINES)
        numbers = []
        for part in range(1, checks.MACHINES + 1):
            prepare, run = checks.commands_of("planted-faults", part)
            for command in (prepare, run):
                with mock.patch.object(sys, "argv", shlex.split(command)[2:]):
                    _, args = faults["arguments"]()
                self.assertEqual((args.reserve, args.names), (5, []))
                self.assertEqual(args.prepare or args.lib, checks.FAULT_LIBRARY)
            self.assertEqual(args.record, f"{checks.RESULT_LINK}/faults.json")
            numbers.append(args.part)
        self.assertEqual(numbers, [f"{part}/{checks.MACHINES}" for part in range(1, checks.MACHINES + 1)])

    def test_a_suite_runs_the_script_of_every_lean_file_that_no_other_workflow_compiles(self):
        local = runpy.run_path(str(ROOT / "scripts/check-unrun-lean.py"))["LOCAL"]
        commands = {command for suite in checks.SUITES for part in range(1, checks.parts_of(suite) + 1)
                    for command in checks.commands_of(suite, part)}
        self.assertEqual(sorted(name for name, (script, option) in local.items()
                                if f"bash {script} {option}".strip() not in commands), [],
                         "add the script of these files to a suite of scripts/long-checks.py")

    def test_all_tests_builds_every_library_module_before_the_tests(self):
        *before, tests = checks.SUITES["all-tests"]
        self.assertIn("run-other-tests.py --built", tests)
        with TemporaryDirectory() as name:
            asked = Path(name) / "asked"
            lake = Path(name) / "lake"
            lake.write_text(f"#!/bin/sh\nprintf '%s\\n' \"$@\" >> {shlex.quote(str(asked))}\n")
            lake.chmod(0o755)
            path = {"PATH": f"{name}{os.pathsep}{os.environ['PATH']}"}
            for command in before:
                if command.startswith("lake ") or "check-unrun-lean.py" in command:
                    subprocess.run(shlex.split(command), cwd=ROOT, env=os.environ | path, check=True)
            built = set(asked.read_text().split())
        library = subprocess.check_output(["git", "ls-files", "Noctium/*.lean"], cwd=ROOT, text=True)
        modules = {file.removesuffix(".lean").replace("/", ".") for file in library.split()}
        self.assertGreater(len(modules), 400)
        self.assertEqual(modules - built, set())

    def test_lean_build_precedes_all_parts(self):
        jobs = loaded()["jobs"]
        plan = jobs["plan"]["steps"]
        self.assertEqual(jobs["part"]["needs"], "plan")
        self.assertEqual(plan[2]["id"], "plan")
        self.assertEqual(plan[-3]["if"], "inputs.suite == 'random-contracts'")
        self.assertEqual(plan[-3]["working-directory"], "runtime")
        self.assertEqual(plan[-3]["run"], jobs["part"]["steps"][-4]["run"])
        self.assertEqual(plan[-2]["env"]["SUITE"], "${{ inputs.suite }}")
        self.assertIn('prepare-lean "$COMMIT" "$SUITE"', plan[-2]["run"])
        self.assertEqual([step["if"] for step in plan[3:-3] + plan[-2:]], ["(inputs.suite == 'lean-files' || inputs.suite == 'random-contracts')"] * 5)
        self.assertIn("cp scripts/long-checks.py", plan[3]["run"])
        self.assertEqual(plan[4]["with"]["ref"], "${{ inputs.commit }}")
        self.assertEqual(plan[-2]["id"], "build")
        self.assertIn('"$RUNNER_TEMP/long-checks.py" prepare-lean', plan[-2]["run"])
        self.assertIn("actions/upload-artifact@", plan[-1]["uses"])
        steps = jobs["part"]["steps"]
        self.assertIn("actions/download-artifact@", steps[-3]["uses"])
        self.assertEqual(steps[-3]["if"], "(inputs.suite == 'lean-files' || inputs.suite == 'random-contracts')")
        self.assertEqual(steps[-2]["env"]["LEAN_BUILD_DIGEST"], "${{ needs.plan.outputs.build }}")
        self.assertEqual(jobs["join"]["name"], "Every part ran and passed")
        self.assertEqual(jobs["part"]["name"], "${{ inputs.suite }} ${{ matrix.part }} of ${{ needs.plan.outputs.count }}")
        self.assertEqual(checks.SUITES["lean-files"], ["lake build noctium", checks.WHOLE_LIBRARY])

    def test_each_machine_checks_its_own_lean_files(self):
        self.assertEqual(checks.parts_of("lean-files"), 4)
        for part in range(1, 5):
            self.assertEqual(checks.commands_of("lean-files", part), [
                f"{checks.LEAN_FILES} --jobs 1 --part {part}/4 --record {checks.RESULT_LINK}/lean-files.json"])

    def test_first_seed_reaches_plan_part_and_join(self):
        for job, field, value in (("plan", "id", "plan"), ("part", "name", "Run the part"),
                                  ("join", "name", "Join the results")):
            step, = [s for s in loaded()["jobs"][job]["steps"] if s.get(field) == value]
            self.assertEqual(step["env"]["FIRST_SEED"], "${{ inputs.first_seed }}")

    def test_random_wrong_commit(self):
        self.refuse_build("random-contracts", "b" * 40)

    def test_damaged_build_fails_the_part(self):
        self.refuse_build("lean-files", COMMIT)

    def refuse_build(self, suite, commit):
        archive = self.folder / "lean-build/lean.tar.zst"
        archive.parent.mkdir()
        archive.write_bytes(b"original")
        digest = checks.build_digest(archive, COMMIT, "42")
        if commit == COMMIT:
            archive.write_bytes(b"modified")
        env = {"RUNNER_TEMP": str(self.folder), "GITHUB_RUN_ID": "42", "LEAN_BUILD_DIGEST": digest}
        args = mock.Mock(suite=suite, part=1, out=self.folder / "result")
        os.chdir(self.folder)
        with (mock.patch.dict(os.environ, env), mock.patch.object(checks, "environment", return_value={}),
              mock.patch.object(checks, "git", return_value=mock.Mock(stdout=commit)),
              mock.patch.object(subprocess, "run") as extract,
              mock.patch.object(checks, "execute", return_value=(0, 1)) as execute,
              self.assertRaisesRegex(SystemExit, "digest")):
            checks.run(args)
        extract.assert_not_called()
        execute.assert_not_called()

    def test_build_requires_same_commit_and_run(self):
        archive = self.folder / "lean.tar.zst"
        archive.write_bytes(b"original")
        digest = checks.build_digest(archive, COMMIT, "42")
        for commit, run in (("b" * 40, "42"), (COMMIT, "43")):
            with (self.subTest(commit=commit, run=run), mock.patch.object(subprocess, "run") as extract,
                  self.assertRaisesRegex(SystemExit, "digest")):
                checks.restore_build(archive, commit, run, digest)
            extract.assert_not_called()

    def test_build_round_trip_preserves_executable_and_library(self):
        os.chdir(self.folder)
        binary = Path(".lake/build/bin/noctium")
        binary.parent.mkdir(parents=True)
        binary.write_bytes(b"binary")
        binary.chmod(0o755)
        module = Path(".lake/build/lib/lean/Noctium.olean")
        module.parent.mkdir(parents=True)
        module.write_bytes(b"module")
        archive = self.folder / "lean-build/lean.tar.zst"
        archive.parent.mkdir()
        digest = checks.pack_build(archive, COMMIT, "42", "lean-files")
        Path(".lake").rename("original")
        env = {"RUNNER_TEMP": str(self.folder), "GITHUB_RUN_ID": "42", "LEAN_BUILD_DIGEST": digest}
        args = mock.Mock(suite="lean-files", part=1, out=self.folder / "result")
        with (mock.patch.dict(os.environ, env), mock.patch.object(checks, "environment", return_value={}),
              mock.patch.object(checks, "git", return_value=mock.Mock(stdout=COMMIT)),
              mock.patch.object(checks, "execute", return_value=(0, 1)) as execute, redirect_stdout(io.StringIO())):
            self.assertEqual(checks.run(args), 0)
        execute.assert_called_once_with(checks.commands_of("lean-files", 1)[0], {"NOCTIUM_LEAN_PREBUILT": "1"})
        self.assertEqual(module.read_bytes(), b"module")
        self.assertEqual(binary.read_bytes(), b"binary")
        self.assertTrue(os.access(binary, os.X_OK))

    def test_the_real_joiner_of_the_lean_files_names_the_parts_that_did_not_run(self):
        folders = [folder for folder in os.environ["PATH"].split(os.pathsep)
                   if not Path(folder, "lean").exists()]
        result = subprocess.run([sys.executable, "-B", "scripts/long-checks.py", "records", "lean-files", str(self.folder)],
                                capture_output=True, text=True, check=False,
                                env={**os.environ, "PATH": os.pathsep.join(folders)})
        self.assertEqual(result.returncode, 1, result.stderr)
        for part in range(1, checks.parts_of("lean-files") + 1):
            self.assertIn(f"FAIL part {part}: no record", result.stdout, result.stderr)

    def test_a_command_writes_into_the_result_folder_at_once(self):
        os.chdir(self.folder)
        for name in ("first", "second"):
            (self.folder / name).mkdir()
            checks.link_results(Path(name))
            Path(checks.RESULT_LINK, "faults.json").write_text(name)
            self.assertEqual((self.folder / name / "faults.json").read_text(), name)

    def join(self, parts):
        for part in parts:
            folder = self.folder / checks.artifact("planted-faults", part)
            checks.write(folder, *part_files("planted-faults", part))
            (folder / "faults.json").write_text(f"record {part}")
        seen = []

        def joiner(command, check):
            self.assertEqual(command[1:-1], ["-B", "scripts/lean-mutations.py", "--reserve", "5", "--join", str(checks.MACHINES)])
            seen.append({path.name: path.read_text() for path in Path(command[-1]).iterdir()})
            return subprocess.CompletedProcess(command, 7)

        with mock.patch.object(checks.subprocess, "run", joiner), mock.patch.object(
                sys, "argv", ["", "records", "planted-faults", str(self.folder)]):
            self.assertEqual(checks.main(), 7)
        self.assertEqual(seen, [{f"{part}.json": f"record {part}" for part in parts}])

    def test_the_joiner_gets_every_record_and_its_answer_counts(self):
        self.join(range(1, checks.MACHINES + 1))

    def test_a_part_without_a_record_is_left_to_the_joiner(self):
        self.join([1, 2, 5])

    def test_the_real_joiner_names_the_parts_that_did_not_run(self):
        result = subprocess.run([sys.executable, "-B", "scripts/long-checks.py", "records", "planted-faults", str(self.folder)],
                                capture_output=True, text=True, check=False)
        self.assertEqual(result.returncode, 1)
        for part in range(1, checks.MACHINES + 1):
            self.assertIn(f"part {part} is missing. Not run: ", result.stdout)


class Request(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(directory.name)
        self.git("init", "-q")
        self.on_branch = self.commit("branch")
        self.git("update-ref", "refs/remotes/origin/work", self.on_branch)
        self.loose = self.commit("fork")

    def git(self, *arguments):
        settings = ["-c", "user.name=Test", "-c", "user.email=test@example.invalid"]
        command = ["git", *settings, "-c", "commit.gpgsign=false", *arguments]
        return subprocess.check_output(command, text=True).strip()

    def commit(self, text):
        self.git("commit", "-q", "--allow-empty", "-m", text)
        return self.git("rev-parse", "HEAD")

    def test_a_commit_on_a_branch_is_accepted(self):
        self.assertIsNone(checks.request_problem(self.on_branch, "build"))

    def test_other_requests_are_refused(self):
        tree = self.git("rev-parse", "HEAD^{tree}")
        for commit, suite, words in (
            (self.loose, "build", "is on no branch"),
            (tree, "build", "is no commit"),
            ("0" * 40, "build", "is no commit"),
            (self.on_branch[:39], "build", "40 lower-case"),
            (self.on_branch.upper() + "\n", "build", "40 lower-case"),
            (self.on_branch + "\n", "build", "40 lower-case"),
            ("--all", "build", "40 lower-case"),
            ("origin/work", "build", "40 lower-case"),
            (self.on_branch, "build; id", "unknown suite"),
            (self.on_branch, "", "unknown suite"),
        ):
            with self.subTest(commit=commit, suite=suite):
                self.assertIn(words, checks.request_problem(commit, suite) or "accepted")


def part_files(suite, part):
    """The two files that a passed part writes."""
    commands = [
        {"command": command, "exitCode": 0, "minutes": 1.0}
        for command in checks.commands_of(suite, part)
    ]
    result = {"commit": COMMIT, "suite": suite, "part": part, "parts": checks.parts_of(suite)}
    result |= {"commands": commands, "minutes": 3.0, "peakMemoryMiB": 5000}
    details = {"workflowCommit": COMMIT, "processors": 4, "largestProcessMiB": 3000}
    details |= {"seeds": None, "counts": None, "failing": None}
    if suite == "random-contracts":
        first, count = checks.seeds_of(part)
        counts = dict.fromkeys(checks.COUNTS, 7)
        counts |= {"contracts": count, "compiled": count - 2, "refusedByCompiler": 2}
        counts["recordingErrors"] = 0
        details |= {"seeds": [first, count], "counts": counts, "failing": {}}
    return result, details


class Join(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.results = Path(directory.name) / "results"

    def folder(self, suite, part):
        return self.results if checks.parts_of(suite) == 1 else (
            self.results / checks.artifact(suite, part))

    @mock.patch.dict(os.environ, FIRST_SEED="90001", RUNNER_TEMP=".", GITHUB_RUN_ID="1",
                     LEAN_BUILD_DIGEST="digest")
    def test_fresh_batches_continue_after_failure_and_discard_stale_reports(self):
        report = self.results.parent / "report.json"

        def execute(command, env):
            start = int(command.split("--seed ")[1].split()[0])
            if start == 90501:
                return 2, 1
            counts = dict.fromkeys(checks.COUNTS, 0)
            failed = {"r90002": ["private result"]} if start == 90001 else {}
            report.write_text(json.dumps({
                **counts, "compiled": 500, "contracts": 500, "compilerRefusals": {},
                "names": [f"r{n}" for n in range(start, start + 500)], "failed": failed,
            }))
            return int(bool(failed)), 1

        args = mock.Mock(suite="random-contracts", part=1, out=self.results)
        said = io.StringIO()
        with (mock.patch.object(checks, "SEED_REPORT", str(report)),
              mock.patch.object(checks, "restore_build"), mock.patch.object(checks, "link_results"),
              mock.patch.object(checks, "environment", return_value={}),
              mock.patch.object(checks, "execute", execute), redirect_stdout(said)):
            self.assertEqual(checks.run(args), 1)
        _, details = checks.read_part(self.results)
        self.assertEqual(details["counts"]["contracts"], 4500)
        self.assertEqual(details["judged"][-1], 95000)
        self.assertIn("unjudged: 90501-91000", said.getvalue())
        self.assertIn("90002", details["failing"])
        self.assertNotIn("private result", json.dumps(details) + said.getvalue())

    @mock.patch.dict(os.environ, FIRST_SEED="90001")
    def test_fresh_overlap_even_when_the_plan_agrees(self):
        suite = "random-contracts"
        original = checks.seeds_of

        def overlap(part):
            first, count = original(part)
            return first - int(part == 2), count

        with mock.patch.object(checks, "seeds_of", overlap):
            for part in range(1, 9):
                result, details = part_files(suite, part)
                first, count = details["seeds"]
                details["judged"] = list(range(first, first + count))
                checks.write(self.folder(suite, part), result, details)
            self.assertIn("seeds in multiple parts: 95000", self.problems(suite))
            self.assertIn("unjudged: 100000", self.problems(suite))

    def test_fresh_limits(self):
        for seed in ("3400", "-1", "1; false", "999999999999999999999"):
            with mock.patch.dict(os.environ, FIRST_SEED=seed), self.assertRaises(SystemExit):
                checks.machines_of("random-contracts")
        with mock.patch.dict(os.environ, FIRST_SEED="90001"):
            self.assertEqual(checks.machines_of("random-contracts"), 8)
            self.assertEqual(checks.seeds_of(8), (125001, 5000))
            self.assertIn("--seed 129501 --count 500", checks.commands_of("random-contracts", 8)[-1])

    @mock.patch.dict(os.environ, FIRST_SEED="90001")
    def test_fresh_verdicts(self):
        suite = "random-contracts"
        self.fill(suite)
        for part in range(1, 9):
            result, details = part_files(suite, part)
            first, count = details["seeds"]
            details["judged"] = list(range(first, first + count))
            checks.write(self.folder(suite, part), result, details)

        def summary(code):
            said = io.StringIO()
            with redirect_stdout(said):
                self.assertEqual(checks.join(mock.Mock(commit=COMMIT, suite=suite,
                                 results=self.results, outcome="success")), code)
            return said.getvalue()

        self.assertIn("40000 judged", summary(0))
        self.assertIn("next first seed: 130001", summary(0))
        details["judged"][0] -= 1
        checks.write(self.folder(suite, 8), result, details)
        self.assertIn("unjudged: 125001", summary(1))
        details["judged"][0] += 1
        details["judged"].append(125001)
        checks.write(self.folder(suite, 8), result, details)
        self.assertIn("duplicate", summary(1))
        details["judged"].pop()
        report = {**details["counts"], "compilerRefusals": {"refusal": 2},
                  "failed": {"r125002": ["secret contract"]}}
        details["counts"], details["failing"] = checks.seed_results(report)
        checks.write(self.folder(suite, 8), result, details)
        text = summary(1)
        self.assertIn("125002", text)
        self.assertIn(checks.digest("secret contract"), text)
        self.assertNotIn("secret contract", text)
        self.assertIn("40000 judged", text)
        shutil.rmtree(self.folder(suite, 1))
        self.assertIn("unjudged: 90001-95000", summary(1))
        self.assertIn("35000 judged", summary(1))

    def fill(self, suite):
        for part in range(1, checks.parts_of(suite) + 1):
            checks.write(self.folder(suite, part), *part_files(suite, part))
            if suite in checks.EVIDENCE:
                (self.folder(suite, part) / checks.EVIDENCE[suite]).write_text(
                    json.dumps({"commit": COMMIT, "part": part}))

    def problems(self, suite, outcome="success"):
        return checks.joined(COMMIT, suite, self.results, outcome)[1]

    def test_lean_file_readers_require_every_part(self):
        suite = "lean-files"
        self.fill(suite)
        runner = runpy.run_path(str(ROOT / "scripts/check-unrun-lean.py"))
        files = {name for name in runner["repository_files"](ROOT) if name.endswith(".lean")}
        graph = runner["imports"](ROOT, files, runner["named_imports"])
        sources = sorted(runner["every"](graph))
        division = runner["divided"](sources, graph, 4)
        self.assertEqual(sorted(sum(division, [])), sources)
        for part, own in enumerate(division, 1):
            files = {name: {"right": True, "peakMiB": 1} for name in own}
            record = {"part": part, "parts": 4, "files": files}
            (self.folder(suite, part) / "lean-files.json").write_text(json.dumps(record))

        def verdict(expected, message):
            for args in (["join", COMMIT, suite, str(self.results), "success"],
                         ["records", suite, str(self.results)]):
                run = subprocess.run([sys.executable, "-B", "scripts/long-checks.py", *args],
                                     capture_output=True, text=True, cwd=ROOT)
                self.assertEqual(run.returncode, expected, run.stdout + run.stderr)
                self.assertIn(message, run.stdout)

        verdict(0, "4 parts")
        missing = self.folder(suite, 3)
        path = missing / "lean-files.json"
        record = json.loads(path.read_text())
        name = division[2][0]
        del record["files"][name]
        path.write_text(json.dumps(record))
        run = subprocess.run([sys.executable, "-B", "scripts/long-checks.py", "records", suite, self.results],
                             capture_output=True, text=True, cwd=ROOT)
        self.assertEqual(run.returncode, 1)
        self.assertIn(f"part 3: not checked: {name}", run.stdout)
        missing.rename(self.results.parent / "missing")
        verdict(1, "part 3: no")

    def test_every_suite_passes_when_all_its_parts_passed(self):
        for suite in checks.SUITES:
            with self.subTest(suite=suite), TemporaryDirectory() as name:
                self.results = Path(name) / "results"
                self.fill(suite)
                self.assertEqual(self.problems(suite), [])

    def test_the_evidence_of_each_suite_is_uploaded_required_and_the_only_other_file(self):
        uploaded = set(re.findall(r"/result/([\w-]+\.json)", WORKFLOW.read_text()))
        self.assertEqual(uploaded, {*checks.RESULT_FILES, *checks.EVIDENCE.values()})
        for suite in checks.SUITES:
            with self.subTest(suite=suite), TemporaryDirectory() as name:
                self.results = Path(name) / "results"
                self.fill(suite)
                last = checks.parts_of(suite)
                folder = self.folder(suite, last)
                place = "" if last == 1 else f"{checks.artifact(suite, last)}/"
                own = checks.EVIDENCE.get(suite)
                for other in sorted({"other.json", *checks.EVIDENCE.values()} - {own}):
                    (folder / other).write_text("{}")
                    self.assertEqual(self.problems(suite), [f"unknown result {place}{other}"])
                    (folder / other).unlink()
                if own:
                    for text, reason in (("", "is no JSON"), ("{}", "is empty"), ("[1]", "is empty")):
                        (folder / own).write_text(text)
                        self.assertEqual(self.problems(suite), [f"part {last}: {own} {reason}"])
                    self.assertTrue(checks.commands_of(suite, last)[-1].endswith(
                        f" {checks.RESULT_LINK}/{own}"))
                    (folder / own).unlink()
                    self.assertEqual(self.problems(suite), [f"part {last}: no {own}"])

    def test_the_record_of_another_commit_is_refused(self):
        for suite in ("release-network", "stop-network", "host-recovery", "bounded-network", "usual-network", "client-network"):
            with self.subTest(suite=suite), TemporaryDirectory() as name:
                self.results = Path(name) / "results"
                self.fill(suite)
                record = checks.EVIDENCE[suite]
                for text in ('{"commit": "foreign"}', json.dumps({"commit": "b" * 40}), '{"node": 1}'):
                    (self.results / record).write_text(text)
                    self.assertEqual(self.problems(suite), [f"part 1: {record} is the record of another commit"])

    def test_a_live_record_is_read_by_the_check_of_the_tested_commit(self):
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        self.results.mkdir()
        bounded = runpy.run_path(str(ROOT / "tests/test_bounded_trace.py"))
        records = {suite: json.loads((ROOT / f"docs/development/{kept}.json").read_text())["live"]
                   for suite, kept in (("release-network", "release-trace"),
                                       ("stop-network", "stop-trace"))}
        records["bounded-network"] = bounded["record"](
            head, bounded["TRACE"]["compiler_digest"]())
        for suite, live in records.items():
            for changed, status in (
                    (live | {"commit": head}, 0), (live | {"commit": "b" * 40}, 1),
                    (live | {"commit": head, "circuitBytes": 1}, 1), ({}, 1)):
                (self.results / checks.EVIDENCE[suite]).write_text(json.dumps(changed))
                result = subprocess.run(
                    [sys.executable, "-B", "scripts/long-checks.py", "records", suite,
                     str(self.results)], cwd=ROOT, capture_output=True, text=True, check=False)
                with self.subTest(suite=suite, commit=changed.get("commit")):
                    self.assertEqual(result.returncode, status, result.stderr)

    def test_a_failed_cancelled_or_skipped_matrix_never_passes(self):
        self.fill("build")
        for outcome in ("failure", "cancelled", "skipped", ""):
            with self.subTest(outcome=outcome):
                self.assertEqual(self.problems("build", outcome), [f"the parts ended with {outcome!r}"])

    def test_no_result_at_all_never_passes(self):
        for suite in checks.SUITES:
            with self.subTest(suite=suite):
                self.assertIn("part 1: no result", self.problems(suite))

    def test_each_missing_part_is_named(self):
        self.fill("random-contracts")
        for part in range(1, checks.RANDOM_PARTS + 1):
            folder = self.folder("random-contracts", part)
            moved = self.results.parent / "moved"
            folder.rename(moved)
            with self.subTest(part=part):
                self.assertEqual(self.problems("random-contracts"), [
                    f"part {part}: no result",
                    f"{checks.seeds_of(part)[1]} seeds did not pass, the first is {checks.seeds_of(part)[0]}"])
            moved.rename(folder)

    def test_a_part_of_another_suite_is_unknown(self):
        self.fill("random-contracts")
        (self.results / "long-checks-build-1-of-1").mkdir()
        self.assertEqual(self.problems("random-contracts"), ["unknown result long-checks-build-1-of-1"])

    def test_a_cancelled_part_shows_its_open_command(self):
        self.fill("build")
        result, details = part_files("build", 1)
        result["commands"][-1] |= {"exitCode": None, "minutes": None}
        checks.write(self.results, result, details)
        self.assertEqual(self.problems("build"), [
            "part 1: not run or not finished: " + checks.SUITES["build"][-1]])

    def test_every_changed_field_is_refused_or_listed(self):
        open_fields = {
            ("result", "minutes"), ("result", "peakMemoryMiB"), ("result", "commands", 0, "minutes"),
            ("details", "workflowCommit"), ("details", "processors"), ("details", "largestProcessMiB"),
        } | {("details", "counts", name) for name in checks.COUNTS if name not in (
            "contracts", "compiled", "entries", "entriesSubmitted", "recordingErrors")}
        good = dict(zip(("result", "details"), part_files("random-contracts", 3), strict=True))
        accepted = set()
        for path in places(good):
            if len(path) == 1 or path[:2] == ("result", "commands") and path[2:3] not in ((), (0,)):
                continue
            for planted in ("removed", "changed"):
                files = deepcopy(good)
                holder = files
                for key in path[:-1]:
                    holder = holder[key]
                if planted == "removed":
                    del holder[path[-1]]
                else:
                    holder[path[-1]] = 9999
                if not checks.part_problems(*files.values(), COMMIT, "random-contracts", 3):
                    self.assertEqual(planted, "changed", path)
                    accepted.add(path)
        self.assertEqual(accepted, open_fields)

    def test_an_added_field_a_failed_seed_and_a_seed_without_verdict_are_refused(self):
        def problems(change):
            files = part_files("random-contracts", 3)
            change(*files)
            return checks.part_problems(*files, COMMIT, "random-contracts", 3)

        self.assertEqual(problems(lambda r, d: None), [])
        self.assertTrue(problems(lambda r, d: r.update(planted=1)))
        self.assertTrue(problems(lambda r, d: d.update(planted=1)))
        self.assertTrue(problems(lambda r, d: r["commands"][0].update(planted=1)))
        self.assertTrue(problems(lambda r, d: r["commands"][0].update(exitCode=False)))
        self.assertTrue(problems(lambda r, d: r["commands"].append(r["commands"][0])))
        self.assertEqual(problems(lambda r, d: d.update(failing={"1301": ["ab withheld"], "1302": ["cd no change tried"]})),
                         ["seeds failed: 1301, 1302 (ab withheld; cd no change tried)"])
        self.assertEqual(problems(lambda r, d: d["counts"].update(compiled=1)), ["a seed has no verdict"])

    def test_every_number_keeps_its_kind_and_no_count_is_negative(self):
        good = dict(zip(("result", "details"), part_files("random-contracts", 3), strict=True))
        numbers = [path for path in places(good) if path[:2] == ("details", "counts") and path[2:]]
        numbers += [("result", "part"), ("result", "parts"), ("details", "seeds", 0), ("details", "seeds", 1)]
        for path in numbers:
            for planted in (True, 1.0, float, -1):
                files = deepcopy(good)
                holder = files
                for key in path[:-1]:
                    holder = holder[key]
                holder[path[-1]] = float(holder[path[-1]]) if planted is float else planted
                with self.subTest(path=path, planted=planted):
                    self.assertTrue(
                        checks.part_problems(*files.values(), COMMIT, "random-contracts", 3))
        result, details = part_files("random-contracts", 3)
        details["counts"] |= {"compiled": -1, "refusedByCompiler": 151}
        self.assertEqual(checks.part_problems(result, details, COMMIT, "random-contracts", 3),
                         ["a count is no whole number from zero"])
        for field in ("part", "parts"):
            result, details = part_files("build", 1)
            result[field] = True
            with self.subTest(field=field):
                self.assertEqual(checks.part_problems(result, details, COMMIT, "build", 1),
                                 [f"{field} is True, not 1"])


class Run(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.out = Path(directory.name) / "out"
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(ROOT)
        mock.patch.object(checks, "environment", lambda: dict(os.environ)).start()
        self.addCleanup(mock.patch.stopall)

    def run_part(self, commands, suite="build", part="1"):
        with (mock.patch.object(checks, "commands_of", lambda *_: commands),
              mock.patch.object(sys, "argv", ["", "run", suite, "--", part, str(self.out)]),
              redirect_stdout(io.StringIO())):
            code = checks.main()
        return code, *checks.read_part(self.out)

    def test_a_failure_stops_the_part_and_leaves_the_rest_not_run(self):
        code, result, _ = self.run_part(["true", "false", "true"])
        self.assertEqual(code, 1)
        self.assertEqual([row["exitCode"] for row in result["commands"]], [0, 1, None])
        self.assertIsNone(result["commands"][2]["minutes"])

    def test_the_commit_comes_from_the_checkout(self):
        code, result, details = self.run_part(["true"])
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
        self.assertEqual((code, result["commit"], details["seeds"]), (0, head, None))
        self.assertEqual(set(result), checks.RESULT_FIELDS)
        self.assertEqual(set(details), checks.DETAIL_FIELDS)

    def test_a_running_command_already_stands_as_not_finished(self):
        copy = self.out.parent / "seen"
        code, _, _ = self.run_part([f"cp -R {self.out} {copy}"])
        self.assertEqual(code, 0)
        self.assertIsNone(checks.read_part(copy)[0]["commands"][0]["exitCode"])

    def test_the_words_of_a_failing_seed_stay_out_of_log_and_result(self):
        report = {name: 1 for name in checks.COUNTS} | {
            "compilerRefusals": {"refusal: plain": 2},
            "failed": {"r1300": ["replay: a private fault"], "r1301": ["refusal: plain"]},
        }
        counts, failing = checks.seed_results(report)
        self.assertEqual(counts["refusedByCompiler"], 2)
        self.assertEqual(failing, {"1300": [checks.digest("replay: a private fault") + " message withheld"]})
        self.assertNotIn("private", json.dumps(failing))
        report["failed"] = {"private words": ["replay: a private fault"]}
        self.assertEqual(list(checks.seed_results(report)[1]), [checks.digest("private words")])
        program = (f"import importlib.util as u; s = u.spec_from_file_location('c', "
                   f"{str(ROOT / 'scripts/long-checks.py')!r}); m = u.module_from_spec(s); "
                   "s.loader.exec_module(m); import os; "
                   "[m.execute(f'echo {w} {t}', dict(os.environ)) for w, t in "
                   "(('shown', ''), ('withheld', m.SEED_REPORT))]")
        log = subprocess.check_output([sys.executable, "-B", "-c", program], text=True)
        self.assertEqual(log.split(), ["shown"])

    def test_a_message_about_the_test_itself_is_named_in_words(self):
        kind = "replay: FAIL changed a#: no trial gave its wires another valid value"
        self.assertEqual(checks.named(kind), checks.digest(kind) + " no change tried")
        self.assertIn("message withheld", checks.named(kind + " of 7"))
        judge = "".join((ROOT / name).read_text() for name in (
            "runtime/src/bin/noctium-replay/dishonest.rs", "scripts/random_contracts.py"))
        for words in checks.PUBLIC:
            with self.subTest(words=words):
                self.assertIn(words, judge)

    def test_a_part_outside_the_suite_is_refused(self):
        for part in ("0", "2", "-1"):
            with self.subTest(part=part), self.assertRaisesRegex(SystemExit, "has the parts 1 to 1"):
                self.run_part(["true"], part=part)


class LiveRun(unittest.TestCase):
    """The real script of the live runs, with stand-ins for every program that it starts."""

    SCRIPT = "scripts/proofs/replay-either-key-localnet.sh"
    STANDINS = {
        "scripts/noctium-dev-env.sh": 'export CARGO_TARGET_DIR="$PWD/runtime/target"',
        "scripts/proofs/either-key-fields.sh": "",
        "runtime/target/debug/examples/native_client": "",
        "bin/cargo": "",
        "bin/node": """case ${2:-} in
prepare) touch "$3/expected.json" "$3/readback.json" ;;
live) echo record > "$3/live.json"; exit "$NODE_ENDS" ;;
esac""",
        "bin/python3": 'echo "$*" >> asked; exit "$CHECK_ENDS"',
    }

    def live(self, option, node=0, check=0):
        """Return the exit code, the kept records and the checks that the script asked for."""
        root = Path(self.enterContext(TemporaryDirectory())).resolve()
        for name, text in self.STANDINS.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(f"#!/bin/bash\n{text}\n")
            (root / name).chmod(0o755)
        shutil.copy(ROOT / self.SCRIPT, root / self.SCRIPT)
        path = f"{root / 'bin'}{os.pathsep}{os.environ['PATH']}"
        env = os.environ | {"PATH": path, "NODE_ENDS": str(node), "CHECK_ENDS": str(check)}
        done = subprocess.run(["bash", self.SCRIPT, *option], cwd=root, env=env,
                              capture_output=True, text=True, check=False)
        asked = root / "asked"
        kept = sorted(path.name for path in (root / "build/experiments").iterdir())
        return done.returncode, kept, asked.read_text().split() if asked.exists() else []

    def test_a_failed_node_or_a_refused_record_never_ends_green(self):
        for option, suite in (((), "stop-network"), (("--release",), "release-network")):
            record = checks.EVIDENCE[suite]
            with self.subTest(suite=suite):
                self.assertIn(" ".join(["bash", self.SCRIPT, *option]), checks.SUITES[suite])
                code, kept, asked = self.live(option)
                self.assertEqual((code, kept), (0, [record]))
                self.assertEqual(["python3", *asked[:-1]], shlex.split(checks.RECORDS[suite]))
                self.assertEqual(Path(asked[-1]).name, record)
                self.assertEqual(self.live(option, node=1), (1, [], []))
                self.assertEqual(self.live(option, check=1)[0], 1)


class Environment(unittest.TestCase):
    def test_a_tested_command_cannot_steer_the_job(self):
        steering = {"GITHUB_ENV": "file", "ACTIONS_RUNTIME_TOKEN": "word", "KEPT": "yes"}
        with mock.patch.dict(os.environ, steering), mock.patch.object(sys, "platform", "other"):
            self.addCleanup(os.chdir, os.getcwd())
            os.chdir(ROOT)
            env = checks.environment()
        self.assertEqual(env["KEPT"], "yes")
        self.assertEqual({"GITHUB_ENV", "ACTIONS_RUNTIME_TOKEN"} & env.keys(), set())
        self.assertRegex(env["RUSTUP_TOOLCHAIN"], r"^\d+\.\d+\.\d+$")


if __name__ == "__main__":
    unittest.main()
