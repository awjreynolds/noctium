from contextlib import redirect_stdout
import importlib
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
overlap = importlib.import_module("evidence_overlap")
tool = importlib.import_module("evidence_tool")

RUN = runpy.run_path(str(ROOT / "scripts/refresh-evidence.py"))
SCOPE = RUN["schedule"].__globals__
GIB = 1024 ** 3
MEET = 'meet() { touch "$MARKS/$step"; for _ in $(seq 200); do [ -e "$MARKS/$1" ] && return; sleep .02; done; exit 9; }\n'
SEEK = 'seek() { touch "$MARKS/$step"; for _ in $(seq 50); do [ -e "$MARKS/$1" ] && return; sleep .02; done; }\n'
SPAN = 'echo "start $step" >> "$MARKS/log"\n'


def node(*after, **options):
    return {"after": list(after), "outputs": [], "overlap": []} | options


class World:
    def __init__(self, folder, graph, bodies, *, owners=None, sandboxed=True):
        self.root, self.graph = Path(folder).resolve() / "checkout", graph
        self.state, self.marks = self.root / "build/state", self.root / "build/marks"
        self.owners, self.sandboxed = owners or {}, sandboxed
        for path in (self.state, self.marks):
            path.mkdir(parents=True)
        self.git("init", "-q")
        for key, value in (("user.name", "Test"), ("user.email", "test@example.org")):
            self.git("config", key, value)
        (self.root / ".gitignore").write_text("build/\n")
        for step in graph.values():
            for output in step["outputs"]:
                (self.root / output).parent.mkdir(parents=True, exist_ok=True)
                (self.root / output).write_text("old\n")
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        for name in ("heavy.py", "ledger.py"):
            (self.root / "build" / name).write_text(
                "import subprocess, sys\nsys.exit(subprocess.call(sys.argv[1:]))\n")
        cases = "".join(f"{name}) {bodies.get(name, ':')} ;;\n" for name in graph)
        self.sandbox = overlap.SANDBOX
        if not self.sandbox.is_file():
            self.sandbox = self.root / "build/without-sandbox"
            self.sandbox.write_text('#!/bin/sh\nshift 2\nexec "$@"\n')
            self.sandbox.chmod(0o755)
        self.driver = self.root / "build/steps.sh"
        self.driver.write_text("set -e\nstep=$1\nwork=$2\n" + MEET + SEEK + SPAN + f"case $step in\n{cases}esac\n"
                               'echo "end $step" >> "$MARKS/log"\necho "completed $step"\n')

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def run(self, free=100 * GIB, source="source"):
        plan = overlap.Overlap(self.graph, lambda name: self.owners.get(name, set()), self.sandboxed)
        usage = type("Usage", (), {"free": free})
        environment = {"MARKS": str(self.marks)}
        with patch.dict(SCOPE, ROOT=self.root, STATE=self.state, DRIVER=self.driver, git=self.git,
                        SANDBOX=self.sandbox), \
                patch.object(SCOPE["shutil"], "disk_usage", return_value=usage), \
                patch.dict(os.environ, environment), redirect_stdout(io.StringIO()) as out:
            order = RUN["dependency_order"](self.graph)
            source = source or RUN["sources"](self.graph)
            RUN["schedule"](self.graph, order, source, self.root / "build", False, plan)
        self.rows = {row.split("\t")[0]: row.split("\t")[1:] for row in out.getvalue().splitlines()[1:]}
        return {name: row[0] for name, row in self.rows.items()}

    def detail(self, name):
        return self.rows[name][2]

    def events(self):
        return (self.marks / "log").read_text().splitlines()

    def together(self, one, two):
        events = self.events()
        spans = [(events.index(f"start {n}"), events.index(f"end {n}")) for n in (one, two)]
        return max(s[0] for s in spans) < min(s[1] for s in spans)

    def commits(self):
        log = self.git("log", "--format=>%s", "--name-only", "HEAD", "--not", self.git("rev-list", "--max-parents=0", "HEAD"))
        found = {}
        for block in log.split(">")[1:]:
            subject, *names = block.split()[-2:] if len(block.split()) < 2 else (
                block.splitlines()[0].split()[-1], *block.splitlines()[1:])
            found[subject] = [name for name in names if name]
        return found


class Worlds(unittest.TestCase):
    def world(self, graph, bodies, **options):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        return World(folder.name, graph, bodies, **options)


class Scheduler(Worlds):
    def test_disjoint_writers_overlap_and_each_commit_names_its_own_step(self):
        world = self.world({"R1": node(outputs=["a"]), "R2": node(outputs=["b"])},
                           {"R1": "echo one > a; meet R2", "R2": "echo two > b; meet R1; sleep .2"})
        self.assertEqual(world.run(), {"R1": "PASS", "R2": "PASS"})
        self.assertTrue(world.together("R1", "R2"))
        self.assertEqual(world.commits(), {"R1": ["a"], "R2": ["b"]})
        self.assertEqual(world.run(), {"R1": "SKIP", "R2": "SKIP"})

    def stay_apart(self, first, second):
        world = self.world({"R1": first, "R2": second},
                           {"R1": "seek R2; sleep .1", "R2": "seek R1; sleep .1"})
        self.assertEqual(world.run(), {"R1": "PASS", "R2": "PASS"})
        self.assertFalse(world.together("R1", "R2"))

    def test_two_owners_of_one_output_stay_apart(self):
        self.stay_apart(node(outputs=["a"]), node(outputs=["a"]))

    def test_two_steps_on_one_port_stay_apart(self):
        self.stay_apart(node(port=41944), node(port=41944))

    def test_two_steps_on_one_cargo_target_stay_apart(self):
        self.stay_apart(node(overlap=["cargo"]), node(overlap=["cargo"]))

    def test_a_step_with_unknown_uses_stays_apart(self):
        self.stay_apart(node(), {"after": [], "outputs": []})

    def test_a_step_that_needs_a_clean_tree_stays_apart_from_a_writer(self):
        self.stay_apart(node(overlap=["tree"]), node(outputs=["a"]))

    def test_an_exclusive_step_stays_apart(self):
        self.stay_apart(node(exclusive=True), node())

    def test_different_ports_overlap_but_only_two_ledgers_run(self):
        graph = {f"R{i}": node(port=41940 + i) for i in range(1, 4)}
        world = self.world(graph, {"R1": "meet R2; sleep .2", "R2": "meet R1; sleep .2"})
        self.assertEqual(set(world.run().values()), {"PASS"})
        self.assertTrue(world.together("R1", "R2"))
        self.assertGreater(world.events().index("start R3"),
                           min(world.events().index("end R1"), world.events().index("end R2")))

    def test_a_measured_step_has_the_refresh_to_itself(self):
        graph = {"R1": node(), "R2": {"after": [], "outputs": [], "measures": True}, "R3": node()}
        world = self.world(graph, dict.fromkeys(graph, "sleep .2"))
        self.assertEqual(set(world.run().values()), {"PASS"})
        self.assertFalse(world.together("R1", "R2") or world.together("R2", "R3"))
        for flag in ("measures", "exclusive"):
            with self.assertRaisesRegex(ValueError, "invalid overlap"):
                RUN["validate"]({"R1": node(**{flag: True})}, {"R1"})

    def test_an_undeclared_write_fails_every_step_that_could_have_made_it(self):
        world = self.world({"R1": node(outputs=["a"]), "R2": node(outputs=["b"]), "R3": node("R1")},
                           {"R1": "echo one > a; meet R2; echo stray > stray; touch build/marks/done",
                            "R2": "echo two > b; meet done; meet R1; sleep .3"})
        self.assertEqual(world.run(), {"R1": "FAILED", "R2": "FAILED", "R3": "BLOCKED"})
        for name in ("R1", "R2"):
            self.assertIn("undeclared changes ['stray'] while R1, R2 ran", world.detail(name))
        self.assertEqual(world.commits(), {})
        self.assertEqual((world.root / "stray").read_text(), "stray\n")
        self.assertFalse(list(world.state.glob("*.json")))

    def test_a_reader_of_an_output_waits_for_its_writer(self):
        world = self.world({"R1": node(outputs=["a"]), "R2": node()},
                           {"R1": "sleep .2; echo one > a", "R2": "cat a"}, owners={"R2": {"R1"}})
        self.assertEqual(set(world.run().values()), {"PASS"})
        self.assertFalse(world.together("R1", "R2"))

    def test_a_crash_leaves_the_other_step_and_its_record_intact(self):
        world = self.world({"R1": node(outputs=["a"]), "R2": node(outputs=["b"]), "R3": node("R2")},
                           {"R1": "echo part > a; meet R2; kill -9 $$", "R2": "echo two > b; meet R1; sleep .3"})
        self.assertEqual(world.run(), {"R1": "FAILED", "R2": "PASS", "R3": "PASS"})
        self.assertEqual((world.root / "a").read_text(), "old\n")
        self.assertEqual(world.commits(), {"R2": ["b"]})
        self.assertEqual(next(world.state.glob("R1.*/partial/a")).read_text(), "part\n")

    def test_a_commit_during_another_step(self):
        graph = {"R1": node(outputs=["a"]), "R2": node(outputs=["b"])}
        wait = "until git cat-file -e HEAD~1 2>/dev/null; do sleep .02; done"
        for command, expected in ((":", "PASS"), ("git status --porcelain", "FAILED"),
                                  ("git rev-parse HEAD", "FAILED"), ("git show HEAD:a", "FAILED"),
                                  ("git status --porcelain -- .gitignore", "PASS")):
            with self.subTest(command):
                world = self.world(graph, {"R1": "echo one > a; meet R2",
                                           "R2": f"echo two > b; meet R1; {wait}; {command}"})
                self.assertEqual(world.run(), {"R1": "PASS", "R2": expected})
                if expected == "FAILED":
                    self.assertIn("read the Git tree while R1 wrote", world.detail("R2"))
                self.assertEqual("R2" in world.commits(), expected == "PASS")

    def test_a_commit_made_by_a_step_fails_the_steps_that_ran_with_it(self):
        world = self.world({"R1": node(outputs=["a"]), "R2": node()},
                           {"R1": "echo one > a; meet R2; git commit -qam stray",
                            "R2": "meet R1; until git cat-file -e HEAD~1 2>/dev/null; do sleep .02; done"})
        self.assertEqual(world.run(), {"R1": "FAILED", "R2": "FAILED"})
        self.assertIn("HEAD changed", world.detail("R2"))

    def test_a_resume_in_the_same_session_repeats_only_what_changed(self):
        graph = {"R1": node(outputs=["a"], port=41944), "R2": node("R1", review=True, review_inputs=["ANSWER"]),
                 "R3": node("R2")}
        world = self.world(graph, {})
        passed, skipped = dict.fromkeys(graph, "PASS"), dict.fromkeys(graph, "SKIP")
        with patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="one", ANSWER="yes"):
            self.assertEqual(world.run(), passed)
            self.assertEqual(world.run(), skipped)
            self.assertEqual(world.run(source="a changed script"), passed)
            with patch.dict(os.environ, ANSWER="no"):
                self.assertEqual(world.run(source="a changed script"), {"R1": "SKIP", "R2": "PASS", "R3": "PASS"})
            with patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="two"):
                self.assertEqual(world.run(), passed)
        with patch.dict(os.environ, ANSWER="yes"):
            os.environ.pop("NOCTIUM_REFRESH_SESSION", None)
            self.assertEqual(world.run(), passed)
            self.assertEqual(world.run(), {"R1": "PASS", "R2": "PASS", "R3": "SKIP"})

    def ledger_world(self, record="echo new > record.json; "):
        pin = "scripts/record-pins/ledger.json"
        graph = {"R1": node(outputs=["record.json", pin], port=41944), "R2": node(outputs=["later"], port=41945)}
        world = self.world(graph, {"R1": record + f"echo digest > {pin}", "R2": "echo two > later"})
        (world.root / "program").write_text("source\n")
        world.git("add", "program")
        world.git("commit", "-qm", "source")
        return world, pin

    def test_a_commit_of_a_record_or_only_its_digest_does_not_repeat_the_step(self):
        for record, committed in (("echo new > record.json; ", 2), ("", 1)):
            world, _ = self.ledger_world(record)
            with self.subTest(committed), patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="one"):
                self.assertEqual(world.run(source=None), {"R1": "PASS", "R2": "PASS"})
                self.assertEqual(len(world.commits()["R1"]), committed)
                self.assertEqual(world.run(source=None), {"R1": "SKIP", "R2": "SKIP"})

    def test_a_record_or_digest_that_differs_alone_repeats_the_step(self):
        world, pin = self.ledger_world()
        with patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="one"):
            world.run(source=None)
            for name in ("record.json", pin):
                (world.root / name).write_text("other\n")
                world.git("commit", "-qam", "changed by hand")
                self.assertEqual(world.run(source=None), {"R1": "PASS", "R2": "SKIP"})

    def test_a_ledger_step_is_skipped_only_in_its_own_named_session(self):
        world, _ = self.ledger_world()
        with patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="one"):
            world.run(source=None)
            self.assertEqual(world.run(source=None)["R1"], "SKIP")
        with patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="two"):
            self.assertEqual(world.run(source=None)["R1"], "PASS")
        with patch.dict(os.environ, NOCTIUM_REFRESH_SESSION=""):
            for _ in range(2):
                self.assertEqual(world.run(source=None)["R1"], "PASS")

    def test_the_next_step_starts_without_waiting_for_the_group(self):
        world = self.world({"R1": node(), "R2": node(), "R3": node("R1")},
                           {"R2": "meet R3; sleep .2", "R3": "meet R2"})
        self.assertEqual(set(world.run().values()), {"PASS"})
        self.assertTrue(world.together("R2", "R3"))

    def test_without_a_sandbox_every_step_runs_alone(self):
        world = self.world({"R1": node(), "R2": node()}, {"R1": "seek R2; sleep .1", "R2": "seek R1; sleep .1"},
                           sandboxed=False)
        self.assertEqual(set(world.run().values()), {"PASS"})
        self.assertFalse(world.together("R1", "R2"))

    def test_disk_limits(self):
        graph = {f"R{i}": node() for i in range(1, 8)}
        for free, expected in ((60 * GIB - 1, 0), (60 * GIB, 1), (70 * GIB - 1, 1), (70 * GIB, 5)):
            running = {}
            for name in graph:
                if overlap.fits(name, graph[name], running, overlap.heavy_slots(free),
                                overlap.Overlap(graph, lambda name: set(), True)):
                    running[name] = graph[name]
            self.assertEqual(len(running), expected)
        world = self.world({"R1": node(), "R2": node(light=True)}, {})
        self.assertEqual(world.run(free=60 * GIB - 1), {"R1": "BLOCKED", "R2": "PASS"})
        self.assertEqual(world.detail("R1"), "below 60 GiB")


class Blame(unittest.TestCase):
    def test_an_unknown_file_is_held_against_every_running_step(self):
        graph = {"R1": node(outputs=["a"]), "R2": node(outputs=["b"]), "R3": node()}
        board = overlap.Board(overlap.Overlap(graph, lambda name: set(), True))
        for name in ("R1", "R2"):
            board.start(name, graph[name], "head")
        log = Path("no log")
        self.assertEqual(board.judge("R1", "head", {"a", "b"}, log), "")
        self.assertIn("['stray'] while R1, R2 ran", board.judge("R1", "head", {"a", "stray"}, log))
        board.stop("R1")
        self.assertIn("['stray'] while R1, R2 ran", board.judge("R2", "head", {"b"}, log))
        board.stop("R2")
        board.start("R3", graph["R3"], "head")
        self.assertEqual(board.judge("R3", "head", set(), log), "")
        self.assertIn("HEAD changed", board.judge("R3", "other", set(), log))


class Order(unittest.TestCase):
    def test_driver_reserves_transitive_build_and_ledger_writes(self):
        import evidence_resources as resources
        graph = json.loads(RUN["GRAPH"].read_bytes())
        found = resources.inspect_graph(ROOT, graph, RUN["DRIVER"].read_text())
        self.assertIn("tests/scalars/replay-bounded-scalars.sh", found["R6-i5"]["cargo"])
        for name, node in graph.items():
            if "port" in node:
                bad = {k: v for k, v in node.items() if k != "port"}
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "port"):
                    resources.check({**graph, name: bad}, found)
            for tag in ("lake", "cargo", "native-220"):
                if tag not in node.get("overlap", []):
                    continue
                if tag == "native-220" and name not in ("R9a", "R9b"):
                    continue
                bad = dict(node, overlap=[x for x in node["overlap"] if x != tag])
                with self.subTest(name=name, tag=tag), self.assertRaisesRegex(ValueError, name + ":"):
                    resources.check({**graph, name: bad}, found)

    def test_indirect_writes_require_declarations(self):
        import evidence_resources as resources
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "wrapper.py").write_text('import subprocess\nsubprocess.run(["bash", "inner.sh"])\n')
            for command, message in (("cargo +1.100.0 build", "cargo"), ("lake build A", "Lake"),
                                     ("lean -o x.olean A.lean", "Lake"), ("docker run image", "Docker")):
                (root / "inner.sh").write_text(command)
                found = resources.inventory(root, "  R3) proof wrapper ;;", ["wrapper.py", "inner.sh"])
                with self.subTest(command=command), self.assertRaisesRegex(ValueError, message):
                    resources.check({"R3": {"overlap": []}}, found)

    def test_the_longest_remaining_chain_starts_first(self):
        graph = {"R1": node(seconds="50"), "R2": node(seconds="10"), "R3": node("R2", seconds="5 + 60..70 tail")}
        self.assertEqual(overlap.remaining(graph, tuple(graph)), {"R1": 50, "R2": 85, "R3": 75})
        for step in graph.values():
            del step["overlap"]
        started = []

        def run(name, *args):
            started.append(name)
            return "PASS", "log", 1

        with tempfile.TemporaryDirectory() as tmp, patch.dict(
                SCOPE, STATE=Path(tmp), changed=set, run_step=run), redirect_stdout(io.StringIO()):
            RUN["schedule"](graph, tuple(graph), "source", Path(tmp), False)
        self.assertEqual(started, ["R2", "R3", "R1"])

    def test_bounded_manifest_uses_a_checkout_relative_source(self):
        replay = runpy.run_path(str(ROOT / "scripts/proofs/replay-bounded-scalars-finality.py"))
        prepare = replay["prepare"]
        calls = []

        def record(*args, **kwargs):
            calls.append(args)
            if "compile" in args:
                raise InterruptedError("captured compiler arguments")

        with tempfile.TemporaryDirectory() as tmp, patch.dict(prepare.__globals__, run=record):
            with self.assertRaisesRegex(InterruptedError, "captured compiler arguments"):
                prepare({}, Path(tmp) / "run")
        self.assertEqual(calls[-1][calls[-1].index("compile") + 1], "examples/BoundedScalars.lean")

    def test_driver_reserves_the_tool_directory_and_builds_imports(self):
        driver = RUN["DRIVER"].read_text()
        self.assertNotIn('"$work/tools"', driver)
        self.assertIn("bash scripts/compare-emissions.sh", driver.split("  R1)\n")[1].split(";;")[0])
        emission = (ROOT / "scripts/compare-emissions.sh").read_text()
        self.assertIn("examples/openzeppelin/ConfidentialToken.olean", emission.split("pin_review.py")[0])
        policy = driver.split("  R6-a0)\n")[1].split("proof check-bounded-scalars-policy")[0]
        for module in ("BoundedScalarsRelation", "BoundedScalarsImpact"):
            self.assertIn("Noctium.Verification." + module, policy)

    def test_rotation_fixture_belongs_only_to_the_offline_replacement_test(self):
        inputs = importlib.import_module("live_inputs")
        fixture = "tests/native-second-authority-rotation-state-fixture.json"
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / fixture).parent.mkdir()
            (root / fixture).touch()
            source = root / "runtime/src/proof/maintenance_proposal/tests/replacement.rs"
            source.parent.mkdir(parents=True)
            source.write_text(f'let path = "{fixture}";')
            self.assertNotIn(fixture, inputs.program_files(root, "--lib"))
            source.write_text(f'include_str!("../../../../../{fixture}");')
            self.assertIn(fixture, inputs.program_files(root, "--lib"))
            source.unlink()
            (root / "runtime/src/lib.rs").write_text(f'let path = "{fixture}";')
            self.assertIn(fixture, inputs.program_files(root, "--lib"))

    def test_the_real_graph(self):
        graph = json.loads(RUN["GRAPH"].read_bytes())
        plan = RUN["overlap_of"](graph)
        plan.sandboxed = True
        self.assertIn("cargo", plan.apart("R7-a", "R6-h"))
        without_cargo = RUN["overlap_of"](graph | {"R7-a": graph["R7-a"] | {"overlap": []}})
        without_cargo.sandboxed = True
        for other in ("R9d-Ticket-pair", "R9d-Bounded", "R9d-Initializer"):
            self.assertIn("clean tree", without_cargo.apart("R7-a", other))
        for one, two, reason in (
                ("R9c", "R9d-Confidential", "port 29944"), ("R9b", "R9d-Layout", "clean tree"),
                ("R9d-Bounded", "R9d-Pairs", "port 39944"), ("R6-h", "R6-k", "cargo"),
                ("R6-i5", "R9d-Confidential", "cargo"),
                ("R6-processor", "R6-b", "runs alone"), ("R13c", "R6-b", "runs alone"),
                ("R4", "R6-b", "runs alone"), ("R7-a", "R9d-Ticket-pair", "cargo"),
                ("R1a", "R6-h", "cargo"), ("R9d-Outcomes", "R9a", "clean tree"),
                ("R7-a", "R9d-Bounded", "cargo"), ("R7-a", "R9d-Initializer", "cargo"),
                ("R7-a", "R6-a4", "clean tree"), ("R9a", "R7-a", "clean tree")):
            self.assertIn(reason, plan.apart(one, two))
        self.assertIn("R9d-deployment", plan.owners("R6-h"))
        self.assertNotIn("R9b", plan.owners("R6-h"))
        for pair in (("R9b", "R6-b"), ("R9b", "R6-g"), ("R9b", "R6-h"), ("R6-e", "R9d-Bounded"), ("R6-g", "R6-a4")):
            self.assertEqual(plan.apart(*pair), "")
        for name, step in graph.items():
            for other in graph:
                if name != other and not plan.apart(name, other):
                    self.assertFalse(set(step["outputs"]) & set(graph[other]["outputs"]))

    def test_rust_includes_only_block_the_named_pin_unless_another_read_is_dynamic(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            graph = {"R1": node(overlap=["cargo"]),
                     "R2": node(outputs=["scripts/record-pins/live-receipts.json"]),
                     "R3": node(outputs=["scripts/record-pins/private-claim-manifest.sha256"])}
            driver = 'include_str!("../../scripts/record-pins/private-claim-manifest.sha256")'
            for extra, owners in (("", {"R3"}), ('format!("scripts/record-pins/{name}")', {"R2", "R3"})):
                (root / "lib.rs").write_text(driver + "\n" + extra)
                reads = overlap.Reads(root, graph, "", ["lib.rs"])
                self.assertEqual(reads.owners("R1"), owners)

    def test_names_in_called_programs_count_as_reads(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, text in (("a.sh", "python3 b.py"), ("b.py", "import helper"),
                               ("helper.py", 'open("data/record.json")'), ("lib.rs", 'include_str!("rust.json")')):
                (root / name).write_text(text)
            graph = {"R1": node(), "R2": node(outputs=["data/record.json"]), "R3": node(outputs=["rust.json"]),
                     "R4": node(overlap=["cargo"])}
            (root / "runtime/tests").mkdir(parents=True)
            (root / "runtime/tests/live.rs").write_text('include_str!("receipt.json")')
            (root / "runtime/src/tests").mkdir(parents=True)
            (root / "runtime/src/tests/unit.rs").write_text('recorded_run("unit.json")')
            graph |= {"R7": node(outputs=["unit.json"]), "R5": node(outputs=["receipt.json"]), "R6": node(overlap=["cargo"])}
            driver = ("  R1)\n    bash a.sh ;;\n  R4)\n    cargo check --tests --lib ;;\n"
                      "  R6)\n    cargo check --test live ;;\n")
            names = ["a.sh", "b.py", "helper.py", "lib.rs", "runtime/tests/live.rs",
                     "runtime/src/tests/unit.rs"]
            reads = overlap.Reads(root, graph, driver, names)
            self.assertEqual(reads.owners("R1"), {"R2"})
            self.assertEqual(reads.owners("R4"), {"R3", "R7"})
            self.assertEqual(reads.owners("R6"), {"R3", "R5"})
            (root / "helper.py").write_text('open(f"scripts/record-pins/{owner}.json")')
            graph["R8"] = node(outputs=["scripts/record-pins/ledger.json"])
            self.assertEqual(overlap.Reads(root, graph, driver, names).owners("R1"), {"R8"})


class Tools(unittest.TestCase):
    def test_which_git_commands_depend_on_the_tree(self):
        root = ROOT.resolve()
        for command, expected in (
                ("status --porcelain", True), ("status --porcelain -- .", True), ("status -- docs", True),
                ("status -- runtime/src", False), ("diff HEAD", True), ("rev-parse HEAD", True),
                ("rev-parse --git-common-dir", False), ("log -1 --format=%H", True),
                ("log -1 --format=%H -- Noctium", False), ("show abc:docs/a", False), ("show HEAD:docs/a", True),
                ("archive HEAD", True), ("ls-files -z", False), ("stash", True), ("-C docs status", True),
                ("-C / status", False), ("status -- :(exclude)docs", True)):
            with self.subTest(command):
                self.assertEqual(tool.reads_tree(command.split(), root, root, ["docs/a"]), expected)

    def test_lake_builds_take_turns(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp).resolve()
            lake = folder / "real"
            lake.write_text(f'#!/bin/bash\necho start >> {folder}/log\nsleep .2\necho end >> {folder}/log\n')
            lake.chmod(0o755)
            with patch.object(overlap.shutil, "which", return_value=str(lake)):
                overlap.tools(folder / "tools", ROOT, {}, folder / "lock")
            for command, expected in (("build", ["start", "end"] * 2), ("env", ["start", "start", "end", "end"])):
                jobs = [subprocess.Popen([folder / "tools/lake", command]) for _ in range(2)]
                self.assertEqual([job.wait() for job in jobs], [0, 0])
                self.assertEqual((folder / "log").read_text().split(), expected)
                (folder / "log").unlink()

    def test_quiet_waits_for_other_jobs_and_is_removed_after_a_failure(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, NOCTIUM_REFRESH_QUIET="1"):
            slots = Path(tmp)
            holder = subprocess.Popen(
                [sys.executable, "-c", "import fcntl,sys,time\nh=open(sys.argv[1],'a')\n"
                 "fcntl.flock(h,2)\nprint(flush=True)\ntime.sleep(1)\nopen(sys.argv[2],'w').close()", str(slots / "slot-0"),
                 str(slots / "ended")], stdout=subprocess.PIPE)
            holder.stdout.readline()
            with self.assertRaisesRegex(RuntimeError, "measured step failed"), overlap.Quiet(slots):
                self.assertTrue((slots / "ended").exists())
                self.assertEqual(holder.wait(60), 0)
                self.assertEqual((slots / "QUIET").read_bytes(), (str(Path.cwd().resolve()) + "\n").encode())
                raise RuntimeError("measured step failed")
            holder.stdout.close()
            self.assertFalse((slots / "QUIET").exists())

    def test_quiet_interrupt_removes_only_its_own_flag(self):
        for owner in ("ours", "existing", "replacement"):
            with self.subTest(owner=owner), tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, NOCTIUM_REFRESH_QUIET="1"):
                flag = Path(tmp) / "QUIET"
                other = b"/another/worktree\n"
                if owner == "existing":
                    flag.write_bytes(other)

                def interrupt(_):
                    if owner == "replacement":
                        flag.rename(flag.with_suffix(".old"))
                        flag.write_bytes(other)
                    raise KeyboardInterrupt("slot wait interrupted")

                with patch.object(overlap.Quiet, "busy", return_value=True), patch.object(overlap.time, "sleep", interrupt):
                    with self.assertRaisesRegex(KeyboardInterrupt, "slot wait interrupted"), overlap.Quiet(flag.parent):
                        self.fail("measurement started during interruption")
                if owner == "ours":
                    self.assertFalse(flag.exists())
                else:
                    self.assertEqual(flag.read_bytes(), other)

    def test_quiet_preserves_an_existing_owner(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, NOCTIUM_REFRESH_QUIET="1"):
            flag = Path(tmp) / "QUIET"
            owner = b"/another/worktree\n"
            flag.write_bytes(owner)
            with overlap.Quiet(flag.parent):
                self.assertEqual(flag.read_bytes(), owner)
            self.assertEqual(flag.read_bytes(), owner)

    def test_quiet_removes_its_file_when_writing_fails(self):
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, NOCTIUM_REFRESH_QUIET="1"):
            flag = Path(tmp) / "QUIET"
            original = Path.open

            def fail_write(path, mode):
                self.assertEqual((path, mode), (flag, "x"))
                stream = original(path, mode)
                self.enterContext(patch.object(stream, "write", side_effect=OSError("disk full")))
                return stream

            with patch.object(Path, "open", fail_write), self.assertRaisesRegex(RuntimeError, "cannot write QUIET"):
                with overlap.Quiet(flag.parent):
                    self.fail("measurement started without a QUIET owner")
            self.assertFalse(flag.exists())


if __name__ == "__main__":
    unittest.main()
