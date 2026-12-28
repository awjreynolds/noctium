"""Check the pin scan, the map of a change and the dry start of the refresh steps."""
from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import evidence_overlap
import evidence_pins as pins
import evidence_start as dry
import evidence_touch as touch
import pending_evidence

GRAPH = {
    "R1": {"after": [], "outputs": ["out/fixture.json"], "seconds": "10", "overlap": ["lake"]},
    "R2": {"after": ["R1"], "outputs": [], "seconds": "20", "products": ["model"], "overlap": []},
    "R3": {"after": ["R2"], "outputs": [], "seconds": "30", "overlap": []},
    "R4": {"after": ["R1"], "outputs": [], "seconds": "400"},
    "R6-core": {"after": ["R1"], "outputs": [], "seconds": "5"},
    "R9b": {"after": ["R1"], "outputs": ["scripts/record-pins/live.json"], "seconds": "50", "port": 41944},
    "R16-quick": {"after": ["R4"], "outputs": []},
}
DRIVER = '''  R1)
    proof emit ;;
  R2)
    bash "$P/build.sh" "$work/model" ;;
  R3)
    proof compare --model "$work/../R2.current/model" ;;
  R4)
    true ;;
  R6-core)
    proof core ;;
  R9b)
    proof live
    record_pins write live ;;
  R16-quick)
    true ;;
'''


class Repository(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        for name, text in {"proofs/A.lean": "a", "proofs/B.lean": "b", "Noctium/Core.lean": "import Noctium.Base\n",
                           "Noctium/Base.lean": "base", "out/fixture.json": "{}", "docs/result.json": "{\"run\": 1}",
                           "scripts/localnet10/stack.mjs": "", "scripts/noctium-dev-env.sh": "",
                           pins.GRAPH: json.dumps(GRAPH), pins.DRIVER: DRIVER}.items():
            self.write(name, text)
        self.write("scripts/proofs/emit.py", 'MODEL = "' + "e" * 64 + '"\n')
        self.write("scripts/proofs/build.sh", f"echo '{self.sha('out/fixture.json')}'\n")
        self.write("scripts/proofs/compare.py", f'''SOURCES = {{"proofs/A.lean": "{self.sha('proofs/A.lean')}"}}
RETAINED = "docs/result.json"
REPORT = "{self.sha('docs/result.json')}"
LONE = "{self.sha('proofs/B.lean')}"
''')
        self.write("scripts/proofs/core.py", "")
        self.write("scripts/proofs/live.py", "")
        self.write("scripts/record-pins/live.json", json.dumps({"docs/result.json": self.sha("docs/result.json")}))
        self.write(pins.CORE, json.dumps({name: self.sha(name) for name in ("Noctium/Base.lean", "Noctium/Core.lean")}))
        self.write(pins.INPUTS, json.dumps(
            [["R3", "proofs/A.lean", self.sha("proofs/A.lean"), "scripts/proofs/compare.py"]]))
        self.write(pins.EMISSIONS, json.dumps({"case": {"pins": {"emitted": {
            "sha256": "e" * 64, "holders": ["scripts/proofs/emit.py"]}}}}))
        self.git("init", "-q")
        self.commit()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def sha(self, name):
        return pins.sha((self.root / name).read_bytes())

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args], cwd=self.root,
                       check=True, capture_output=True)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "state")

    def wrong(self):
        return {(pin.step, pin.holder, pin.path) for pin in pins.scan(self.root)[0]}


class Pins(Repository):
    def test_every_pinned_file_is_refused_after_a_change_with_its_holder_step_and_command(self):
        self.assertEqual(self.wrong(), set())
        compare = "scripts/proofs/compare.py"
        for path, holders in {
                "proofs/A.lean": {("R3", compare)}, "proofs/B.lean": {("R3", compare)},
                "docs/result.json": {("R3", compare), ("R9b", "scripts/record-pins/live.json")},
                "out/fixture.json": {("R2", "scripts/proofs/build.sh")},
                "Noctium/Base.lean": {("R6-core", pins.CORE)}, "Noctium/Core.lean": {("R6-core", pins.CORE)}}.items():
            before = (self.root / path).read_text()
            for after in (before + " ", None):
                with self.subTest(path=path, after=after):
                    if after is None:
                        (self.root / path).unlink()
                    else:
                        self.write(path, after)
                    self.assertEqual(self.wrong(), {(step, holder, path) for step, holder in holders})
                    for pin in pins.scan(self.root)[0]:
                        for part in (path, pin.holder, pin.pinned, f"Step {pin.step} "):
                            self.assertIn(part, str(pin))
                        self.assertIn("--base REV" if pin.step == "R9b" else f"--step {pin.step}", str(pin))
                self.write(path, before)
        self.assertEqual(self.wrong(), set())

    def test_every_digest_is_refused_after_an_edit_or_named_as_not_compared(self):
        names = [pins.CORE, pins.INPUTS, pins.EMISSIONS, "scripts/record-pins/live.json",
                 "scripts/proofs/compare.py", "scripts/proofs/build.sh", "scripts/proofs/emit.py"]
        silent = set()
        for name in names:
            before = (self.root / name).read_text()
            for match in pins.DIGEST.finditer(before):
                self.write(name, before[:match.start()] + "0" * 64 + before[match.end():])
                if not self.wrong():
                    silent.add((name, before[:match.start()].rsplit("\n", 1)[-1].strip()))
            self.write(name, before)
        self.assertEqual(silent, {("scripts/proofs/compare.py", 'LONE = "'), ("scripts/proofs/build.sh", "echo '")})

    def test_a_renamed_file_keeps_a_value_and_loses_a_named_pin(self):
        for name in ("proofs/A.lean", "proofs/B.lean", "Noctium/Base.lean"):
            (self.root / name).rename(self.root / name.replace("/", "/New"))
        self.git("add", "-A")
        self.assertEqual(self.wrong(), {("R3", "scripts/proofs/compare.py", "proofs/A.lean"),
                                        ("R6-core", pins.CORE, "Noctium/Base.lean")})

    def test_the_catalogue_names_the_step_before_the_nearest_command(self):
        rows = json.loads((self.root / pins.INPUTS).read_text())
        self.write(pins.INPUTS, json.dumps([["R4", *row[1:]] for row in rows]))
        self.write("proofs/B.lean", "changed")
        self.assertEqual(self.wrong(), {("R4", "scripts/proofs/compare.py", "proofs/B.lean")})

    def test_a_twin_does_not_hide_a_change_but_a_lost_twin_looks_like_a_rename(self):
        self.write("proofs/Twin.lean", "b")
        self.commit()
        self.write("proofs/B.lean", "changed")
        self.assertEqual(self.wrong(), {("R3", "scripts/proofs/compare.py", "proofs/B.lean")})
        (self.root / "proofs/B.lean").unlink()
        self.assertEqual(self.wrong(), set())

    def test_a_missing_core_row_is_refused(self):
        rows = json.loads((self.root / pins.CORE).read_text())
        self.write(pins.CORE, json.dumps({"Noctium/Core.lean": rows["Noctium/Core.lean"]}))
        self.assertEqual(self.wrong(), {("R6-core", pins.CORE, "Noctium/Base.lean")})
        self.assertIn("does not pin this file", str(pins.scan(self.root)[0][0]))

    def test_an_older_version_stays_stale_after_more_commits(self):
        for text in ("second", "third"):
            self.write("proofs/B.lean", text)
            self.commit()
            self.assertEqual(self.wrong(), {("R3", "scripts/proofs/compare.py", "proofs/B.lean")})

    def test_a_shallow_checkout_is_refused(self):
        self.write("proofs/B.lean", "second")
        self.commit()
        with tempfile.TemporaryDirectory() as folder:
            subprocess.run(["git", "clone", "-q", "--depth=1", f"file://{self.root}", folder], check=True)
            with self.assertRaisesRegex(ValueError, "full history"):
                pins.scan(Path(folder))


class Open(unittest.TestCase):
    pin = pins.Pin("R3", "proofs/A.lean", "tool.py", "a" * 64, "b" * 64, "run it")

    def test_each_field_of_an_open_pin_is_checked(self):
        row = {"record": self.pin.record, "step": "R3", "reason": "not renewed", "digest": "a" * 64}
        waiting = pending_evidence.pending([row])
        pending_evidence.check_pins([self.pin], waiting)
        with self.assertRaisesRegex(ValueError, "(?s)proofs/A.lean: tool.py pins a{64}.*Step R3.*run it.*1 pins"):
            pending_evidence.check_pins([self.pin], {})
        with self.assertRaisesRegex(ValueError, "fit again"):
            pending_evidence.check_pins([], waiting)
        for change, message in (({"digest": "c" * 64}, "pending record changed"), ({"step": "R4"}, "wrong renewal"),
                                ({"record": "pin:tool.py#other"}, "proofs/A.lean: tool.py pins"),
                                ({"reason": " "}, "invalid pending"), ({"extra": "x"}, "invalid pending")):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, message):
                pending_evidence.check_pins([self.pin], pending_evidence.pending([row | change]))

    def test_a_stale_pin_is_no_growth_without_a_source_change(self):
        pending_evidence.growth({}, {self.pin.record: {}}, True)

    def test_hold_lists_new_pins_keeps_old_reasons_and_drops_renewed_ones(self):
        with tempfile.TemporaryDirectory() as folder, redirect_stdout(io.StringIO()):
            root = Path(folder)
            path = root / pending_evidence.LIST
            path.parent.mkdir(parents=True)
            other = pins.Pin("R4", "proofs/B.lean", "tool.py", "c" * 64, "d" * 64, "run it")
            rows = [{"record": name, "step": "R3", "reason": "first", "digest": "a" * 64}
                    for name in ("report", self.pin.record, "pin:tool.py#renewed")]
            path.write_text(json.dumps({"sources": "", "reviewed": {}, "pending": rows}))
            with patch.object(pins, "scan", return_value=([self.pin, other], 0)):
                with self.assertRaisesRegex(ValueError, "needs a reason"):
                    pending_evidence.hold(root, " ")
                pending_evidence.hold(root, "second")
            found = json.loads(path.read_text())["pending"]
            self.assertEqual([(row["record"], row["reason"]) for row in found],
                             [("report", "first"), (self.pin.record, "first"), (other.record, "second")])


class Touched(Repository):
    def reached(self, *names):
        full, checks = touch.reached(self.root, set(names))
        return full, {name.removeprefix("step:") for name in checks} - {"R4", "R16-quick"}

    def test_a_change_reaches_the_steps_that_name_it(self):
        self.assertEqual(self.reached("scripts/proofs/compare.py"), ("", {"R3"}))
        self.assertEqual(self.reached("out/fixture.json"), ("", {"R1"}))
        self.assertEqual(self.reached("guide.md"), ("", set()))
        self.assertEqual(self.reached("scripts/proofs/live.py", "Main.lean"), ("", {"R9b", "R2"}))
        self.assertEqual(touch.reached(self.root, set()), ("", {}))
        self.assertEqual(touch.later(GRAPH, {"R1"}), set(GRAPH) - {"R1"})

    def test_an_unknown_file_and_a_changed_graph_reach_every_step(self):
        self.write("new.bin", "x")
        for name, reason in (("new.bin", "no rule covers new.bin"), (pins.GRAPH, "decides"), ("lean-toolchain", "decides")):
            full, steps = self.reached(name)
            self.assertIn(reason, full)
            self.assertEqual(steps, set(GRAPH) - {"R4", "R16-quick"})

    def test_short_steps_fit_the_limit_together_with_the_products_they_read(self):
        order = list(GRAPH)
        chosen, why = touch.choose(GRAPH, order, set(GRAPH), 60)
        self.assertEqual(chosen, ["R1", "R2", "R6-core"])
        self.assertIn("does not fit", why["R3"])
        self.assertIn("longer than", why["R4"])
        self.assertIn("ledger", why["R9b"])
        self.assertIn("no measured time", why["R16-quick"])
        self.assertEqual(touch.choose(GRAPH, order, {"R3"}, 60)[0], ["R2", "R3"])
        self.assertEqual(touch.choose(GRAPH, order, {"R3"}, 40)[0], [])
        self.assertEqual(touch.choose(GRAPH, order, {"R4"}, None)[0], ["R4"])
        quick = GRAPH | {"R16-quick": GRAPH["R16-quick"] | {"seconds": "1"}}
        self.assertEqual(touch.choose(quick, order, {"R1", "R16-quick"}, 10)[0], ["R1"])
        for field, reason in (({"not_run": "decision"}, "decision"), ({"measures": True}, "measurement"),
                              ({"requires": ["NOCTIUM_ABSENT"]}, "NOCTIUM_ABSENT")):
            self.assertIn(reason, touch.obstacle("R3", GRAPH["R3"] | field, 60))

    def execute(self, script, limit=20, chosen=("R1",)):
        def changed():
            return set(subprocess.check_output(["git", "ls-files", "-mo", "--exclude=build"], cwd=self.root,
                                               text=True).splitlines())

        def step_command(name, node, helpers, work, board):
            return ["bash", "-c", script, "step", name, str(work)], dict(os.environ)

        output = io.StringIO()
        with redirect_stdout(output):
            code = touch.run_steps({"ROOT": self.root, "step_command": step_command, "changed": changed,
                                    "Board": evidence_overlap.Board}, GRAPH, chosen, None, None, limit)
        return code, output.getvalue()

    def test_each_outcome_of_a_run_has_its_own_state(self):
        for script, code, words in (
                ('echo x > out/fixture.json; echo "completed $1"', 0, "PASS"),
                ("true", 1, "no output"), ("echo wrong; exit 3", 1, "FAILED"), ("echo 'completed R7'", 1, "FAILED"),
                ("exit 78", 78, "REVIEW"), ('mkdir "$2/review-pins"; touch "$2/review-pins/a.diff"; echo "completed $1"',
                                            78, "REVIEW"),
                ('echo x > stray; echo "completed $1"', 1, "undeclared writes ['stray']")):
            with self.subTest(script=script):
                found, text = self.execute(script)
                self.assertEqual(found, code)
                self.assertIn(words, text)
                self.git("checkout", "-q", ".")
                (self.root / "stray").unlink(missing_ok=True)

    def test_a_failure_names_the_parents_whose_records_are_old(self):
        self.assertIn("records of R1 were not renewed", self.execute("exit 1", chosen=("R6-core",))[1])
        self.assertNotIn("not renewed", self.execute("exit 1", chosen=("R1", "R6-core"))[1])

    def test_the_limit_stops_a_step_and_its_children(self):
        marker = self.root / "build/late"
        code, text = self.execute(f"(sleep 4; touch {marker}) & wait", limit=1)
        self.assertEqual(code, 1)
        self.assertIn("STOPPED", text)
        subprocess.run(["sleep", "4"], check=True)
        self.assertFalse(marker.exists())

    def test_a_step_that_needs_a_clean_tree_waits_for_a_commit(self):
        code, text = self.execute('echo x > out/fixture.json; echo "completed $1"', chosen=("R1", "R6-core"))
        self.assertEqual(code, 1)
        self.assertIn("R6-core\tNOT RUN", text)


class DryStart(Repository):
    def start(self, graph=GRAPH, driver=DRIVER, tools=None, owners=None, structure=()):
        plenty = type("Disk", (), {"free": 10 ** 12})
        with patch.object(dry, "machine", return_value=[]), patch.object(dry, "OWN_CHECKS", {}), \
                patch.object(dry, "pin_states", return_value=({}, {})), \
                patch("shutil.disk_usage", return_value=plenty):
            faults, stops = dry.start(self.root, graph, driver, structure, tools or {name: {} for name in graph},
                                      self.root, owners or {})
        return {(name, line) for name, lines in faults.items() for line in lines if name != "refresh"}, stops

    def refuse(self, words, step, **changes):
        found, _ = self.start(**changes)
        self.assertEqual({name for name, _ in found}, {step}, found)
        self.assertIn(words, " ".join(line for _, line in found))

    def test_a_right_graph_starts(self):
        self.assertEqual(self.start()[0], set())

    def test_missing_and_broken_programs(self):
        for name, step in (("compare.py", "R3"), ("build.sh", "R2")):
            path = self.root / "scripts/proofs" / name
            before = path.read_text()
            path.unlink()
            self.refuse("does not exist", step)
            path.write_text("if (\n")
            self.refuse(name, step)
            path.write_text(before)

    def test_products_need_a_declared_parent(self):
        for field in ({"after": ["R1"]}, ):
            self.refuse("not among the steps before it", "R3", graph=GRAPH | {"R3": GRAPH["R3"] | field})
        self.refuse("does not declare that product", "R3", graph=GRAPH | {"R2": GRAPH["R2"] | {"products": ["other"]}})
        self.refuse("which is not a step", "R3", driver=DRIVER.replace("R2.current", "R7.current"))

    def test_named_writes_need_a_declared_output(self):
        self.refuse("writes scripts/record-pins/live.json", "R9b", graph=GRAPH | {"R9b": GRAPH["R9b"] | {"outputs": []}})
        self.refuse("writes docs/result.json", "R9b", owners={"live": ("docs/result.json",)})
        for line, path in (('cp "$work/a.json" "$D/"', "docs/development/a.json"),
                           ('cp "$work/a.json" "$work/b.json" tests/', "tests/b.json"),
                           ("publish finality proof x", "docs/development/finality.json")):
            with self.subTest(line=line):
                self.refuse(f"writes {path}", "R4", driver=DRIVER.replace("  R4)\n    true ;;", f"  R4)\n    {line} ;;"))

    def test_a_cargo_build_without_its_declaration(self):
        tools = {name: {} for name in GRAPH} | {"R3": {"cargo": {"scripts/proofs/compare.py"}}}
        if evidence_overlap.SANDBOX.is_file():
            self.refuse('Declare "cargo"', "R3", tools=tools)
        else:
            self.assertEqual(self.start(tools=tools)[0], set())
        self.assertEqual(self.start(tools=tools, graph=GRAPH | {"R3": GRAPH["R3"] | {"overlap": ["cargo"]}})[0], set())

    def test_inputs(self):
        node = {"requires": ["TOOL", "TOOL_SHA256"], "review_inputs": ["MODEL_SHA256"]}
        self.assertEqual(dry.inputs(node, False), ([], ["needs TOOL", "needs TOOL_SHA256", "needs MODEL_SHA256"]))
        self.assertEqual(dry.inputs(node, True), (["needs TOOL", "needs TOOL_SHA256"], ["needs MODEL_SHA256"]))
        file = self.root / "proofs/A.lean"
        right = {"TOOL": str(file), "TOOL_SHA256": self.sha("proofs/A.lean"), "MODEL_SHA256": "a" * 64}
        for change, words in (({}, ""), ({"TOOL": str(self.root / "absent")}, "does not exist"),
                              ({"TOOL_SHA256": "0" * 64}, "does not have the digest"),
                              ({"MODEL_SHA256": "short"}, "is not a digest")):
            with self.subTest(change=change), patch.dict(os.environ, right | change):
                self.assertIn(words, " ".join(dry.inputs(node, True)[0]))
                self.assertEqual(bool(dry.inputs(node, True)[0]), bool(words))

    def test_structure_and_pin_faults_reach_the_report(self):
        def broken():
            raise ValueError("unmatched steps")

        with patch.object(dry, "machine", return_value=["docker is not on PATH"]), patch.object(
                dry, "OWN_CHECKS", {"R3": ["-c", "raise SystemExit('own check')"]}), patch.object(
                dry, "pin_states", return_value=({"R3": ["stale pin"], "R99": ["lost"]}, {"R1": ["open pin"]})):
            faults, stops = dry.start(self.root, GRAPH, DRIVER, [(broken,)], {name: {} for name in GRAPH}, self.root, {})
        output = io.StringIO()
        with redirect_stdout(output):
            self.assertEqual(dry.report(GRAPH, faults, stops), 1)
        for line in ("refresh\tFAULT\tunmatched steps", "refresh\tFAULT\tdocker", "R3\tFAULT\tstale pin", "own check",
                     "R99\tFAULT\tlost", "R1\tSTOP\topen pin", "R4\tREADY", "ledger.py is missing"):
            self.assertIn(line, output.getvalue())
        with redirect_stdout(io.StringIO()):
            self.assertEqual(dry.report(GRAPH, {}, {"R1": ["open pin"]}), 0)

    def test_the_real_graph_declares_each_named_write_product_and_program(self):
        graph = json.loads((ROOT / pins.GRAPH).read_bytes())
        bodies = evidence_overlap.commands((ROOT / pins.DRIVER).read_text())
        plan = evidence_overlap.Overlap(graph, lambda name: set())
        from record_pins import OWNERS
        self.assertEqual(graph.keys(), bodies.keys())
        for name, body in bodies.items():
            with self.subTest(name):
                self.assertEqual([*dry.writes(graph[name], body, OWNERS),
                                  *dry.order(name, body, graph, plan.before(name))], [])
        self.assertIn("proof check-core-promises", re.sub(r"\s+", " ", bodies["R6-core"]))


if __name__ == "__main__":
    unittest.main()
