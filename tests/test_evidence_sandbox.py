import hashlib
import importlib
import json
import os
import shutil
import subprocess
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
shared = importlib.import_module("test_evidence_overlap")
node = shared.node


class Sandbox(shared.Worlds):
    def test_a_step_cannot_write_or_read_an_output_of_a_running_step(self):
        for command in ("echo wrong > b", "cat b"):
            with self.subTest(command):
                world = self.world({"R1": node(outputs=["a"]), "R2": node(outputs=["b"])},
                                   {"R1": f"meet R2; {command}", "R2": "echo two > b; meet R1; sleep .3"})
                self.assertEqual(world.run(), {"R1": "FAILED", "R2": "PASS"})
                self.assertIn("Operation not permitted", Path(world.detail("R1")).read_text())
                self.assertEqual((world.root / "b").read_text(), "two\n")
                self.assertEqual(world.commits(), {"R2": ["b"]})

    def test_a_step_that_only_compares_cannot_change_its_record(self):
        world = self.world({"R1": node(outputs=["a"], compares=True), "R2": node(overlap=["tree"])},
                           {"R1": "meet R2; cat a; echo new > a", "R2": "meet R1"})
        self.assertEqual(world.run(), {"R1": "FAILED", "R2": "PASS"})
        self.assertEqual((world.root / "a").read_text(), "old\n")


class ProofPasses(shared.Worlds):
    def checkout(self, extra=""):
        world = self.world({"R6-e": node(), "R6-j": node("R6-e", overlap=["tree"])}, {
            "R6-e": 'NOCTIUM_RECORD_STEP=$step NOCTIUM_PIN_REVIEW="$work/review-pins" '
                    'python3 -B scripts/proof_replay.py "$work" "$step" observer bash scripts/observe.sh',
            "R6-j": 'NOCTIUM_RECORD_STEP=$step python3 -B decide.py "$work/passes.json"',
        })
        root = world.root
        (root / "scripts").mkdir()
        (root / "build/experiments").mkdir()
        for name in ("proof_replay.py", "proof_opens.c", "record_opens.c"):
            shutil.copy(shared.ROOT / "scripts" / name, root / "scripts")
        for name in ("pin", "proof.lean"):
            (root / name).write_text("approved\n")
        (root / "scripts/observe.sh").write_text(
            'set -e\nname=proof\nbash "$PWD/.lake/build/bin/cmp" pin "$name.lean"\n' + extra)
        (root / ".lake/build/bin").mkdir(parents=True)
        (root / ".gitignore").write_text("build/\n.lake/\n")
        tool = root / ".lake/build/bin/cmp"
        tool.write_text("cmp \"$@\"\n")
        tool.chmod(0o755)
        (root / "docs/compatibility").mkdir(parents=True)
        (root / "docs/compatibility/proof-export-pins.json").write_text(json.dumps(
            {"replays": {"observer": {"command": "bash scripts/observe.sh"}}}))
        shutil.copy(shared.ROOT / "scripts/proofs/check-export-pins.py", root / "pins.py")
        (root / "scripts/noctium-dev-env.sh").write_text("")
        (root / "decide.py").write_text(
            """import json
import os
from pathlib import Path
import runpy
import sys

sys.path.insert(0, "scripts")
from proof_replay import approved, LIST

check = approved(Path.cwd(), Path(sys.argv[1]))
record = json.loads(Path(LIST).read_bytes())
replay = record["replays"]["observer"]
assert not check("observer-historical", replay)
fault = Path("build/fault")
name = fault.read_text() if fault.exists() else ""
if name == "session":
    os.environ["NOCTIUM_REFRESH_SESSION"] = "two"
if name == "writer":
    os.environ["NOCTIUM_RECORD_STEP"] = "R8"
if name == "review":
    os.environ["NOCTIUM_PIN_REVIEW"] = "another-folder"
if name == "settings":
    os.environ["NOCTIUM_PROOF_JOBS"] = "changed"
target = Path(name) if name in ("pin", "proof.lean") else None
if target:
    previous = target.read_bytes()
    target.write_text("wrong")
try:
    failed = runpy.run_path("pins.py")["rebuild"](Path.cwd(), record, ["observer"], check)
    if failed:
        print("rejected", failed)
finally:
    if target:
        target.write_bytes(previous)
""")
        world.git("add", ".")
        world.git("commit", "-qm", "inputs")
        return world

    def decision(self, world):
        result = world.run()
        if result["R6-e"] == "FAILED":
            self.fail(world.detail("R6-e") + "".join(p.read_text() for p in world.state.glob("R6-e.*/step.log")))
        log = (world.state / "R6-e.current/step.log").read_text()
        self.assertEqual(result["R6-j"], "PASS", log + world.detail("R6-j"))
        return Path(world.detail("R6-j")).read_text() + log

    def test_session_trace(self):
        world = self.checkout()
        with patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="one"):
            log = self.decision(world)
            self.assertIn("ok observer skipped step=R6-e", log)
            self.assertIn("tools=", log)
            self.assertIn("inputs=", log)
            self.assertIn("trace=", log)
            self.assertIn("skipped step=R6-e", self.decision(world))
            tool = world.root / ".lake/build/bin/cmp"
            previous = tool.read_bytes()
            try:
                tool.write_text("exit 43\n")
                self.assertIn("rejected ['observer']", self.decision(world))
            finally:
                tool.write_bytes(previous)

    def test_changed_pin_and_proof_run_again_and_fail(self):
        for name in ("pin", "proof.lean"):
            with self.subTest(name=name), patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="one"):
                world = self.checkout()
                (world.root / "build/fault").write_text(name)
                self.assertIn("rejected ['observer']", self.decision(world))
                self.assertEqual((world.root / name).read_text(), "approved\n")

    def test_changed_session_and_head(self):
        world = self.checkout()
        with patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="one"):
            fault = world.root / "build/fault"
            fault.write_text("session")
            self.assertNotIn("skipped", self.decision(world))
            for name in ("settings", "writer", "review"):
                fault.write_text(name)
                self.assertNotIn("skipped", self.decision(world))
            fault.unlink()
            self.assertIn("skipped", self.decision(world))
            world.git("commit", "--allow-empty", "-qm", "new head")
            self.assertNotIn("skipped", self.decision(world))

    def test_mint_export_also_needs_the_guide_pin(self):
        world = self.checkout()
        script = world.root / "scripts/export.sh"
        script.write_text('printf fresh > "$1"\n')
        guide = world.root / "docs/guide.md"
        guide.write_text("different")
        inventory = world.root / "docs/compatibility/proof-export-pins.json"
        inventory.write_text(json.dumps({"replays": {"mint-profile-model": {
            "command": "bash scripts/export.sh {new}", "outputPinnedIn": "docs/guide.md"}}}))
        world.git("add", ".")
        world.git("commit", "-qm", "mint")
        for match in (False, True):
            if match:
                guide.write_text(hashlib.sha256(b"fresh").hexdigest())
            work = world.state / str(match)
            work.mkdir()
            result = subprocess.run(
                [sys.executable, "-B", "scripts/proof_replay.py", work, "R6-g", "mint-profile-model",
                 "bash", "scripts/export.sh", work / "model"], cwd=world.root, capture_output=True,
                env=os.environ | {"NOCTIUM_REFRESH_SESSION": "one"}, check=True)
            self.assertEqual((work / "model").read_bytes(), b"fresh")
            self.assertEqual((work / "mint-profile-model.proof.json").exists(), match, result.stderr)

    def test_missing_trace_and_changed_log(self):
        world = self.checkout()
        with patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="one"):
            self.assertIn("skipped", self.decision(world))
            receipt = world.state / "R6-e.current/observer.proof.json"
            receipt.unlink()
            self.assertNotIn("skipped", self.decision(world))
            (world.state / "R6-e.current/step.log").write_text("wrong")
            self.assertIn("skipped", self.decision(world))
            self.assertEqual(world.rows["R6-e"][0], "PASS")

    def test_unknown_open(self):
        world = self.checkout("""file=extra
python3 -B -c 'import subprocess,sys; subprocess.run(["cat",sys.argv[1]],check=True)' "build/$file"
""")
        (world.root / "build/extra").write_text("unknown\n")
        with patch.dict(os.environ, NOCTIUM_REFRESH_SESSION="one"):
            log = self.decision(world)
            self.assertIn("undeclared read", log)
            self.assertNotIn("skipped", log)
            self.assertIn("ok observer ", log)


if __name__ == "__main__":
    unittest.main()
