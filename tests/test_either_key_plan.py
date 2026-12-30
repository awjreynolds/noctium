import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = "proofs/EmittedPlan.lean"
REPLAY = "tests/EitherKey/PlanRefusals.lean"
CONTRACTS = ("examples/EitherKey/Contract.lean", "tests/EitherKeyBlind/Contract.lean")
PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
PLAN = "EitherKey.stop.impact.json"
COMPARISON = "unless bytes == "
EXPECTED = '(expected.compress ++ "\\n").toUTF8.data.toList do'


def run(*command, path=None, **settings):
    environment = {**os.environ, "LEAN_NUM_THREADS": "1", **settings}
    environment.pop("LEAN_PATH", None)
    if path:
        environment["LEAN_PATH"] = path
    done = subprocess.run(command, cwd=ROOT, env=environment, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode, done.stdout


def required(*command, **options):
    code, output = run(*command, **options)
    if code:
        raise AssertionError(f"{command}: {output}")
    return output.strip()


class EitherKeyPlanTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        experiments = ROOT / "build/experiments"
        experiments.mkdir(parents=True, exist_ok=True)
        held = TemporaryDirectory(dir=experiments)
        cls.addClassCleanup(held.cleanup)
        cls.folder = Path(held.name)
        required("lake", "build", "Noctium.Cli", "Noctium.Compiler", "Noctium.Frontend")
        cls.library = required("lake", "env", "printenv", "LEAN_PATH")
        cls.plans = cls.folder / "plans"
        for source, plans in zip(CONTRACTS, (cls.plans, cls.plans / "other"), strict=True):
            required("lake", "env", "lean", "--run", "NoctiumMain.lean", "compile", source,
                     "--target", PROFILE, "--emit", "ledger", "--emit", "witness",
                     "--output", str(plans))
        cls.modules = cls.folder / "modules"
        for source in CONTRACTS:
            cls.compile(ROOT / source, cls.modules / source)

    @classmethod
    def compile(cls, source, target):
        target.parent.mkdir(parents=True, exist_ok=True)
        required("lean", "-o", str(target.with_suffix(".olean")), str(source),
                 path=cls.library)

    def replay(self, old="", new="", plans=None):
        text = (ROOT / CHECK).read_text()
        self.assertIn(old, text)
        with TemporaryDirectory(dir=self.folder) as held:
            source = Path(held) / "source.lean"
            source.write_text(text.replace(old, new, 1))
            shutil.copytree(self.modules, Path(held) / "modules")
            self.compile(source, Path(held) / "modules" / CHECK)
            return run("lean", "-D", "warningAsError=true", REPLAY,
                       path=f"{held}/modules:{self.library}",
                       EITHER_KEY_PLANS=str(plans or self.plans))

    def refused(self, message, **change):
        code, output = self.replay(**change)
        self.assertEqual(code, 1, output)
        self.assertIn(message, output)

    def test_the_emitted_plan_passes_and_every_fault_is_refused(self):
        code, output = self.replay()
        self.assertEqual(code, 0, output)
        for line in ("COMPARED ", "REFUSED slot: operation 4 differs in [slot]",
                     "REFUSED code: operation 3 differs in [op]",
                     "REFUSED missing: 11 operations instead of 12, from operation 11",
                     "REFUSED order: operations 9 and 10 are exchanged",
                     "REFUSED other: plan of another contract", "REFUSED empty: not JSON",
                     "REFUSED circuit file that was not emitted: differs in [circuit]",
                     "REFUSED malformed constructor: differs in [constructor]",
                     "REFUSED repeated key: other bytes for the same values",
                     " single changes in all 14 fields"):
            self.assertIn(line, output)

    def test_a_check_without_the_comparison_is_found(self):
        self.refused("no refusal of the fault slot", old=COMPARISON, new="unless Bool.true || bytes == ")

    def test_a_check_that_accepts_an_empty_plan_is_found(self):
        self.refused("no refusal of the fault empty", old=COMPARISON,
                     new="unless bytes.isEmpty || bytes == ")

    def test_a_check_that_takes_the_expected_plan_from_the_file_is_found(self):
        self.refused("no refusal of the fault slot", old=EXPECTED, new="bytes do")

    def test_a_missing_plan_is_refused(self):
        with TemporaryDirectory(dir=self.folder) as empty:
            self.refused("no such file", plans=empty)

    def test_a_changed_emitted_plan_is_refused(self):
        with TemporaryDirectory(dir=self.folder) as held:
            plans = Path(held) / "plans"
            shutil.copytree(self.plans, plans)
            text = (plans / PLAN).read_text()
            (plans / PLAN).write_text(text.replace('"slot":1', '"slot":0'))
            self.assertNotEqual(text, (plans / PLAN).read_text())
            self.refused("EitherKey.stop: unexpected Impact plan", plans=plans)


if __name__ == "__main__":
    unittest.main()
