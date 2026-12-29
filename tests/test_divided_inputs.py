"""Check that a pinned Lean file which is divided needs a pin for each of its parts."""

from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/divided_inputs.py"))
USERS = ("pair-provider", "pair-registration", "scalar-compiler-agreement", "scalar-general",
         "scalar-pending-lookup", "scalar-registration", "scalar-source-reconstruction", "scalar-staged-refusal")


class DividedInputs(unittest.TestCase):
    def test_a_missing_part_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Noctium/Whole").mkdir(parents=True)
            for name, text in (("Whole", "import Noctium.Other\n"), ("Other", "import Noctium.Whole.First\n"),
                               ("Whole/First", "import Noctium.Whole.Second\n"), ("Whole/Second", ""),
                               ("Whole/Apart", "import Noctium.Whole\n")):
                (root / f"Noctium/{name}.lean").write_text(text)
            listed = {f"Noctium/{name}.lean" for name in ("Whole", "Whole/First", "Whole/Second")}
            CHECK["check_parts"](root, listed | {"proofs/Other.lean"})
            for part in ("First", "Second"):
                name = f"Noctium/Whole/{part}.lean"
                with self.subTest(part), self.assertRaisesRegex(ValueError, f"no pin: .*{name}"):
                    CHECK["check_parts"](root, listed - {name})

    def test_each_checker_refuses_before_it_reads_a_pin(self):
        for name in USERS:
            checker = runpy.run_path(str(ROOT / f"scripts/proofs/check-sdk-{name}.py"))
            check = checker["check_inputs"]
            check.__globals__["PARTS"] = {"check_parts": self.refuse}
            arguments = (ROOT, None)[:check.__code__.co_argcount]
            with self.subTest(name), self.assertRaisesRegex(ValueError, "called with .*(Semantics|Zkir).lean"):
                check(*arguments)

    @staticmethod
    def refuse(root, listed):
        raise ValueError(f"called with {root} {sorted(listed)}")


if __name__ == "__main__":
    unittest.main()
