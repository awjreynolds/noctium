import contextlib
import os
import runpy
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/lean-mutations.py"
sys.path.insert(0, str(SCRIPT.parent))
catalog = runpy.run_path(str(SCRIPT))
mutate = catalog["mutate"]


class LeanMutationTests(unittest.TestCase):
    def test_every_catalog_entry_changes_its_source(self):
        for key, case in catalog["faults"].items():
            with self.subTest(key=key):
                path, _, changed = mutate(*case)
                self.assertNotEqual(path.read_text(), changed)

    def test_each_opcode_fault_changes_its_own_operation(self):
        fields, encoder = "Backend/Impact/FieldGroups", "def Op.fieldGroups :"
        path = "private def indexPathFields ("
        sites = {
            "vmops1": (fields, encoder, "| .index slot pushPath =>"),
            "vmops2": (fields, encoder, "(slotKey slot).fields ++ key.fields]"),
            "vmops3": (fields, encoder, "| .push value storage =>"),
            "vmops4": (fields, encoder, "| .popeq value =>"),
            "vmops5": (fields, encoder, "| .insert levels =>"),
            "vmops6": (fields, encoder, "| .subImmediate amount =>"),
            "vmops7": (fields, path, "((slotKey slot).fields ++ keys."),
            "vmops8": (fields, path, "operandGroup (if pushPath then 7 else 5) "),
            "vmops9": ("Backend/Impact/Plan", "def Plan.fieldGroups (", "plan.operations."),
            "vmops10": (fields, path, "operandGroup (if pushPath then "),
        }
        self.assertEqual(
            sites.keys(), {key for key in catalog["faults"] if key.startswith("vmops")}
        )
        for key, (module, declaration, arm) in sites.items():
            with self.subTest(key=key):
                case = catalog["faults"][key]
                self.assertEqual(case[0], module)
                before = Path(f"Noctium/{module}.lean").read_text().splitlines()
                after = mutate(*case)[2].splitlines()
                changed = [i for i, pair in enumerate(zip(before, after, strict=True)) if pair[0] != pair[1]]
                self.assertEqual(len(changed), 1)
                self.assertTrue(before[changed[0]].strip().startswith(arm), before[changed[0]])
                heads = [line for line in before[: changed[0] + 1] if " def " in f" {line[:12]}"]
                self.assertTrue(heads[-1].startswith(declaration), heads[-1])

    def test_context_selects_one_occurrence_after_lines_move(self):
        for prefix in ("", "\n\n"):
            with self.subTest(prefix=prefix), patch.object(
                Path, "read_text", return_value=prefix + "left x\nright x\n"
            ):
                self.assertEqual(
                    mutate("Example", "x", "y", "right «HERE»"),
                    (Path("Noctium/Example.lean"), prefix.count("\n") + 2, prefix + "left x\nright y\n"),
                )

    def test_a_target_is_found_in_the_expression_files_of_its_module(self):
        with tempfile.TemporaryDirectory() as directory, contextlib.chdir(directory):
            folder = Path("Noctium/Example/Expression")
            folder.mkdir(parents=True)
            Path("Noctium/Example.lean").write_text("left x\n")
            (folder / "Part.lean").write_text("right x\n")
            self.assertEqual(mutate("Example", "x", "y", "right «HERE»"),
                             (folder / "Part.lean", 1, "right y\n"))
            with self.assertRaisesRegex(ValueError, "ambiguous mutation target"):
                mutate("Example", "x", "y")

    def test_missing_target(self):
        with patch.object(Path, "read_text", return_value="left x"):
            with self.assertRaisesRegex(ValueError, "missing mutation target"):
                mutate("Example", "x", "y", "right «HERE»")

    def test_repeated_target(self):
        with patch.object(Path, "read_text", return_value="right x\nright x"):
            with self.assertRaisesRegex(ValueError, "ambiguous mutation target"):
                mutate("Example", "x", "y", "right «HERE»")

    def test_overlapping_matches(self):
        with patch.object(Path, "read_text", return_value="aaa"):
            with self.assertRaisesRegex(ValueError, "ambiguous mutation target"):
                mutate("Example", "aa", "b")

    def test_invalid_context(self):
        for context in ("", "left", "«HERE» «HERE»"):
            with self.subTest(context=context), patch.object(Path, "read_text", return_value="x"):
                with self.assertRaisesRegex(ValueError, "invalid mutation context"):
                    mutate("Example", "x", "y", context)

    def free_space(self, free):
        usage = SimpleNamespace(free=free)
        return patch.dict(catalog["lean"].__globals__,
                          {"shutil": SimpleNamespace(disk_usage=lambda _: usage)})

    def test_a_full_disk_stops_the_run_before_lean_starts(self):
        with (self.free_space(59 * 2**30), patch.dict(os.environ, {"PATH": ""}),
              self.assertRaisesRegex(RuntimeError, "less than 60 GiB free")):
            catalog["lean"]("tests/Claim.lean")

    def test_a_crash_is_no_detected_fault(self):
        error = "tests/Claim.lean:1:0: error: Expression"
        with tempfile.TemporaryDirectory() as directory:
            program = Path(directory, "lean")
            path = os.pathsep.join([directory, os.environ["PATH"]])
            for end, code in [("exit 1", 1), ("kill -SEGV $$", -11), ("exit 139", 139)]:
                program.write_text(f"#!/bin/bash\necho '{error}'\n{end}\n")
                program.chmod(0o755)
                with (self.subTest(end=end), self.free_space(60 * 2**30),
                      patch.dict(os.environ, {"PATH": path})):
                    if code == 1:
                        self.assertEqual(catalog["check"]("Claim"), error)
                        continue
                    with self.assertRaisesRegex(RuntimeError, f"code {code} in tests/Claim.lean"):
                        catalog["check"]("Claim")


if __name__ == "__main__":
    unittest.main()
