import runpy
import unittest
from pathlib import Path
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/lean-mutations.py"
catalog = runpy.run_path(str(SCRIPT))
mutate = catalog["mutate"]


class LeanMutationTests(unittest.TestCase):
    def test_every_catalog_entry_changes_its_source(self):
        for key, case in catalog["faults"].items():
            with self.subTest(key=key):
                source = Path(f"Noctium/{case[0]}.lean").read_text()
                _, changed = mutate(*case)
                self.assertNotEqual(source, changed)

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
                after = mutate(*case)[1].splitlines()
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
                    (prefix.count("\n") + 2, prefix + "left x\nright y\n"),
                )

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


if __name__ == "__main__":
    unittest.main()
