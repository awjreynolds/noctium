"""Check that the rewrite replay can still copy the lowerer of this checkout.

The replay itself runs for a long time in the native workflow. It edits the text of the lowerer, so
a moved or renamed definition stops it. This test makes the same copy without a build.
"""

from pathlib import Path
import re
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / "scripts/proofs/replay-always-on-rewrites.py"))
COPY = REPLAY["baseline_source"]
DEFINITION = re.compile(
    r"^(?:private )?(?:def|abbrev|structure|inductive) (?:Internal\.)?([^\s:({\[]+)", re.MULTILINE
)


class Baseline(unittest.TestCase):
    def with_text(self, text: str) -> str:
        names = COPY.__globals__
        original = names["joined_lowerer"]
        names["joined_lowerer"] = lambda: text
        self.addCleanup(names.__setitem__, "joined_lowerer", original)
        return COPY()

    def test_every_edit_matches_the_lowerer_of_this_checkout(self):
        copy = COPY()
        self.assertIn("namespace Noctium.Backend.ReuseBaseline\n", copy)
        self.assertNotRegex(copy, r"(?m)^(?:private )?theorem |Internal")
        self.assertNotRegex(copy, r"import Noctium\.Backend\.Zkir")
        for switch in ("rows", "points", "zeros", "leaves"):
            self.assertIn(f"reuse.{switch}", copy)

    def test_the_copy_keeps_every_definition_of_every_part_once(self):
        folder = ROOT / "Noctium/Backend/Zkir"
        parts = [folder.with_suffix(".lean"), *folder.glob("*.lean")]
        used = {REPLAY["module_path"](name) for name in REPLAY["lowerer_parts"]()}
        self.assertEqual(used, set(parts))
        expected = sorted(name for part in parts for name in DEFINITION.findall(part.read_text()))
        self.assertGreater(len(expected), 100)
        self.assertEqual(sorted(DEFINITION.findall(REPLAY["joined_lowerer"]())), expected)

    def test_each_part_follows_the_parts_that_it_imports(self):
        seen = set()
        for name in REPLAY["lowerer_parts"]():
            imports = REPLAY["IMPORT"].findall(REPLAY["module_path"](name).read_text())
            parts = {found for found in imports if found.startswith(f"{REPLAY['LOWERER']}.")}
            self.assertLessEqual(parts, seen)
            seen.add(name)

    def test_a_lost_or_added_target_of_each_edit_is_refused(self):
        text = REPLAY["joined_lowerer"]()
        for old, _, _ in REPLAY["EDITS"]:
            if old not in text:
                continue
            for changed in (text.replace(old, "", 1), text + old):
                with self.subTest(old), self.assertRaisesRegex(Exception, "the lowerer changed"):
                    self.with_text(changed)


if __name__ == "__main__":
    unittest.main()
