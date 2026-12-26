#!/usr/bin/env python3
"""Check that scripts/run-c-programs.py refuses programs that show nothing."""

import json
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
RUNNER = runpy.run_path(str(ROOT / "scripts/run-c-programs.py"))
MAIN = """#include <assert.h>
static_assert(sizeof(char) == 1, "char");
int main(int argc, char **argv) {
  assert(argc == 2 && argv[1][0] != 0);
  %s
  return 0;
}
"""


class Programs(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.scratch = Path(directory.name)

    def held(self, body, suffix=".c", assertions=3, before=""):
        source = self.scratch / f"program{suffix}"
        source.write_text(before + MAIN % body)
        entry = {"program": str(source), "assertions": assertions}
        return RUNNER["run_program"](entry, ["input"], [], self.scratch)

    def refused(self, message, *arguments, **options):
        self.assertRaisesRegex(
            RUNNER["ProgramError"], message, self.held, *arguments, **options)

    def test_the_assertions_that_hold_are_counted(self):
        for suffix, before in ((".c", ""), (".cpp", "#include <cassert>\n"),
                               (".c", "#define NDEBUG\n")):
            with self.subTest(suffix=suffix, before=before):
                self.assertEqual(
                    self.held("for (int i = 0; i < 3; ++i) assert(i < 3);", suffix, 4, before), 4)

    def test_a_program_that_compares_too_little_fails(self):
        self.refused("^1 assertions held, not 3$", "")
        self.refused("^2 assertions held, not 3$", "assert(argc);")

    def test_a_program_that_skips_the_count_fails(self):
        self.refused("^0 assertions held, not 3$", "assert(argc); assert(argc); _Exit(0);")

    def test_an_assertion_that_does_not_hold_fails(self):
        self.refused("exited with -6\n.*assertion failed: argc == 3", "assert(argc == 3);",
                     assertions=1)

    def test_a_failed_exit_fails(self):
        self.refused("exited with 3", "assert(argc); assert(argc); return 3;")

    def test_a_compiler_warning_fails(self):
        self.refused("unused", "assert(argc); assert(argc); int unused;")


LISTED = {"run": [{"program": "a.c", "assertions": 2, "inputs": []}],
          "notRun": [{"reason": "Needs keys.", "programs": ["b.cpp"]}]}


class Listing(unittest.TestCase):
    def test_a_list_that_differs_from_the_directory_is_refused(self):
        self.assertEqual(set(RUNNER["selection"](LISTED, {"a.c", "b.cpp"})), {"a.c"})
        silent = {**LISTED, "notRun": [{"reason": " ", "programs": ["b.cpp"]}]}
        for listed, present, message in (
                (LISTED, {"a.c"}, "listed but missing: b.cpp"),
                (LISTED, {"b.cpp"}, "listed but missing: a.c"),
                (LISTED, {"a.c", "b.cpp", "c.c"}, "c-programs.json: c.c"),
                ({**LISTED, "run": LISTED["run"] * 2}, {"a.c", "b.cpp"}, "listed twice: a.c"),
                (silent, {"a.c", "b.cpp"}, "needs a reason")):
            with self.subTest(message=message):
                self.assertRaisesRegex(
                    RUNNER["ProgramError"], message, RUNNER["selection"], listed, present)

    def test_each_listed_program_must_compare_more_than_its_arguments(self):
        for entry in json.loads(RUNNER["LIST"].read_text())["run"]:
            with self.subTest(program=entry["program"]):
                self.assertGreater(entry["assertions"], 2 + len(entry["inputs"]))


if __name__ == "__main__":
    unittest.main()
