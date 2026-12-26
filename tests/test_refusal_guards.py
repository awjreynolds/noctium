#!/usr/bin/env python3
"""Check that a message guard without an expected text is refused."""

from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
weak_guards = runpy.run_path(str(ROOT / "scripts/check-refusal-guards.py"))["weak_guards"]
GUARD = "#guard_msgs (substring := true) in\n"


class RefusalGuards(unittest.TestCase):
    def lines(self, source):
        return [line for line, _ in weak_guards(source)]

    def test_a_doc_comment_with_a_message_is_accepted(self):
        for text in ("error: no such name", "no such name", "error: two\nlines"):
            with self.subTest(text=text):
                self.assertEqual(self.lines(f"def a := 1\n\n/-- {text} -/\n{GUARD}#eval b\n"), [])

    def test_a_guard_without_a_doc_comment_is_refused(self):
        for before in ("", "def a := 1\n", "/- error: no such name -/\n", "/-! error: x -/\n",
                       "-- error: no such name\n", "/-- error: x -/\ndef a := 1\n"):
            with self.subTest(before=before):
                self.assertEqual(self.lines(f"{before}{GUARD}#eval b\n"),
                                 [before.count("\n") + 1])

    def test_a_doc_comment_without_a_message_is_refused(self):
        for text in ("", " ", "error:", " warning: "):
            with self.subTest(text=text):
                self.assertEqual(self.lines(f"/--{text}-/\n{GUARD}#eval b\n"), [2])

    def test_other_options_do_not_hide_a_weak_guard(self):
        for options in ("(whitespace := lax) (substring := true)", "(substring:=true) (drop info)",
                        "(error)\n  (substring := true)"):
            with self.subTest(options=options):
                self.assertEqual(self.lines(f"/- x -/\n  #guard_msgs {options} in\n#eval b\n"), [2])

    def test_an_exact_guard_may_expect_no_message(self):
        self.assertEqual(self.lines("#guard_msgs in\n#eval a\n"), [])
        self.assertEqual(self.lines("#guard_msgs (substring := false) in\n#eval a\n"), [])

    def test_every_weak_guard_of_a_file_is_listed(self):
        good = f"/-- error: x -/\n{GUARD}#eval b\n"
        self.assertEqual(self.lines(f"{GUARD}#eval b\n{good}/- y -/\n{GUARD}#eval b\n"), [1, 7])


if __name__ == "__main__":
    unittest.main()
