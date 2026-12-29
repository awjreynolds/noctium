"""A Cargo run counts only when every listed test passed."""
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
PROBLEMS = runpy.run_path(str(ROOT / "scripts/check-all-tests-ran.py"))["problems"]
LISTING = "first: test\nsecond: test\ngroup::third: test\n\n3 tests, 0 benchmarks\n"


def result(passed=3, failed=0, ignored=0, filtered=0, word="ok"):
    return (f"test result: {word}. {passed} passed; {failed} failed; {ignored} ignored; "
            f"0 measured; {filtered} filtered out; finished in 1.00s\n")


def run(*names, **counts):
    return "".join(f"test {name} ... ok\n" for name in names) + "\n" + result(**counts)


class AllTestsRan(unittest.TestCase):
    def test_a_complete_run_passes(self):
        self.assertEqual(PROBLEMS(LISTING, run("second", "first", "group::third")), [])

    def test_a_missing_test_is_named(self):
        for counts in ({"passed": 2, "filtered": 1}, {"passed": 2, "ignored": 1}, {"passed": 2},
                       {"passed": 3}):
            with self.subTest(counts=counts):
                found = PROBLEMS(LISTING, run("first", "group::third", **counts))
                self.assertEqual(found[0], "second is listed and did not pass")

    def test_the_summary_must_agree(self):
        names = ("first", "second", "group::third")
        for counts in ({"filtered": 1}, {"ignored": 1}, {"passed": 2},
                       {"failed": 1, "word": "FAILED"}):
            with self.subTest(counts=counts):
                found = PROBLEMS(LISTING, run(*names, **counts))
                self.assertEqual(len(found), 1)
                self.assertTrue(found[0].startswith("expected one result"))

    def test_an_unlisted_test_and_an_empty_list_fail(self):
        names = ("first", "second", "group::third")
        self.assertEqual(PROBLEMS(LISTING, run(*names, "fourth", passed=4))[0],
                         "fourth passed and is not listed")
        self.assertEqual(PROBLEMS("0 tests, 0 benchmarks\n", run(passed=0)),
                         ["the list names no test"])

    def test_a_run_needs_exactly_one_summary(self):
        names = ("first", "second", "group::third")
        self.assertEqual(len(PROBLEMS(LISTING, run(*names) + result())), 1)
        self.assertEqual(len(PROBLEMS(LISTING, run(*names).replace(result(), ""))), 1)


if __name__ == "__main__":
    unittest.main()
