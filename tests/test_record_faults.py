import unittest

from record_faults import OTHER, accepted_changes, changes, refuse_every_change

EVERY_PULL_REQUEST = True
RECORD = {"digest": "ab", "note": "free", "rows": [{"name": "one", "checks": ["a", "b"]},
                                                   {"name": "two", "checks": ["c"]}]}
NOTE = {("changed", ("note",))}


def strict(record):
    assert set(record) == {"digest", "note", "rows"} and record["digest"] == "ab"
    assert record["rows"] == RECORD["rows"]


class RecordFaults(unittest.TestCase):
    def test_every_entry_is_removed_doubled_joined_by_an_unknown_one_and_changed(self):
        found = {}
        for kind, place, changed in changes(RECORD):
            self.assertNotEqual(changed, RECORD)
            found.setdefault(kind, set()).add(place)
        every = {("digest",), ("note",), ("rows",), ("rows", 0), ("rows", 0, "name"),
                 ("rows", 0, "checks"), ("rows", 0, "checks", 0), ("rows", 0, "checks", 1), ("rows", 1),
                 ("rows", 1, "name"), ("rows", 1, "checks"), ("rows", 1, "checks", 0)}
        self.assertEqual(found["removed"], every)
        self.assertEqual(found["changed"], every)
        self.assertEqual(found["unknown"], every)
        self.assertEqual(found["doubled"], {place for place in every if isinstance(place[-1], int)})

    def test_a_strict_check_passes(self):
        refuse_every_change(self, RECORD, strict, NOTE)

    def test_each_kind_of_gap_is_found(self):
        def names(record):
            return [row["name"] for row in record["rows"]]

        def checks(record):
            return [check for row in record["rows"] for check in row["checks"]]

        gaps = {
            "a dropped check": (lambda record: set(checks(record)) <= {"a", "b", "c"},
                                ("removed", ("rows", 0, "checks", 1))),
            "a doubled row": (lambda record: set(names(record)) == {"one", "two"}, ("doubled", ("rows", 1))),
            "an unknown row": (lambda record: {"one", "two"} <= set(names(record)),
                               ("unknown", ("rows", 0))),
            "a changed name": (lambda record: len(names(record)) == 2, ("changed", ("rows", 0, "name"))),
        }
        for gap, (check, expected) in gaps.items():
            with self.subTest(gap=gap):
                self.assertIn(expected, accepted_changes(RECORD, check))
                with self.assertRaisesRegex(AssertionError, "accepted, but not in free"):
                    refuse_every_change(self, RECORD, check)

    def test_every_way_to_refuse_counts(self):
        for refusal in (SystemExit("no"), KeyError("rows"), ValueError("no"), AssertionError("no")):
            def check(record, refusal=refusal):
                if record != RECORD:
                    raise refusal
            with self.subTest(refusal=refusal):
                self.assertEqual(accepted_changes(RECORD, check), set())

    def test_lines_of_a_text(self):
        text = "one\ntwo"
        self.assertEqual({changed for _, _, changed in changes(text)}, {
            "two", "one\n", "one\none\ntwo", "one\ntwo\ntwo", f"{OTHER}\none\ntwo", f"one\n{OTHER}\ntwo",
            "onex\ntwo", "one\ntwox"})
        self.assertEqual(accepted_changes(text, lambda log: "two" in log.splitlines()), {
            ("removed", (0,)), ("changed", (0,)), ("doubled", (0,)), ("doubled", (1,)), ("unknown", (0,)),
            ("unknown", (1,))})

    def test_a_free_change_must_still_be_accepted(self):
        with self.assertRaisesRegex(AssertionError, "in free, but refused: removed"):
            refuse_every_change(self, RECORD, strict, {*NOTE, ("removed", ("digest",))})

    def test_a_check_that_refuses_the_good_record_proves_nothing(self):
        with self.assertRaisesRegex(ValueError, "refuses the good record"):
            accepted_changes(RECORD, lambda record: False)


if __name__ == "__main__":
    unittest.main()
