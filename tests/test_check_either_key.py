import copy
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
compare = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key.py"))["compare"]


def rows(leaks):
    names = [f"{state}, code {code}" for state in ("one", "two") for code in "AB"]
    other = [["30", "7"], ["0", "7"]] if leaks else [["30", "7"], ["30", "7"]]
    expected = [{"case": name, "fields": list(other[i % 2]), "reads": ["5"]}
                for i, name in enumerate(names)]
    proved = [row | {"returns": {"done": True}, "secrets": 32, "skipped": 0, "k": 13}
              for row in expected]
    return expected, copy.deepcopy(proved)


def changes(value):
    if isinstance(value, dict):
        for key, item in value.items():
            yield key, {name: other for name, other in value.items() if name != key}
            for path, other in changes(item):
                yield f"{key}.{path}", value | {key: other}
    elif isinstance(value, list):
        for i, item in enumerate(value):
            yield f"{i} missing", value[:i] + value[i + 1:]
            yield f"{i} twice", value[:i + 1] + value[i:]
            for path, other in changes(item):
                yield f"{i}.{path}", value[:i] + [other] + value[i + 1:]
    elif isinstance(value, bool):
        yield "changed", not value
    elif isinstance(value, int):
        yield "changed", value + 1
    else:
        yield "changed", value + "1"


WRITER = runpy.run_path(str(ROOT / "scripts/proofs/write-either-key-bytes.py"))
REPORTED_ONLY = ("skipped.changed", "k.changed")
REFUSAL = "^EitherKey.*: (another (number|record|result)|[a-z]+ differ from the proof)"


class CompareProofs(unittest.TestCase):
    def test_accepts_equal_fields_and_the_expected_leak(self):
        for contract, leaks in (("EitherKey", False), ("EitherKeyControl", False),
                                ("EitherKeyLeak", True)):
            self.assertEqual(len(compare(contract, *rows(leaks))), 2)

    def test_refuses_a_leak_elsewhere_and_a_missing_leak(self):
        for contract, leaks in (("EitherKey", True), ("EitherKeyControl", True),
                                ("EitherKeyLeak", False)):
            with self.assertRaisesRegex(SystemExit, "the codes differ in"):
                compare(contract, *rows(leaks))

    def test_refuses_every_change(self):
        for contract, leaks in (("EitherKey", False), ("EitherKeyLeak", True)):
            for side in range(2):
                given = rows(leaks)
                for path, changed in changes(given[side]):
                    if path.endswith(REPORTED_ONLY):
                        continue
                    pair = [changed if i == side else given[i] for i in range(2)]
                    with self.subTest(contract=contract, side=side, path=path):
                        with self.assertRaisesRegex(SystemExit, REFUSAL):
                            compare(contract, *pair)


class CompareLiteral(unittest.TestCase):
    data = bytes(range(256)) + b"abc" * 100

    def test_accepts_the_literal_of_the_file(self):
        WRITER["compare"](WRITER["literal"](self.data), self.data)

    def test_names_the_first_changed_byte(self):
        text = WRITER["literal"](self.data)
        for place in range(len(self.data)):
            changed = bytearray(self.data)
            changed[place] ^= 1
            with self.assertRaisesRegex(SystemExit, f"differs from the file at byte {place}$"):
                WRITER["compare"](text, bytes(changed))
        for other in (self.data[:-1], self.data + b"x"):
            with self.assertRaisesRegex(SystemExit, "differs from the file at byte"):
                WRITER["compare"](text, other)

    def test_refuses_every_changed_line(self):
        lines = WRITER["literal"](self.data).splitlines(keepends=True)
        refusal = "^the (literal|circuit)|^a part of the literal"
        for i, line in enumerate(lines):
            for other in ("", line + line, "x" + line, line.rstrip("\n") + " -- x\n"):
                text = "".join(lines[:i]) + other + "".join(lines[i + 1:])
                with self.subTest(line=line, other=other):
                    with self.assertRaisesRegex(SystemExit, refusal):
                        WRITER["compare"](text, self.data)


if __name__ == "__main__":
    unittest.main()
