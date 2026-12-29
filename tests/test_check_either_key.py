import copy
from hashlib import sha256
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key.py"))
compare, sampled = CHECK["compare"], CHECK["sampled"]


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
        yield "as a number", int(value)
    elif isinstance(value, int):
        yield "changed", value + 1
    else:
        yield "changed", value + "1"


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


def calls():
    codes = [bytes([byte]) * 32 for byte in (3, 2, 4, 2)]
    digests = [list(sha256(code).digest()) for code in codes]
    return [{"case": f"state {i // 2}, code {'AB'[i % 2]}", "code": list(codes[i]),
             "A": digests[i // 2 * 2], "B": digests[i // 2 * 2 + 1]} for i in range(4)]


class SampledCalls(unittest.TestCase):
    def test_accepts_two_codes_in_two_states(self):
        sampled("EitherKey", calls())

    def test_refuses_the_same_code_twice(self):
        for pair in (0, 2):
            given = calls()
            given[pair + 1]["code"] = given[pair]["code"]
            with self.assertRaisesRegex(SystemExit, "a code does not open digest B"):
                sampled("EitherKey", given)

    def test_refuses_the_first_pair_twice(self):
        with self.assertRaisesRegex(SystemExit, "both pairs start from the same digest A"):
            sampled("EitherKey", calls()[:2] * 2)

    def test_refuses_one_digest_for_both_codes(self):
        given = calls()
        for case in given[:2]:
            case["B"] = case["A"]
            case["code"] = given[0]["code"]
        with self.assertRaisesRegex(SystemExit, "both digests are the same"):
            sampled("EitherKey", given)

    def test_refuses_every_change(self):
        for path, changed in changes(calls()):
            with self.subTest(path=path):
                with self.assertRaisesRegex(SystemExit, "^EitherKey: "):
                    sampled("EitherKey", changed)


if __name__ == "__main__":
    unittest.main()
