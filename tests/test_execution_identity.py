from copy import deepcopy
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from execution_identity import FIELDS, PAYLOAD, reusable_run


class IdentityTests(unittest.TestCase):
    def test_provenance_only(self):
        labels = {"mint", "burn"}
        original = dict.fromkeys(FIELDS, "a" * 64)
        original["bundles"] = {label: dict.fromkeys(PAYLOAD, "b" * 64) for label in labels}
        current = deepcopy(original)
        current["compiler"] = "c" * 64
        self.assertTrue(reusable_run(original, current, labels))
        for incorrect in ({"mint"}, labels | {"extra"}, set()):
            self.assertFalse(reusable_run(original, current, incorrect))
        for side in (original, current):
            for path in [(), ("bundles", "mint"), ("bundles", "burn")]:
                group = side if not path else side["bundles"][path[1]]
                for key in list(group):
                    with self.subTest(path=path, key=key):
                        held = group.pop(key)
                        self.assertFalse(reusable_run(original, current, labels))
                        group[key] = None
                        self.assertFalse(reusable_run(original, current, labels))
                        if key not in ("compiler", "bundles"):
                            group[key] = "d" * 64
                            self.assertFalse(reusable_run(original, current, labels))
                        group[key] = held
                group["unknown"] = "e" * 64
                self.assertFalse(reusable_run(original, current, labels))
                del group["unknown"]
            del side["bundles"]["burn"]
            self.assertFalse(reusable_run(original, current, labels))
            side["bundles"]["burn"] = dict.fromkeys(PAYLOAD, "b" * 64)
        for group in (original, current):
            group["unknown"] = "e" * 64
        self.assertFalse(reusable_run(original, current, labels))
        self.assertFalse(reusable_run({}, {}, set()))


if __name__ == "__main__":
    unittest.main()
