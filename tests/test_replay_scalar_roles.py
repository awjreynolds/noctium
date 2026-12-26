#!/usr/bin/env python3
"""Check that scripts/proofs/replay-scalar-roles.py refuses an export without both theorems."""

import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / "scripts/proofs/replay-scalar-roles.py"))
SOUND, COMPLETE = sorted(REPLAY["THEOREMS"])


def export(theorems, axioms, kind="thm"):
    """Write the name and declaration records of an export in lean4export's format."""
    lines, number = ['{"meta":{}}', '{"ie":0,"sort":0}'], 0
    for record, name in [(kind, name) for name in theorems] + [("axiom", name) for name in axioms]:
        parent = 0
        for part in name.split("."):
            number += 1
            lines.append(json.dumps({"in": number, "str": {"pre": parent, "str": part}},
                                    separators=(",", ":")))
            parent = number
        lines.append(json.dumps({record: {"name": parent}}, separators=(",", ":")))
    return lines


class Contents(unittest.TestCase):
    def refused(self, message, *arguments, **options):
        with self.assertRaisesRegex(ValueError, message):
            REPLAY["check_contents"](export(*arguments, **options))

    def test_both_theorems_are_accepted(self):
        REPLAY["check_contents"](export([SOUND, COMPLETE], REPLAY["AXIOMS"]))

    def test_a_missing_theorem_is_refused(self):
        self.refused(f"lacks {COMPLETE}$", [SOUND], REPLAY["AXIOMS"])
        self.refused(f"lacks {SOUND}$", [COMPLETE], REPLAY["AXIOMS"])

    def test_the_same_name_elsewhere_is_refused(self):
        self.refused(f"lacks {SOUND}$", ["Other.lowerCircuit_sound", COMPLETE], [])

    def test_a_definition_is_not_a_theorem(self):
        self.refused("lacks", [SOUND, COMPLETE], [], kind="def")

    def test_another_axiom_is_refused(self):
        self.refused("other axioms: sorryAx$", [SOUND, COMPLETE], ["propext", "sorryAx"])


if __name__ == "__main__":
    unittest.main()
