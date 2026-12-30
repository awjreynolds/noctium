"""Find every program that starts NoctiumMain.lean without building the target noctium.

Such a program works where an older build left its modules and stops on a clean checkout.
"""

from pathlib import Path
import re
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]
EVERY_PULL_REQUEST = True
STARTS = re.compile(r"--run[\"',\s]+(?:str\()?(?:ROOT\s*/\s*)?[\"']?NoctiumMain\.lean")
BUILDS = re.compile(r"\blake[\"',\s\[]+build\b([^)\]\n;&|>]*)")
ONLY_NAME_IT = {"tests/test_clean_builds.py", "tests/test_replay_native_220.py"}
KNOWN = {
    "scripts/proofs/build-eligibility-escrow.sh",
    "scripts/proofs/check-bounded-scalars-audit.py",
    "scripts/proofs/check-eligibility-escrow-authoring.sh",
    "scripts/proofs/check-mint-sequence.py",
    "scripts/proofs/check-private-claim-audit.py",
    "scripts/proofs/check-private-claim-replay.py",
    "scripts/proofs/entry-verdicts.sh",
    "scripts/proofs/replay-bounded-scalars-cost.sh",
    "scripts/proofs/replay-bounded-scalars-finality.py",
    "scripts/proofs/replay-confidential-token-funded-public.py",
    "scripts/proofs/replay-confidential-token-mint-case.py",
    "scripts/proofs/replay-confidential-token-mint.sh",
    "scripts/proofs/replay-confidential-token-transfer.sh",
    "scripts/proofs/replay-effect-calls.sh",
    "scripts/proofs/replay-eligibility-escrow-artifact.sh",
    "scripts/proofs/replay-eligibility-escrow-composition.sh",
    "scripts/proofs/replay-eligibility-workbench.sh",
    "scripts/proofs/replay-foundation-source-profile.sh",
    "scripts/proofs/replay-guarded-witness-comparison.sh",
    "scripts/proofs/replay-helper-lowering.sh",
    "scripts/proofs/replay-inspect-payment-cost.sh",
    "scripts/proofs/replay-ledger-read-transcript.sh",
    "scripts/proofs/replay-mint-caller-native.sh",
    "scripts/proofs/replay-mint-pair-history.sh",
    "scripts/proofs/replay-mint-processor-histories.sh",
    "scripts/proofs/replay-mint-proof-profile.sh",
    "scripts/proofs/replay-opaque-byte-witness.sh",
    "scripts/proofs/replay-rewrite-identities.py",
    "scripts/proofs/replay-shipped-operations.sh",
    "scripts/proofs/replay-token-rewrite-cost.py",
    "scripts/replay-native-220.py",
    "tests/compact/bounded-uint-cell.mjs",
    "tests/compact/curve25519-typed-admission.mjs",
    "tests/compact/missing-record-field.mjs",
    "tests/compact/unknown-record-field.mjs",
    "tests/language-outcomes.py",
    "tests/modules/import-view-name-resolution.sh",
    "tests/modules/native-alias-wrapper-export.sh",
    "tests/modules/selected-circuit-visibility.sh",
    "tests/operation-policy/edits.py",
    "tests/operation-sequences/sequences.py",
    "tests/proof-workbench.sh",
    "tests/scalars/bounded-history.sh",
    "tests/scalars/replay-bounded-scalars.sh",
}


def started_without_build(text):
    """Say whether a program starts the compiler and has no earlier build of it."""
    text = text.replace("\\\n", " ")
    start = STARTS.search(text)
    if start is None:
        return False
    builds = [re.findall(r"[\w.:]+", found[1]) for found in BUILDS.finditer(text, 0, start.start())]
    return not any("noctium" in words or not words for words in builds)


def programs():
    patterns = [f"{folder}/*.{kind}" for folder in ("scripts", "tests", "examples", "sdk")
                for kind in ("sh", "py", "mjs", "ts")] + [".github/workflows/*.yml"]
    listed = subprocess.check_output(["git", "ls-files", "-z", *patterns], cwd=ROOT, text=True)
    return [name for name in listed.split("\0") if name and (ROOT / name).is_file()]


class CleanBuilds(unittest.TestCase):
    def test_no_new_program_starts_the_compiler_without_building_it(self):
        found = {name for name in programs() if started_without_build((ROOT / name).read_text())}
        self.assertEqual(found - ONLY_NAME_IT - KNOWN, set(), "build noctium before you start it")
        self.assertEqual(KNOWN - found, set(), "repaired or gone, take these off the list")
        self.assertEqual(ONLY_NAME_IT - found, set(), "gone, take these off the list")

    def test_the_programs_of_the_emergency_stop_build_the_compiler(self):
        for name in ("scripts/proofs/replay-either-key.sh", "scripts/proofs/replay-either-key-hostile.sh",
                     "scripts/proofs/check-either-key-plan.sh", "tests/test_either_key_plan.py"):
            with self.subTest(name=name):
                text = (ROOT / name).read_text()
                self.assertRegex(text, STARTS)
                self.assertFalse(started_without_build(text))

    def test_which_programs_are_found(self):
        shell = "lake env lean --run NoctiumMain.lean compile a.lean\n"
        python = 'run("lake", "env", "lean", "--run", "NoctiumMain.lean", "compile")\n'
        for text, wanted in (
            (shell, True),
            (python, True),
            ('run(["lean", "--run", str(ROOT / "NoctiumMain.lean"), "compile"])\n', True),
            ('run(["lean", "--run",\n     "NoctiumMain.lean"])\n', True),
            ("lake build Noctium.Cli Noctium.Compiler >&2\n" + shell, True),
            ("lake build Noctium.Cli \\\n  Noctium.Compiler\n" + shell, True),
            ('run("lake", "build", "Noctium.Cli")\n' + python, True),
            (shell + "lake build noctium\n", True),
            ("lake build Noctium.Cli\nnoctium=1\n" + shell, True),
            ("lake build noctium Noctium.Verification >&2\n" + shell, False),
            ("lake build Noctium.Cli \\\n  noctium\n" + shell, False),
            ("lake build\n" + shell, False),
            ('run("lake", "build", "noctium")\n' + python, False),
            ('run(["lake", "build", "noctium"])\n' + python, False),
            ('SOURCES = ("NoctiumMain.lean",)\n', False),
        ):
            with self.subTest(text=text):
                self.assertEqual(started_without_build(text), wanted)

    def test_the_replay_of_the_stop_has_its_proof_parameters_before_any_build(self):
        text = (ROOT / "scripts/proofs/replay-either-key.sh").read_text()
        fetched = text.index('proving_parameters.py --fetch "$MIDNIGHT_PP"')
        self.assertLess(text.index("if [[ -z ${MIDNIGHT_PP:-} ]]; then"), text.index("export MIDNIGHT_PP="))
        self.assertLess(text.index("export MIDNIGHT_PP="), fetched)
        self.assertLess(fetched, text.index("lake build"))
        self.assertLess(fetched, text.index("cargo build"))


if __name__ == "__main__":
    unittest.main()
