import json
import subprocess
import unittest

from test_guide_examples import CAPTURE, REFUSED, ROOT, linked_repository, shell


CONTRACT = """import Noctium
open scoped Noctium

noctium_circuit registration where
  public id : UInt 8
end

noctium_circuit noArgs where
end

noctium_contract Registry where
  map taken : UInt 8 => UInt 8
  list queue : UInt 8
  counter total
  entry register uses registration where
    assert missing(taken[id]), "duplicate"
    insert taken[id] := 0
  end
  entry lookup uses registration where
    read taken[id] as found
  end
  entry front uses noArgs where
    head queue as first
  end
  entry reduce uses noArgs where
    decrement total by 1
  end
end
"""

TESTS = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Registry

def tests : List Test := [
  unit "refusal kinds" do
    let s ← Registry.deploy
    let a ← call s (Registry.register 7)
    let b ← refuse a "duplicate" (Registry.register 7)
    let c ← refuse b "missingKey" (Registry.lookup 8)
    let d ← refuse c "emptyList" Registry.front
    let e ← refuse d "counterUnderflow" Registry.reduce
    discard (call e (Registry.lookup 7))
]
"""


def faults(value):
    if isinstance(value, dict):
        yield dict(value, extra="0")
        for key, child in value.items():
            yield {k: v for k, v in value.items() if k != key}
            for changed in faults(child):
                yield {**value, key: changed}
    elif isinstance(value, list):
        yield value + ["bad"]
        for index, child in enumerate(value):
            yield value[:index] + value[index + 1:]
            for changed in faults(child):
                yield value[:index] + [changed] + value[index + 1:]
    yield not value if isinstance(value, bool) else "bad"


class ReplayPreparation(unittest.TestCase):
    def test_private_diagnostics(self):
        marker = "3567190281"
        with linked_repository("witness-") as work:
            suite = ROOT / "tests/ReplayPrivate"
            (work / "Contract.lean").write_text((suite / "Contract.lean").read_text())
            (work / "Tests.lean").write_text((suite / "Tests.lean").read_text() + CAPTURE)
            result = shell("noctium compile Contract.lean --output out && noctium test", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            row = next(json.loads(line[6:])[0] for line in result.stdout.splitlines() if line.startswith("TRACE "))
            fields = [(role, key) for role in ("inputs", "wallet", "walletAfter") for key in row[role]
                      if role != "inputs" or key not in ("expected", "commitUpdate")]
            self.assertEqual(len(fields), 4)
            for selected in [[item] for item in fields] + [fields]:
                changed = {**row, **{key: row[key].copy() for key in ("inputs", "wallet", "walletAfter")}}
                for role, key in selected:
                    changed[role][key] = marker
                with self.subTest(selected=selected):
                    result = subprocess.run([ROOT / "runtime/target/debug/noctium-replay", "replay", work / "out", "--summary"],
                                            input=json.dumps([changed]), capture_output=True, text=True)
                    output = result.stdout + result.stderr
                    self.assertNotIn(marker, output)
                    self.assertTrue(REFUSED(result), output)
                    self.assertIn("call 1 PrivateStateCounter.advance:", output)
                    self.assertRegex(output, r"\[(WitnessResult|WitnessCompletion|WalletJournal)\]")
            for role, code in [("wallet", "WalletRead"), ("walletAfter", "WalletJournal")]:
                result = subprocess.run([ROOT / "runtime/target/debug/noctium-replay", "replay", work / "out"],
                                        input=json.dumps([{**row, role: {}}]), capture_output=True, text=True)
                self.assertTrue(REFUSED(result), result.stdout)
                self.assertIn(f"[{code}]", result.stdout)

    def test_reasons(self):
        with linked_repository("preparation-") as work:
            (work / "Contract.lean").write_text(CONTRACT)
            (work / "Tests.lean").write_text(TESTS + CAPTURE)
            result = shell("noctium compile Contract.lean --output out && noctium test", work)
            output = result.stdout + result.stderr
            self.assertEqual(result.returncode, 0, output)
            self.assertIn("PASS compiled circuit replay (6 calls)", output)
            self.assertIn("Registry.register compiled replay: 1 accepted, 1 refused", output)
            rows = next(json.loads(line[6:]) for line in result.stdout.splitlines() if line.startswith("TRACE "))

            def replay(row):
                return subprocess.run([ROOT / "runtime/target/debug/noctium-replay", "replay", work / "out"],
                                      input=json.dumps([row]), capture_output=True, text=True)

            kinds = ["duplicateKey", "missingKey", "emptyList", "counterUnderflow"]
            self.assertEqual([r["preparationRefusal"] for r in rows[1:-1]], kinds)
            for row in rows[1:-1]:
                for kind in kinds:
                    if kind != row["preparationRefusal"]:
                        with self.subTest(operation=row["operation"], kind=kind):
                            result = replay(dict(row, preparationRefusal=kind))
                            self.assertTrue(REFUSED(result), result.stdout)
                            self.assertIn("source mismatch", result.stdout)
                for changed in faults(row):
                    with self.subTest(changed=changed):
                        self.assertTrue(REFUSED(replay(changed)), changed)
                for patch in [dict(refused=False), dict(outputs={"x": "1"}), dict(changes=[]),
                              dict(walletAfter={"x": "1"}), dict(after=rows[0]["before"])]:
                    self.assertTrue(REFUSED(replay({**row, **patch})), patch)
            result = replay(dict(rows[1], refused=False, preparationRefusal=None))
            self.assertTrue(REFUSED(result))
            self.assertRegex(result.stdout, r"call 1 Registry.register: preparation failed: operation \d+ popeq: map key already present")
            self.assertTrue(REFUSED(replay(dict(rows[-1], preparationRefusal="missingKey"))))

    def test_prior_assertion_does_not_match_missing_key(self):
        contract = CONTRACT.replace("  public id : UInt 8", "  private id : UInt 8").replace(
            "taken[id]", "taken[disclose(id)]").replace(
            "    read taken", '    assert id < 100, "out of range"\n    read taken')
        tests = TESTS.split("def tests")[0] + """def tests : List Test := [
  unit "prior assertion" do
    discard (refuse (← Registry.deploy) "out of range" (Registry.lookup 219))
]
"""
        with linked_repository("earlier-") as work:
            (work / "Contract.lean").write_text(contract)
            (work / "Tests.lean").write_text(tests)
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn("PASS unit prior assertion", output)
            self.assertRegex(output, r"test prior assertion, step 1: call 1 Registry.lookup: preparation failed: operation \d+ popeq: missing map path key \(source mismatch\)")
            self.assertNotIn("219", output)
            self.assertNotIn("PASS compiled circuit replay", output)
