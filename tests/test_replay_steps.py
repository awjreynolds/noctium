import subprocess
import unittest

from test_guide_examples import CAPTURE, REFUSED, ROOT, linked_repository, shell


CASES = {
    "counterLessThan": ("", "counterLessThan total against 3 as below\n    return small : Bool := below",
                        "Probe.inspect.small s == some true"),
    "counterRaiseTo": ("", "raise total to 3", "Probe.total s == some 3"),
    "counterLowerTo": ("increment total by 5", "lower total to 3", "Probe.total s == some 3"),
    "read": ("increment total by 3\n    read total as seen\n    assert eq(seen, 3), \"read\"",
             "", "Probe.total s == some 3"),
    "lookup": ("insert slots[1] := 3\n    insert slots[3] := 4\n    read slots[1] as seen\n    insert slots[2] := seen",
               "", "Probe.slots s 2 == some 3"),
    "member": ("insert slots[1] := 3\n    member slots[1] as found\n    when found increment total by 3",
               "", "Probe.total s == some 3"),
    "remove": ("insert slots[1] := 3\n    insert slots[3] := 4\n    remove slots[1]", "", "Probe.slots s 1 == none"),
    "reset": ("increment total by 3\n    reset total", "", "Probe.total s == some 0"),
    "decrement": ("increment total by 5\n    decrement total by 2", "", "Probe.total s == some 3"),
}


FAULTS = {
    "counterLessThan": ("against 3", "against 0", "outputs"),
    "counterRaiseTo": ("raise total to 3", "raise total to 4", "state after call"),
    "counterLowerTo": ("lower total to 3", "lower total to 4", "state after call"),
    "read": ("read total", "read spare", "constructor arguments"),
    "lookup": ("read slots[1]", "read slots[3]", "constructor state"),
    "member": ("member slots[1]", "member slots[3]", "constructor state"),
    "remove": ("remove slots[1]", "remove slots[3]", "constructor state"),
    "reset": ("reset total", "reset spare", "constructor state"),
    "decrement": ("decrement total by 2", "decrement total by 1", "constructor state"),
}


class ReplaySteps(unittest.TestCase):
    def test_source_and_changed_circuit(self):
        for name, (setup, step, expected) in CASES.items():
            with self.subTest(name=name), linked_repository("steps-") as work:
                contract = work / "Contract.lean"
                contract.write_text(f"""import Noctium
open scoped Noctium
noctium_circuit inputsForProbe where
  public enabled : Bool
  assert enabled, "disabled"
end
noctium_contract Probe where
  counter total
  counter spare
  map slots : Native => Native
  constructor() where
    {setup}
  end
  entry inspect uses inputsForProbe where
    {step}
  end
end
""")
                (work / "Tests.lean").write_text(f"""import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Probe
def probe (wanted : Bool) := unit "{name}" do
  let s ← call (← Probe.deploy) (Probe.inspect true)
  unless ({expected}) == wanted do throw "wrong {name}"
#guard match (probe false).result with
  | .error reason => reason == "wrong {name}"
  | .ok _ => false
def tests := [probe true]
""" + CAPTURE)
                result = shell("noctium test", work)
                output = result.stdout + result.stderr
                self.assertEqual(result.returncode, 0, output)
                self.assertIn(f"PASS unit {name}", output)
                self.assertIn("PASS compiled circuit replay (1 calls)", output)
                trace = next(line[6:] for line in output.splitlines() if line.startswith("TRACE "))
                old, new, reason = FAULTS[name]
                self.assertEqual(contract.read_text().count(old), 1)
                contract.write_text(contract.read_text().replace(old, new))
                changed = shell("noctium compile Contract.lean --output changed", work)
                self.assertEqual(changed.returncode, 0, changed.stdout + changed.stderr)
                result = subprocess.run([ROOT / "runtime/target/debug/noctium-replay", "replay", work / "changed"],
                                        input=trace, text=True, capture_output=True)
                self.assertTrue(REFUSED(result), result.stdout)
                self.assertIn(reason, result.stdout)
