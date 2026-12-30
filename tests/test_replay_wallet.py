import unittest

from test_guide_examples import REFUSED, linked_repository, shell


BRANCH = """import Noctium
open scoped Noctium
noctium_witness pick(seed : Native) : Native
noctium_witness_circuit chooseValue where
  public seed : Native
  public enabled : Bool
  let chosen : Native := if enabled then witness pick(seed) else witness pick(seed)
  output released : Native := disclose(chosen)
end
noctium_contract Probe where
  entry go uses chooseValue where
    assert eq(released, seed), "wrong selection"
  end
end
"""
BRANCH_TESTS = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Probe
def tests := [
  unit "only the selected reply is consumed" do
    let s ← Probe.deploy
    let a ← call s (Probe.go 17 true 17 29)
    let b ← call a (Probe.go 29 false 17 29)
    unless Probe.go.released a == some 17 && Probe.go.released b == some 29 do
      throw "wrong branch"
    discard (refuse b "wrong selection" (Probe.go 17 false 17 29))
]
"""
PAIR = """import Noctium.Frontend
open scoped Noctium
open Noctium
def pairWire : Helpers.Wire.Codec := {
  payload := .structure "Pair"
  composites := {structures := [{id := "Pair", fields := [
    {name := "amount", type := .scalar (.uint 255)}, {name := "count", type := .scalar (.uint 255)}]}]}
  frameBytes := 2
}
noctium_witness loadPair() : Payload pairWire
noctium_witness_circuit pairValue using pairWire where
  public expected : UInt 8
  let receipt := witness loadPair()
  output first : UInt 8 := disclose(field(receipt, amount))
end
noctium_contract Probe where
  entry go uses pairValue where
    assert eq(first, expected), "wrong first"
  end
end
"""
PAIR_TESTS = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Probe
def tests := [
  unit "the two leaves retain their order" do
    let s ← call (← Probe.deploy) (Probe.go 17 17 29)
    unless Probe.go.first s == some 17 do
      throw "wrong pair"
    discard (refuse s "wrong first" (Probe.go 29 17 29))
]
"""


class ReplayWallet(unittest.TestCase):
    def test_private_calls(self):
        for source, tests, count, expected, old, new, reason in [
            (BRANCH, BRANCH_TESTS, 3, "wrong branch", "if enabled", "if eq(enabled, false)", "witness step 2: [WitnessRequest]"),
            (PAIR, PAIR_TESTS, 2, "wrong pair", "field(receipt, amount)", "field(receipt, count)", "[CircuitRefused]"),
        ]:
            with self.subTest(expected=expected), linked_repository("wallet-") as work:
                (work / "Contract.lean").write_text(source)
                suite = work / "Tests.lean"
                suite.write_text(tests)
                result = shell("noctium test", work)
                output = result.stdout + result.stderr
                self.assertEqual(result.returncode, 0, output)
                self.assertIn(f"PASS compiled circuit replay ({count} calls)", output)
                suite.write_text(tests.replace("some 17", "some 30"))
                result = shell("noctium test", work)
                self.assertTrue(REFUSED(result), result.stdout)
                self.assertIn(expected, result.stdout + result.stderr)
                self.assertEqual(source.count(old), 1)
                changed = source.replace(old, new)
                (work / "Changed.lean").write_text(changed)
                result = shell("noctium compile Changed.lean --output changed", work)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                suite.write_text(tests + '\n#eval Noctium.Testing.run tests "changed" "runtime/target/debug/noctium-replay"\n')
                result = shell("noctium test", work)
                self.assertTrue(REFUSED(result), result.stdout)
                self.assertIn(f"call 1 Probe.go: {reason}", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
