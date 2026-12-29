import unittest

from test_guide_examples import REFUSED, linked_repository, shell

HEAD = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Probe
def tests := [unit "review regression" do
"""
W = "import Noctium\nopen scoped Noctium\n"
PICK = W + """noctium_witness pick(seed : Native) : Native
noctium_witness_circuit c where
  public amount : Native
  let answer : Native := witness pick(amount)
  assert eq(answer, amount), "wrong answer"
  output released : Native := disclose(answer)
end
noctium_contract Probe where
  entry go uses c where end
end
"""
CELLS = W + """noctium_private_state Wallet where
  cell first : UInt 8
  cell second : UInt 8
end
noctium_witness_circuit c where
  public x : UInt 8
  read private Wallet.first as a
  read private Wallet.second as b
  assert a < b, "order"
  output o : UInt 8 := x
end
noctium_contract Probe where
  cell stored : UInt 8
  constructor(initial : UInt 8) where
    initialize stored := initial
  end
  entry go uses c where end
end
"""


class Review(unittest.TestCase):
    def check_case(self, source, body, failure=None, changed=None, reason=None, count=1):
        with linked_repository("review-replay-") as work:
            (work / "Contract.lean").write_text(source)
            suite = work / "Tests.lean"
            suite.write_text(HEAD + "  " + body + "]\n")
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            if failure:
                self.assertTrue(REFUSED(result), output)
                self.assertIn(failure, output)
                self.assertNotIn("PASS compiled circuit replay", output)
                return
            self.assertEqual(result.returncode, 0, output)
            self.assertIn(f"PASS compiled circuit replay ({count} calls)", output)
            if changed:
                self.assertNotEqual(source, changed)
                (work / "Changed.lean").write_text(changed)
                result = shell("noctium compile Changed.lean --output changed", work)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                suite.write_text(suite.read_text() + '\n#eval Noctium.Testing.run tests "changed" "runtime/target/debug/noctium-replay"\n')
                result = shell("noctium test", work)
                self.assertTrue(REFUSED(result), result.stdout)
                self.assertIn(reason, result.stdout + result.stderr)
            return output

    def test_same_name(self):
        self.check_case(PICK.replace("pick(", "amount("), "discard (call (← Probe.deploy) (Probe.go 5 9))",
                        "input amount and wallet answer amount")
        self.check_case(CELLS.replace("initial :", "Wallet_first :").replace(":= initial", ":= Wallet_first"),
                        "discard (call (← Probe.deploy 5 1 2) (Probe.go 1))",
                        "constructor argument Wallet_first and wallet cell Wallet_first")

    def test_cell_order(self):
        self.check_case(CELLS, "discard (call (← Probe.deploy 5 1 2) (Probe.go 1))")

    def test_read_after_stage(self):
        source = CELLS.replace("  assert a < b", """  stage Wallet.first := x
  read private Wallet.first as again
  assert eq(again, x), "stale"
  assert a < b""")
        self.check_case(source, "discard (call (← Probe.deploy 5 1 2) (Probe.go 3))", "private read after stage")

    def test_reader(self):
        source = W + """noctium_circuit c where end
noctium_contract Probe where
  counter go
  entry go uses c where
    increment go by 1
  end
end
"""
        body = 'let s ← call (← Probe.deploy) Probe.go\n  unless Probe.state_go s == some 1 do throw "counter"'
        self.check_case(source, body)
        self.check_case(source.replace("  counter go", "  counter go\n  cell state_go : UInt 8"), body,
                        "generated state reader state_go conflicts")

    def test_wallet_arguments(self):
        action = "(Probe.go 5 5)"
        body = f"discard (call (← Probe.deploy) {action})"
        changed = PICK.replace("pick(amount)", "pick(0)")
        output = self.check_case(PICK, body, changed=changed, reason="call 1 Probe.go: private state")
        self.assertEqual(output.count("wallet arguments not checked"), 1)
        checked = body.replace(action, '(expectWallet [[("seed", .native 5)]] (Probe.go 5 5))')
        self.assertNotIn("wallet arguments not checked", self.check_case(PICK, checked))
        self.check_case(changed, checked, "wallet argument mismatch")

    def test_point_change(self):
        for visibility in ["public", "private"]:
            source = W + f"""noctium_circuit c where
  {visibility} who : JubjubPoint
  assert eq(who, jubjubFromCoordinates(0, 1)), "not the owner"
end
noctium_contract Probe where
  entry go uses c where end
end
"""
            with self.subTest(visibility=visibility):
                self.check_case(source, "discard (call (← Probe.deploy) (Probe.go (0, 1)))",
                                changed=source.replace('  assert eq(who, jubjubFromCoordinates(0, 1)), "not the owner"\n', ""),
                                reason="changed who")

    def test_coordinates(self):
        source = W + """noctium_circuit c where
  public x : Native
  public y : Native
  let p : JubjubPoint := jubjubFromCoordinates(x, y)
  output o : JubjubPoint := disclose(p)
end
noctium_contract Probe where
  entry go uses c where end
end
"""
        body = 'let s ← call (← Probe.deploy) (Probe.go 0 1)\n  discard (refuse s "no such point" (Probe.go 0 0))'
        self.check_case(source, body, changed=source.replace("jubjubFromCoordinates(x, y)", "jubjubFromCoordinates(x, 1)"),
                        reason="call 2 Probe.go: expected invalid point", count=2)
        self.check_case(source, body.replace("no such point", "other rule"), "actual: no such point")

    def test_used_scalar(self):
        source = W + """noctium_circuit c where
  public who : JubjubScalar
  public key : Native
end
noctium_contract Probe where
  map used : Native => Bool
  entry go uses c where
    assert missing(used[key]), "already used"
    insert used[key] := true
  end
end
"""
        self.check_case(source, 'let s ← call (← Probe.deploy) (Probe.go 3 7)\n  discard (refuse s "already used" (Probe.go 4 7))', count=1)

    def test_authored_reflexive_equality(self):
        for kept in ["let b : Bytes32 := toBytes32(cast(Native, sub(n, uint(1))))", "let z : UInt 32 := n"]:
            source = W + f"""noctium_circuit c where
  public n : UInt 32
  public y : UInt 8
  assert eq(y, y), "always true"
  assert eq(y, 3), "must be three"
  {kept}
end
noctium_contract Probe where
  entry go uses c where end
end
"""
            body = 'let a ← call (← Probe.deploy) (Probe.go 2 3)\n  discard (refuse a "must be three" (Probe.go 2 4))'
            with self.subTest(kept=kept):
                self.check_case(source, body, count=2)
                self.check_case(source, body.replace("must be three", "always true"), "actual: must be three")

    def test_negation(self):
        source = W + """noctium_circuit c where
  public n : JubjubScalar
  let p : JubjubPoint := jubjubMulGenerator(n)
  output o : JubjubPoint := disclose(jubjubNeg(p))
end
noctium_contract Probe where
  entry go uses c where end
end
"""
        body = 'let a ← call (← Probe.deploy) (Probe.go 1)\n  unless Probe.go.o a != some (0, 1) do throw "wrong negative"'
        self.check_case(source, body, changed=source.replace("jubjubNeg(p)", "p"), reason="call 1 Probe.go: outputs")
        self.check_case(source, body.replace("!=", "=="), "wrong negative")
