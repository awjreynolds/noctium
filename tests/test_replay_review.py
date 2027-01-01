import copy
import json
import subprocess
import unittest

from test_guide_examples import FENCE, REFUSED, ROOT, linked_repository, shell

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
  assert answer == amount, "wrong answer"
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


def mutations(value):
    if isinstance(value, dict):
        yield dict(value, extra=True)
        for key, field in value.items():
            yield {k: v for k, v in value.items() if k != key}
            for changed in mutations(field):
                yield {**value, key: changed}
    elif isinstance(value, list):
        yield value + [value[0]]
        for index, field in enumerate(value):
            yield value[:index] + value[index + 1:]
            for changed in mutations(field):
                yield value[:index] + [changed] + value[index + 1:]
    else:
        yield value + 1 if isinstance(value, int) else value + "0"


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
  assert again == x, "stale"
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
        output = self.check_case(PICK, body, changed=changed, reason="call 1 Probe.go: witness step 1: [WitnessRequest]")
        self.assertEqual(output.count("wallet arguments not checked"), 1)
        checked = body.replace(action, '(expectWallet [[("seed", .native 5)]] (Probe.go 5 5))')
        self.assertNotIn("wallet arguments not checked", self.check_case(PICK, checked))
        self.check_case(changed, checked, "wallet argument mismatch")

    def test_guide_wallet_answer(self):
        example = dict(FENCE.findall((ROOT / "docs/guide/testing.md").read_text()))["lean wallet"].strip()
        source = PICK.replace('assert answer == amount, "wrong answer"', 'assert answer == 9, "wrong answer"')
        self.assertNotEqual(source, PICK)
        body = f"let s ← Probe.deploy\n  {example}\n  discard (call next (Probe.go 5 9))"
        self.check_case(source, body, count=2)
        self.check_case(source.replace("pick(amount)", "pick(0)"), body, "wallet argument mismatch")

    def test_assertion(self):
        body = 'let s ← call (← Probe.deploy) (Probe.go 5 5)\n  discard (refuse s "wrong answer" (Probe.go 5 6))'
        for source in [PICK, PICK.replace("  output released : Native := disclose(answer)\n", "")]:
            with self.subTest(source=source):
                self.check_case(source, body, changed=source.replace('"wrong answer"', '"different rule"'),
                                reason="call 2 Probe.go: [WitnessCompletion]", count=2)

    def test_stopped_wallet(self):
        source = PICK.replace(
            "  output released : Native := disclose(answer)",
            '  let next : Native := witness pick(answer)\n  assert next == 7, "second wrong"\n'
            '  output released : Native := disclose(next)')
        one = '[("seed", .native 5)]'
        body = (f'let s ← call (← Probe.deploy) (expectWallet [{one}, {one}] (Probe.go 5 5 7))\n'
                f'  let r ← refuse s "wrong answer" (expectWallet [{one}] (Probe.go 5 6 7))\n'
                f'  discard (refuse r "second wrong" (expectWallet [{one}, {one}] (Probe.go 5 5 8)))')
        self.check_case(source, body, changed=source.replace("pick(answer)", "pick(0)"),
                        reason="call 1 Probe.go: witness step 2: [WitnessRequest]", count=3)
        self.check_case(source, body.replace('"second wrong"', '"wrong answer"'), "actual: second wrong")

    def test_point_change(self):
        for visibility in ["public", "private"]:
            source = W + f"""noctium_circuit c where
  {visibility} who : JubjubPoint
  assert who == jubjubFromCoordinates(0, 1), "not the owner"
end
noctium_contract Probe where
  entry go uses c where end
end
"""
            with self.subTest(visibility=visibility):
                self.check_case(source, "discard (call (← Probe.deploy) (Probe.go (0, 1)))",
                                changed=source.replace('  assert who == jubjubFromCoordinates(0, 1), "not the owner"\n', ""),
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
        for kept in ["let b : Bytes32 := toBytes32(cast(Native, n - uint(1)))", "let z : UInt 32 := n"]:
            source = W + f"""noctium_circuit c where
  public n : UInt 32
  public y : UInt 8
  assert y == y, "always true"
  assert y == 3, "must be three"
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
        self.check_case(source, body, changed=source.replace("jubjubNeg(p)", "p"), reason="call 1 Probe.go: [WrongOutput]")
        self.check_case(source, body.replace("!=", "=="), "wrong negative")

    def test_request_shape(self):
        with linked_repository("request-replay-", "runtime") as work:
            runner = work / "runtime/target/debug/noctium-replay"
            runner.parent.mkdir(parents=True)
            native = ROOT / "runtime/target/debug/noctium-replay"
            runner.write_text(f"""#!/bin/sh
if [ "$1" = replay ]; then
  cat > calls.json
  exec "{native}" "$@" < calls.json
fi
exec "{native}" "$@"
""")
            runner.chmod(0o700)
            (work / "Contract.lean").write_text(PICK)
            (work / "Tests.lean").write_text(HEAD + """  let s ← call (← Probe.deploy) (Probe.go 5 5)
  discard (refuse s "wrong answer" (Probe.go 5 6))]
""")
            result = shell("noctium test", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("PASS compiled circuit replay (2 calls)", result.stdout)
            good = json.loads((work / "calls.json").read_text())
            result = shell("noctium compile Contract.lean --output original", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

            def replay(records):
                return subprocess.run([native, "replay", "original"], cwd=work, text=True,
                                      input=json.dumps(records), capture_output=True)

            self.assertEqual(replay(good).returncode, 0)
            for index, row in enumerate(good):
                if "deployed" in row:
                    continue
                for altered in mutations(row["walletCalls"]):
                    records = copy.deepcopy(good)
                    records[index]["walletCalls"] = altered
                    bad = replay(records)
                    self.assertTrue(REFUSED(bad), bad.stdout)
                    code = "[WitnessCompletion]" if len(altered) > len(row["walletCalls"]) else "[WitnessRequest]"
                    self.assertIn(code, bad.stdout)
            for rule in [None, "another rule"]:
                records = copy.deepcopy(good)
                records[-1]["walletRule"] = rule
                bad = replay(records)
                self.assertTrue(REFUSED(bad), bad.stdout)
                self.assertIn("[WitnessCompletion]", bad.stdout)
            records = copy.deepcopy(good)
            call = next(row for row in records if "deployed" not in row)
            call["inputs"]["amount"] = str(1 << 255)
            bad = replay(records)
            self.assertTrue(REFUSED(bad), bad.stdout)
            self.assertIn("call 1 Probe.go: [WitnessInput]", bad.stdout)
            control = work / "original/Probe.go.witness.control.json"
            whole = json.loads(control.read_text())
            binding = json.loads(whole["binding"])
            for altered, reason in [
                ({"limits": {"maxSteps": 0}}, "call 1 Probe.go: [WitnessPlan]"),
                ({"limits": {"maxSteps": 1}}, "call 1 Probe.go: witness step 1: [WitnessLimit]"),
                ({"binding": json.dumps({**binding, "inputBindings": None})}, "call 1 Probe.go: [WitnessFiles]"),
            ]:
                control.write_text(json.dumps({**whole, **altered}))
                bad = replay(good)
                self.assertTrue(REFUSED(bad), bad.stdout)
                self.assertIn(reason, bad.stdout)


if __name__ == "__main__":
    unittest.main()
