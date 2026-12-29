import unittest

from test_guide_examples import REFUSED, linked_repository, shell

WIDTHS = (1, 3, 31, 32, 63)
ASSERTION = '    assert eq(present, true), "unknown key"\n'


def contract(width):
    return f"""import Noctium.Frontend
open scoped Noctium
noctium_circuit keyed where
  private key : Bytes {width}
  private amount : UInt 16
end
noctium_contract Keys where
  map known : Bytes {width} => UInt 16
  constructor() where
  end
  entry add uses keyed arguments [key, amount] where
    insert known[disclose(key)] := disclose(amount)
  end
  entry update uses keyed arguments [key, amount] where
    member known[disclose(key)] as present
{ASSERTION}    insert known[disclose(key)] := disclose(amount)
  end
end
"""


def suite(width):
    key = list(range(1, width + 1))
    return f"""import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Keys
def tests := [unit "a known key" do
  let s ← call (← Keys.deploy) (Keys.add {key} 5)
  discard (call s (Keys.update {key} 7))]
"""


class ReplayArguments(unittest.TestCase):
    def test_changed_byte_arguments_reach_the_circuit(self):
        for width in WIDTHS:
            with self.subTest(width=width), linked_repository("arguments-") as work:
                (work / "Contract.lean").write_text(contract(width))
                (work / "Tests.lean").write_text(suite(width))
                result = shell("noctium test", work)
                output = result.stdout + result.stderr
                self.assertEqual(result.returncode, 0, output)
                self.assertIn("PASS compiled circuit replay (2 calls)", output)
                changed = 1 if width == 1 else 2
                add, update = output.split("  Keys.add: ")[1].split("  Keys.update: ")
                self.assertRegex(add, rf"another call that the source accepts: .*\bkey \({changed}[,)]")
                self.assertRegex(update, rf"refused by the ledger: .*\bkey \({changed}[,)]")
                self.assertNotIn("NOT CHANGED", output)
                self.assertNotIn("FAIL", output)

    def test_missing_key_rule_is_caught(self):
        with linked_repository("arguments-") as work:
            source = contract(32)
            self.assertEqual(source.count(ASSERTION), 1)
            (work / "Contract.lean").write_text(source)
            (work / "Changed.lean").write_text(source.replace(ASSERTION, ""))
            result = shell("noctium compile Changed.lean --output changed", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            runner = '#eval Noctium.Testing.run tests "changed" "runtime/target/debug/noctium-replay"\n'
            (work / "Tests.lean").write_text(suite(32) + runner)
            result = shell("noctium test", work)
            output = result.stdout + result.stderr
            self.assertTrue(REFUSED(result), output)
            self.assertIn("FAIL changed key: accepted, but the source refuses it", output)
            self.assertNotIn("NOT CHANGED: key", output)


if __name__ == "__main__":
    unittest.main()
