import json
import subprocess
import unittest

from test_guide_examples import REFUSED, ROOT, linked_repository, shell


RUNNER = ROOT / "runtime/target/debug/noctium-replay"
PIN = "e95ea686c5c586be7607af360b24f8e296cf6114"
ORDER = "6554484396890773809930967563523245729705921265872317281365359162392183254199"
MODULUS = "52435875175126190479447740508185965837690552500527637822603658699938581184513"


def point(request):
    return subprocess.run([RUNNER, "test-point"], input=json.dumps(request), text=True, capture_output=True)


class ReplayPoints(unittest.TestCase):
    def test_point_requests(self):
        for op, fields in [
            ("point", ["0", "1"]),
            ("generator", ["0"]),
            ("negate", ["0", "1"]),
            ("multiply", ["0", "1", "3"]),
            ("add", ["0", "1", "0", "1"]),
        ]:
            good = point([op, fields])
            self.assertEqual(good.returncode, 0, good.stdout)
            self.assertEqual(good.stdout, f"{PIN} {op} 0 1")
            faults = [[op], [fields], ["unknown", fields], [op, fields, "extra"], [op, fields + ["0"]]]
            for i in range(len(fields)):
                faults.append([op, fields[:i] + fields[i + 1:]])
                for bad in [0, "01", "-1", MODULUS]:
                    faults.append([op, fields[:i] + [bad] + fields[i + 1:]])
            for fault in faults:
                result = point(fault)
                self.assertTrue(REFUSED(result), result.stdout)
                self.assertEqual(result.stdout.strip(), "invalid native curve request")
        invalid = point(["point", ["0", "0"]])
        self.assertEqual(invalid.returncode, 0, invalid.stdout)
        self.assertEqual(invalid.stdout, f"{PIN} point invalid")
        for request in [["generator", [ORDER]], ["multiply", ["0", "1", ORDER]]]:
            result = point(request)
            self.assertTrue(REFUSED(result), result.stdout)
            self.assertEqual(result.stdout.strip(), "invalid native curve request")

    def test_inbox(self):
        source = (ROOT / "examples/DirectedDisclosure.lean").read_text()
        tests = (ROOT / "examples/DirectedDisclosure/Tests.lean").read_text()
        with linked_repository("inbox-") as work:
            (work / "Contract.lean").write_text(source)
            suite = work / "Tests.lean"
            suite.write_text(tests)
            result = shell("noctium test", work)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("PASS compiled circuit replay (4 calls)", result.stdout)
            self.assertIn("1 accepted, 3 refused by the circuit", result.stdout)
            for changed, reason in [
                (tests.replace("!= some (0, 1)", "== some (0, 1)"), "wrong packet"),
                (tests.replace("Inbox.deploy receiver", "Inbox.deploy (0, 0)", 1), "no such point"),
                (tests.replace("receiver 42 17", f"receiver 42 {ORDER}", 1), "invalid Jubjub scalar"),
            ]:
                suite.write_text(changed)
                result = shell("noctium test", work)
                self.assertTrue(REFUSED(result), result.stdout)
                self.assertIn(reason, result.stdout + result.stderr)
                self.assertNotIn("PASS compiled circuit replay", result.stdout)
            faults = [
                ("jubjubAdd(message,", "jubjubAdd(c1,", 1, "[WrongOutput]"),
                ("jubjubMul(recipient, nonce)", "jubjubMul(c1, nonce)", 1, "[WrongOutput]"),
                ("jubjubMulGenerator(nonce)", "jubjubMulGenerator(reduceToJubjubScalar(cast(Native, value)))", 1, "[WrongOutput]"),
                ("initialize receiver := receiverKey", "initialize receiver := jubjubFromCoordinates(0, 1)", 1, "constructor state"),
            ]
            for index, message in enumerate(["recipient does not match authorized", "recipient key is the identity",
                                             "nonce must be nonzero"], 2):
                assertion, = [line for line in source.splitlines() if message in line]
                faults.append((assertion, "", index, "[CircuitAccepted]"))
            for i, (old, new, index, reason) in enumerate(faults):
                with self.subTest(change=old):
                    self.assertEqual(source.count(old), 1)
                    (work / "Changed.lean").write_text(source.replace(old, new))
                    result = shell(f"noctium compile Changed.lean --output changed{i}", work)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    suite.write_text(tests + f'\n#eval Noctium.Testing.run tests "changed{i}" "runtime/target/debug/noctium-replay"\n')
                    result = shell("noctium test", work)
                    self.assertTrue(REFUSED(result), result.stdout)
                    site = "deployment 1" if reason == "constructor state" else f"call {index} DirectedDisclosure.Inbox.publish"
                    self.assertIn(f"{site}: {reason}", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
