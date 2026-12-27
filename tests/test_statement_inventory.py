import runpy
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
audit = runpy.run_path(str(ROOT / "scripts/proofs/statement-inventory.py"))
inventory = audit["inventory"]


class StatementInventory(unittest.TestCase):
    def rows(self, name):
        return {row[2]: row for row in inventory(ROOT / "proofs" / (name + ".lean"))}

    def test_scope(self):
        rows = self.rows("ByteTotalMigration")
        self.assertEqual(rows["migrate_exact"][3], "source/evaluator")
        self.assertIn("Impact lowering", rows["impact_operations"][3])
        self.assertIn("typed IR", rows["entrypoint_effects"][3])
        self.assertIn(
            "decoded : total Prior.ByteTotal", rows["migration_preserves_total"][5]
        )

    def test_alias(self):
        row = self.rows("SDKScalarOperation")["soundness"]
        self.assertIn("Matches raw", row[6])
        self.assertIn("SDKScalarRelation.checked call", row[6])
        self.assertIn("tests/ArtifactCheckDomains", row[7])

    def test_comments_and_implicit_variables(self):
        rows = self.rows("EffectCalls")
        self.assertNotIn("takes", rows)
        self.assertIn("bytes : ArtifactBytes.Bytes", rows["transfer_owner_accepts"][4])
        self.assertIn(
            "EffectCallCases.transferOwner.zkir", rows["transfer_owner_accepts"][7]
        )
        self.assertIn("NativeBlockTime.checkTime.zkir", rows["check_time_at"][7])

    def test_replay(self):
        self.assertIn(
            "boundedRelation.zkir",
            self.rows("ShippedOperations")["bounded_circuit_exact"][7],
        )
        self.assertIn("checked ZKIR", self.rows("EffectCallExact")["iff_source"][3])
        self.assertIn(
            "check_time_before", self.rows("EffectCallExact")["iff_source_in"][7]
        )

    def test_constructor(self):
        omitted = audit["omitted_constructors"]
        code = "Compiler.nativePlanJson TargetProfile.current `TokenMinter\n  TokenMinter.state none ep plan"
        self.assertEqual(list(omitted(code)), [1])
        self.assertEqual(list(omitted(code.replace("current ", "current\n"))), [1])
        self.assertEqual(
            list(omitted(code.replace("none", "TokenMinter.constructor"))), []
        )
        self.assertEqual(list(omitted("/- " + code + " -/")), [])

    def test_token_domains(self):
        for module in (
            "ConfidentialTokenMintNativeReads",
            "ConfidentialTokenBurnFromNativeBytes",
            "OpaqueByteWitnessNative",
        ):
            row = self.rows(module)["check_sound"]
            self.assertIn("ZKIR check", row[3])
            self.assertNotEqual(row[7], "open")

    def test_instance_examples(self):
        self.assertIn(
            "different_private_fixture_pair",
            self.rows("PrivateClaimNativePrivacy")["privacy"][7],
        )
        self.assertIn(
            "burnFrom", self.rows("ConfidentialTokenBurnFromNative")["iff_source"][7]
        )
        self.assertIn(
            "tapes", self.rows("ConfidentialTokenBurnHistorySoundness")["iff_source"][7]
        )

    def test_cap(self):
        row = self.rows("ConfidentialTokenMintCap")["cap_execution"]
        self.assertIn("ConfidentialTokenMintSoundness.check", row[5])
        self.assertIn("execute before ops", row[6])
        self.assertIn("capInputs", row[7])

    def test_admission(self):
        self.assertIn("admitNativeReplay", self.rows("SDKScalarReplay")["complete"][7])
        self.assertIn("locked=funded=1", self.rows("EscrowVaultRelation")["sound"][7])

    def test_circular(self):
        class Source:
            stem = "Control"

            def read_text(self):
                return """
namespace Control
private theorem identical (h : Valid ctx req target digest) :
    Valid ctx req target digest := h
theorem different (h : Valid ctx req target digest) :
    Valid ctx req target other := f h
end Control
"""

        first, second = inventory(Source())
        self.assertIn("repeated premise", first[-1])
        self.assertNotIn("repeated premise", second[-1])

    def test_impossible(self):
        row = self.rows("EligibilityRegistryAdequacy")[
            "impossible_enabled_progress_is_vacuous"
        ]
        self.assertTrue(row[7].startswith("impossible:"))


if __name__ == "__main__":
    unittest.main()
