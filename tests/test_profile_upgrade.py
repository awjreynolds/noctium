import copy
import hashlib
import json
import unittest

from tests.test_release_manifest import SCOPE, ReleaseCase, git, load, release

upgrade = load("profile_upgrade")
SWIFT = "sdk/swift/Package.swift"
WIRE = "runtime/src/composition_wire.rs"
CLAIM = "operation PrivateClaim.claim"
K9 = {
    "operation PrivateClaim.claim",
    "operation EscrowVault.release",
    "operation EligibilityRegistry.authorize",
    "operation ConstructorPreflight.inspect",
    "operation NoctiumExamples.PrivateStateCounter.advance",
    "operation TypedWitness.ScalarWitness.claim",
    "constructor ConstructorPreflight",
    "composition EscrowVault.release -> EligibilityRegistry.authorize",
    "host swift PrivateClaim.claim",
    "host rust PrivateClaim.claim",
    "host cpp PrivateClaim.claim",
    "host android PrivateClaim.claim",
}
LIFECYCLE = {f"lifecycle {row['subject']}" for row in SCOPE["lifecycle"]}


class UpgradeTests(ReleaseCase):
    def setUp(self):
        super().setUp()
        self.before = self.manifest(self.repository.first)
        self.everything = set(upgrade.cited(self.before))

    def plan(self):
        """Plan against the repository's current files."""
        return upgrade.plan(
            self.before,
            release.fingerprints(
                self.repository.tree(),
                SCOPE
                | {
                    "parameters": json.loads((self.repository.root / release.SCOPE).read_text())[
                        "parameters"
                    ]
                },
            ),
        )

    def test_an_unchanged_profile_affects_nothing(self):
        report = self.plan()
        self.assertEqual((report["changedInputs"], report["affected"]), ({}, []))
        self.assertIs(report["releaseApproved"], False)

    def test_each_boundary_names_every_affected_record_and_its_replays(self):
        portfolio = {name for name in self.everything if not name.startswith("lifecycle")}
        for name, old, new, boundary, records, kinds in [
            (
                release.ZKIR_BUILD,
                "1.100.0",
                "1.99.0",
                "zkir",
                portfolio,
                {"build", "model", "receipt", "host"},
            ),
            (
                SCOPE["profile"],
                None,
                "/onchainRuntime",
                "impact",
                portfolio,
                {"build", "model", "receipt", "host"},
            ),
            (
                SCOPE["profile"],
                None,
                "/ledger",
                "ledger",
                self.everything,
                {"build", "model", "receipt", "host", "lifecycle"},
            ),
            (
                release.SCOPE,
                SCOPE["parameters"][str(SCOPE["operations"][0]["k"])],
                "0" * 64,
                "keyParameters",
                K9,
                {"build", "receipt", "host"},
            ),
            (SWIFT, None, None, "hostAdapters", {"host swift PrivateClaim.claim"}, {"host"}),
            (
                WIRE,
                None,
                None,
                "serialization",
                self.everything,
                {"build", "model", "receipt", "host", "lifecycle"},
            ),
        ]:
            with self.subTest(boundary=boundary):
                file = self.repository.root / name
                saved = file.read_bytes()
                if old:
                    self.repository.replace(name, old, new)
                elif new:
                    self.repository.write(name, new, "changed")
                else:
                    file.write_bytes(saved + b"\n")
                report = self.plan()
                file.write_bytes(saved)
                self.assertIn(boundary, report["changedInputs"])
                self.assertEqual({row["record"] for row in report["affected"]}, records)
                self.assertEqual(
                    {kind for row in report["affected"] for kind in row["replays"]}, kinds
                )

    def test_a_changed_circuit_affects_only_its_own_records(self):
        after = copy.deepcopy(self.before)
        after["operations"][1]["artifacts"]["circuit"]["sha256"] = "0" * 64
        report = upgrade.plan(self.before, after["fingerprints"], after)
        self.assertEqual(
            {row["record"]: row["changed"] for row in report["affected"]},
            {
                "operation EscrowVault.release": ["zkir"],
                "composition EscrowVault.release -> EligibilityRegistry.authorize": ["zkir"],
            },
        )
        after = copy.deepcopy(self.before)
        after["operations"][0]["keys"]["verifierKey"]["sha256"] = "0" * 64
        report = upgrade.plan(self.before, after["fingerprints"], after)
        self.assertEqual(
            {row["record"] for row in report["affected"]} - {CLAIM},
            {
                f"host {host} PrivateClaim.claim"
                for host in self.before["hostArtifacts"][0]["hosts"]
            },
        )
        del after["operations"][0]
        self.refuses(
            "missing from the later manifest",
            upgrade.plan,
            self.before,
            after["fingerprints"],
            after,
        )

    def accept(self):
        later = self.repository.tree()
        after = release.describe(later, self.measured)
        return upgrade.accept(
            self.before, after, self.repository.tree(self.repository.first), later
        )

    def test_evidence_from_before_the_change_is_refused(self):
        self.repository.replace(SWIFT, "\n", "\n\n")
        host = SCOPE["hostArtifacts"][0]["file"]
        self.refuses(
            f"evidence predates the change:\n  host swift PrivateClaim.claim cites {host}",
            self.accept,
        )
        self.repository.write(host, "/schemaVersion", 99)
        self.assertEqual(self.accept()["freshRecords"], ["host swift PrivateClaim.claim"])

    def test_an_edited_receipt_for_an_old_transaction_is_refused(self):
        claim = SCOPE["operations"][0]["receipts"][0]
        host = SCOPE["hostArtifacts"][0]
        self.measured = copy.deepcopy(self.measured)
        self.measured["operations"]["PrivateClaim.claim"]["artifacts"]["circuit"]["sha256"] = (
            "0" * 64
        )
        for linked in claim.get("linked", []):
            path = self.repository.root / linked["file"]
            path.write_text(json.dumps(json.loads(path.read_text()), indent=3))
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            self.repository.write(claim["file"], linked["digest"], digest)
        self.repository.write(claim["file"], claim["binds"]["circuit"], "0" * 64)
        self.repository.write(host["file"], host["binds"]["circuit"], "0" * 64)
        with self.assertRaises(release.ReleaseError) as caught:
            self.accept()
        self.assertIn(f"{CLAIM} cites transaction ", str(caught.exception))
        self.assertNotIn(f"cites {claim['file']}", str(caught.exception))

    def test_an_affected_record_without_evidence_is_refused(self):
        self.repository.write(SCOPE["profile"], "/ledger", "changed")
        self.repository.write(release.SCOPE, "/operations/0/receipts", [])
        self.refuses(f"missing evidence, .* cites none for: {CLAIM}$", self.accept)

    def test_only_a_later_commit_can_be_an_upgrade(self):
        first = self.repository.tree(self.repository.first)
        second = self.repository.tree()
        git(self.repository.root, "checkout", "-q", "--detach", first.commit)
        sibling = self.repository.tree(self.commit_file("sibling"))
        git(self.repository.root, "checkout", "-q", "--orphan", "unrelated")
        unrelated = self.repository.tree(self.commit_file("unrelated"))
        manifests = {
            tree.commit: release.describe(tree, self.measured)
            for tree in (first, second, sibling, unrelated)
        }

        def accept(earlier, later):
            return upgrade.accept(
                manifests[earlier.commit], manifests[later.commit], earlier, later
            )

        self.assertEqual(accept(first, second)["to"], second.commit)
        for name, earlier, later, message in [
            ("equal", first, first, f"both manifests describe commit {first.commit}"),
            ("swapped", second, first, f"{second.commit} is not an ancestor of the --to commit"),
            ("sibling", second, sibling, f"{second.commit} is not an ancestor"),
            ("unrelated", first, unrelated, f"{first.commit} is not an ancestor"),
        ]:
            with self.subTest(name=name):
                self.refuses(message, accept, earlier, later)

    def commit_file(self, name):
        (self.repository.root / name).write_text(name)
        return self.repository.commit()

    def test_a_dropped_record_is_refused(self):
        self.repository.replace(SWIFT, "\n", "\n\n")
        tree = self.repository.tree()
        after = release.describe(tree, self.measured)
        after["hostArtifacts"] = []
        self.refuses(
            "dropped affected records: host swift",
            upgrade.accept,
            self.before,
            after,
            self.repository.tree(self.repository.first),
            tree,
        )


if __name__ == "__main__":
    unittest.main()
