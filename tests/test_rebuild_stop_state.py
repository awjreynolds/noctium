"""Check small-state reconstruction against the independent fixtures and recorded state hashes."""
import contextlib
import hashlib
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts/proofs"))
import rebuild_stop_state as model


class StopStateTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.key = (ROOT / "tests/fixtures/stop-state/verifier-key.bin").read_bytes()
        cls.fixture = ROOT / "tests/fixtures/scalar-witness"
        cls.manifest = json.loads((cls.fixture / "states.json").read_text())
        cls.scalar_key = model.scalar_key(cls.fixture / "deployment.bin",
                                          cls.manifest["verifierKeySha256"])

    def test_supplied_key(self):
        self.assertEqual(len(self.key), 2124)
        self.assertEqual(hashlib.sha256(self.key).hexdigest(), model.KEY_SHA)

    def test_three_scalar_states_byte_exact(self):
        for name, value, field in (("deployment", 0, "deploymentSha256"),
                                   ("call", 14, "callSha256"),
                                   ("second-call", 18, "secondCallSha256")):
            with self.subTest(name=name):
                fixture = (self.fixture / (name + ".bin")).read_bytes()
                rebuilt = model.contract([model.cell(bytes([value]), 1)],
                                         self.scalar_key, operation=b"claim")
                self.assertEqual(rebuilt, fixture)
                self.assertEqual(len(rebuilt), self.manifest["stateBytes"])
                self.assertEqual(hashlib.sha256(rebuilt).hexdigest(), self.manifest[field])

    def test_stop_before_and_after_digest(self):
        for stopped, expected in ((False, model.BEFORE), (True, model.AFTER)):
            with self.subTest(stopped=stopped):
                raw = model.stop(self.key, stopped=stopped)
                self.assertEqual(len(raw), 2535)
                self.assertEqual(hashlib.sha256(raw).hexdigest(), expected)

    def test_no_zero_byte_in_fab_zero_atom(self):
        self.assertEqual(model.cell(b"\0", 1).children[0].data, b"\x40\x01")
        self.assertEqual(model.cell(b"\1", 1).children[0].data, b"\x01\x01")

    def test_long_charged_path_is_split(self):
        state = model.array([model.cell(model.A, 32), model.cell(model.B, 32), model.cell(b"\0", 1)])
        path = model.nibbles(state.arena_key())
        self.assertGreater(len(path), 255)
        _, rc0 = model.charged(state)
        self.assertEqual(rc0.data[:3], b"\3\4\xff")
        self.assertEqual(rc0.children[0].data[0], 3)
        self.assertEqual(rc0.children[0].data[2], len(path) - 255)
        self.assertEqual(rc0.children[0].children[0].data, b"\1\4")

    def test_charge_root_is_not_omitted(self):
        state = model.array([model.cell(model.A, 32), model.cell(model.B, 32), model.cell(b"\0", 1)])
        rc1, rc0 = model.charged(state)
        self.assertEqual(rc1, model.Node(b"\0"))
        self.assertNotEqual(rc0, model.Node(b"\0"))
        node = rc0
        while node.data[0] == 3:
            node = node.children[0]
        self.assertEqual(node.children[0].children, (state,))

    def test_wire_deduplicates_and_reverses_kahn_order(self):
        shared = model.Node(b"s")
        a = model.Node(b"a", (shared,))
        b = model.Node(b"b", (shared,))
        root = model.Node(b"r", (a, b))
        nodes = model.Reader(model.wire(root)).node_list()
        self.assertEqual([node.data for node in nodes], [b"s", b"a", b"b", b"r"])
        self.assertEqual(nodes[-1].children, (a, b))
        self.assertEqual(nodes[1].children, nodes[2].children)

    def test_wrong_states_refused_against_first_digest(self):
        bad_key = self.key[:-1] + bytes([self.key[-1] ^ 1])
        bad_a = bytes([model.A[0] ^ 1]) + model.A[1:]
        bad_b = bytes([model.B[0] ^ 1]) + model.B[1:]
        # Public default Schnorr verifying key, base-crypto/src/schnorr.rs:66-80.
        owner = b"\0" + bytes([43, 59, 242, 191, 89, 80, 243, 46, 116, 47, 12, 103,
                              140, 35, 90, 207, 180, 68, 188, 10, 108, 126, 200, 195,
                              239, 14, 120, 114, 89, 188, 199, 38])
        cases = {
            "key bit": (bad_key, {}),
            "fingerprint A": (self.key, {"a": bad_a}),
            "fingerprint B": (self.key, {"b": bad_b}),
            "swap A and B": (self.key, {"a": model.B, "b": model.A}),
            "stopped": (self.key, {"stopped": True}),
            "operation name": (self.key, {"operation": b"claim"}),
            "one owner": (self.key, {"owners": (owner,)}),
            "threshold": (self.key, {"threshold": 2}),
            "second operation": (self.key, {"additional_operations": (b"other",)}),
            # TokenType::Dust discriminator, coin-structure/src/coin.rs:287-291.
            "balance": (self.key, {"balances": ((b"\2", 1),)}),
        }
        for label, (key, kwargs) in cases.items():
            with self.subTest(label=label):
                digest = hashlib.sha256(model.stop(key, **kwargs)).hexdigest()
                self.assertNotEqual(digest, model.BEFORE)
                with self.assertRaisesRegex(ValueError, "state digest differs"):
                    model.require_digest(model.stop(key, **kwargs), model.BEFORE)
        self.assertEqual(len(cases), 10)
        record = json.loads((ROOT / "docs/development/either-key-state-digests.json").read_text())
        self.assertEqual(record["refusalsAgainstFirstDigest"], {
            label: {"sha256": hashlib.sha256(model.stop(key, **kwargs)).hexdigest(), "exit": 1}
            for label, (key, kwargs) in cases.items()})

    def test_reader_refuses_trailing_and_truncated_wire(self):
        raw = model.stop(self.key)
        for data in (raw[:-1], raw + b"\0"):
            with self.subTest(size=len(data)), self.assertRaises(ValueError):
                model.Reader(data).node_list()

    def test_record_matches_outputs(self):
        record = json.loads((ROOT / "docs/development/either-key-state-digests.json").read_text())
        self.assertEqual(record["reconstruction"], model.results())
        self.assertEqual(record["verifier"], {"size": len(self.key), "sha256": model.KEY_SHA})
        self.assertEqual(record["fingerprintA"], model.A.hex())
        self.assertEqual(record["fingerprintB"], model.B.hex())
        self.assertEqual(record["operation"], "stop")
        self.assertEqual(record["maintenanceAuthority"], {"committee": [], "threshold": 1, "counter": 0})
        self.assertEqual(record["balance"], {})
        for name, stopped in (("before", False), ("after", True)):
            state = model.array([model.cell(model.A, 32), model.cell(model.B, 32),
                                 model.cell(bytes([int(stopped)]), 1)])
            self.assertEqual(record["stateShape"][name], {
                "chargedPathNibbles": len(model.nibbles(state.arena_key())),
                "nodeCount": len(model.Reader(model.stop(self.key, stopped=stopped)).node_list())
            })

    def printed(self):
        with contextlib.redirect_stdout(io.StringIO()) as output:
            code = model.main()
        return code, json.loads(output.getvalue())

    def test_command_is_red_when_a_state_differs(self):
        self.assertEqual(self.printed()[0], 0)
        for name in ("BEFORE", "AFTER"):
            with self.subTest(digest=name), patch.object(model, name, "0" * 64):
                code, record = self.printed()
                self.assertEqual(code, 1)
                self.assertIs(record["stop"][name.lower()]["matches"], False)
        with patch.object(model, "flag", lambda n, flags=0: bytes([flags | n | 128])):
            code, record = self.printed()
        self.assertEqual(code, 1)
        self.assertEqual({row["matches"] for group in record.values() for row in group.values()}, {False})

    def test_another_key_file_is_refused(self):
        with patch.object(model, "KEY_SHA", "0" * 64), self.assertRaisesRegex(ValueError, "wrong stop verifier"):
            model.results()

    def test_what_the_program_cannot_encode_is_refused(self):
        with self.assertRaisesRegex(ValueError, "by-reference descendants"):
            model.charged(model.Node(b"\1", (model.Node(b"x" * 1023),)))
        with self.assertRaisesRegex(ValueError, "duplicate trie path"):
            model.trie([((1,), model.Node(b"a")), ((1,), model.Node(b"b"))])
        with self.assertRaisesRegex(ValueError, "value exceeds alignment"):
            model.cell(b"\1\1", 1)

    def test_node_hash_and_size_limit_as_in_the_source(self):
        child = model.Node(b"c")
        expected = hashlib.sha256(b"\2\0\0\0ab" + hashlib.sha256(b"\1\0\0\0c").digest()).digest()
        self.assertEqual(model.Node(b"ab", (child,)).digest(), expected)
        self.assertTrue(model.Node(b"x" * 1022).direct())
        self.assertFalse(model.Node(b"x" * 1023).direct())

    def test_scale_integer_boundaries(self):
        for number in (0, 63, 64, 16383, 16384, 2**30 - 1, 2**30, 2**128 - 1):
            self.assertEqual(model.Reader(model.scale(number)).uint(), number)


if __name__ == "__main__":
    unittest.main()
