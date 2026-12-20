"""Check caller unit and byte-route readback for every UInt8 and Boolean input."""

from hashlib import sha256
import json
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-caller-readback.py"))
COUNT = 131_072
ROUTE = b'[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]'
ROW = (
    b'{"amount":7,"okay":false,"expected":14,"result":null,'
    b'"state":{"route":{"kind":"bytes","values":' + ROUTE + b'}}}\n'
)


class CallerReadback(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.path = Path(directory.name) / "readback.jsonl"
        state = {"route": {"kind": "bytes", "values": list(range(32))}}
        cls.canonical = b"".join(
            (json.dumps({
                "amount": amount,
                "okay": okay,
                "expected": expected,
                "result": None,
                "state": state,
            }, separators=(",", ":")) + "\n").encode("ascii")
            for amount in range(256)
            for okay in (False, True)
            for expected in range(256)
        )

    def assert_rejected(self, data):
        self.path.write_bytes(data)
        with self.assertRaises(ValueError):
            CHECK["check_results"](self.path)

    def assert_row_rejected(self, field, replacement):
        self.assertIn(field, ROW)
        self.assertIn(ROW, self.canonical)
        self.assert_rejected(self.canonical.replace(ROW, ROW.replace(field, replacement), 1))

    def test_caller_evidence(self):
        for path in ("runtime/tests/sdk_caller_readback.rs", "runtime/tests/common/cell_snapshot.rs",
                     "runtime/src/collection_ffi.rs", "scripts/proofs/SDKCallerFrames.lean",
                     "scripts/proofs/sdk-caller-readback.mjs", "scripts/proofs/build-sdk-caller-client.sh",
                     "sdk/typescript/src/binding.ts", "sdk/typescript/src/index.ts"):
            self.assertEqual(CHECK["SUPPORT"][path], sha256((ROOT / path).read_bytes()).hexdigest())
        raw = (ROOT / "docs/development/sdk-caller-readback.json").read_bytes()
        self.assertEqual(sha256(raw).hexdigest(), CHECK["READBACK"])
        report = json.loads(raw)
        self.assertEqual(report["operation"], "TypedWitness.PairCaller.forward")
        self.assertIs(report["releaseCredit"], False)
        self.assertEqual(report["count"], COUNT)
        self.assertEqual(report["rustTest"], "generated_pair_caller_abi_readback")
        self.assertEqual(report["smokeTest"], "generated_pair_caller_readback_smoke")
        self.assertEqual(report["proofReportSha256"], sha256((ROOT / CHECK["RETAINED"]).read_bytes()).hexdigest())
        self.assertEqual(report["framesSha256"], CHECK["FRAMES"])
        self.assertEqual(report["clientSha256"], CHECK["CLIENT"])
        self.assertEqual(report["resultsSha256"], sha256(self.canonical).hexdigest())

    def test_exhaustive_canonical_stream(self):
        self.path.write_bytes(self.canonical)
        self.assertEqual(CHECK["check_results"](self.path), {
            "count": COUNT,
            "resultsSha256": sha256(self.canonical).hexdigest(),
        })

    def test_crossed_input_fields_and_types(self):
        for field, replacement in (
            (b'"amount":7', b'"amount":14'),
            (b'"amount":7', b'"amount":"7"'),
            (b'"okay":false', b'"okay":true'),
            (b'"okay":false', b'"okay":0'),
            (b'"expected":14', b'"expected":7'),
            (b'"expected":14', b'"expected":"14"'),
        ):
            with self.subTest(field=field, replacement=replacement):
                self.assert_row_rejected(field, replacement)

    def test_unit_result(self):
        for replacement in (b'{}', b'[]', b'false'):
            with self.subTest(replacement=replacement):
                self.assert_row_rejected(b'"result":null', b'"result":' + replacement)

    def test_route_kind_values_and_order(self):
        for field, replacement in (
            (b'"route":', b'"other":'),
            (b'"kind":"bytes"', b'"kind":"struct"'),
            (ROUTE, ROUTE.replace(b"[0,1,", b"[1,0,")),
            (ROUTE, ROUTE.replace(b"[0,1,", b"[-1,1,")),
            (ROUTE, ROUTE.replace(b"[0,1,", b"[256,1,")),
            (ROUTE, ROUTE.replace(b"[0,1,", b'["0",1,')),
            (ROUTE, ROUTE.replace(b"[0,1,", b"[1,")),
            (ROUTE, ROUTE.replace(b"[0,1,", b"[32,0,1,")),
        ):
            with self.subTest(replacement=replacement):
                self.assert_row_rejected(field, replacement)

    def test_noncanonical_encoding(self):
        for field, replacement in (
            (b'"amount":7,"okay":false', b'"okay":false,"amount":7'),
            (b'"kind":"bytes","values":' + ROUTE, b'"values":' + ROUTE + b',"kind":"bytes"'),
            (b'"result":null', b'"result": null'),
            (b"\n", b"\r\n"),
        ):
            with self.subTest(replacement=replacement):
                self.assert_row_rejected(field, replacement)

    def test_reordered_rows(self):
        next_row = ROW.replace(b'"expected":14', b'"expected":15')
        self.assertIn(ROW + next_row, self.canonical)
        self.assert_rejected(self.canonical.replace(ROW + next_row, next_row + ROW, 1))

    def test_exact_end_of_file(self):
        before_last, last = self.canonical[:-1].rsplit(b"\n", 1)
        for change, altered in (
            ("missing row", before_last + b"\n"),
            ("partial row", self.canonical[:-8]),
            ("missing LF", self.canonical[:-1]),
            ("extra row", self.canonical + last + b"\n"),
            ("blank line", self.canonical + b"\n"),
            ("trailing space", self.canonical + b" "),
        ):
            with self.subTest(change=change):
                self.assert_rejected(altered)


if __name__ == "__main__":
    unittest.main()
