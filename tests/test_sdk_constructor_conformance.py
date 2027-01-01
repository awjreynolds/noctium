"""Check constructor stream agreement with independent exhaustive fixtures."""
from hashlib import sha256
from pathlib import Path
import json
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-constructor-conformance.py"))
COUNT = 65_536


def native_ffi_modules():
    modules = {str(path.relative_to(ROOT)) for path in (ROOT / "runtime/src/native_ffi").rglob("*.rs")}
    return modules | {"runtime/src/abi_guard.rs"}


class ConstructorConformance(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        base = Path(directory.name)
        frames = b"".join(f'{{"seedValue":"{seed}"}}\n'.encode() for seed in range(COUNT))
        cells = b"".join(
            f'{{"initialAmount":"{seed}","spent":false}}\n'.encode() for seed in range(COUNT)
        )
        cls.inputs = {
            "lean": (base / "lean.ndjson", frames),
            "generated": (base / "generated.ndjson", frames),
            "cells": (base / "cells.ndjson", cells),
        }
        for path, content in cls.inputs.values():
            path.write_bytes(content)
        cls.expected = {
            "count": COUNT,
            "framesSha256": sha256(frames).hexdigest(),
            "cellsSha256": sha256(cells).hexdigest(),
        }

    def check_frames(self):
        return CHECK["check_frames"](*(path for path, _ in self.inputs.values()))

    def setUp(self):
        self.check_frames()

    def assert_rejected(self, replacements, text):
        try:
            for stream, content in replacements.items():
                path, _ = self.inputs[stream]
                path.write_bytes(content)
            with self.assertRaisesRegex(ValueError, text):
                self.check_frames()
        finally:
            for stream in replacements:
                path, original = self.inputs[stream]
                path.write_bytes(original)

    def test_native_ffi_modules_are_reviewed(self):
        self.assertFalse(CHECK["PENDING_R6_I0"])
        for name in native_ffi_modules():
            with self.subTest(name=name):
                self.assertEqual(CHECK["SUPPORT"][name], sha256((ROOT / name).read_bytes()).hexdigest())

    def test_pending_native_ffi_module_stops_replay(self):
        name = "runtime/src/abi_guard.rs"
        with patch.dict(CHECK["PENDING_R6_I0"], {name: sha256((ROOT / name).read_bytes()).hexdigest()}):
            with self.assertRaisesRegex(ValueError, "R6-i0 native FFI modules await review"):
                CHECK["check_inputs"](ROOT, False)

    def test_reviewed_support(self):
        reviewed = json.loads((ROOT / "scripts/proofs/reviewed-inputs.json").read_text())
        native = {path: pin for step, path, pin, holder in reviewed
                  if step == "R6-i0" and holder == "scripts/proofs/check-sdk-constructor-conformance.py"
                  and path.startswith("runtime/src/")}
        self.assertEqual(native, {path: pin for path, pin in CHECK["SUPPORT"].items()
                                  if path.startswith("runtime/src/")})
        self.assertLessEqual(native_ffi_modules(), set(native))
        support = {
            "runtime/Cargo.lock", "runtime/src/constructor.rs", "runtime/src/collection_ffi.rs",
            "runtime/src/constructor/actions.rs", "runtime/src/constructor/initialization.rs",
            "runtime/src/constructor/bounded_byte_defaults.rs",
            "runtime/src/collection_ffi/opaque_marker_tests.rs",
            "runtime/src/lib.rs", "runtime/src/native_ffi.rs", "runtime/tests/common/cell_snapshot.rs",
            "runtime/src/environment.rs", "runtime/src/expression.rs", "runtime/src/expression/evaluate.rs",
            "runtime/src/impact_widths.rs", "runtime/src/ledger_schema.rs",
            "runtime/src/ledger_schema/operations.rs", "runtime/src/ledger_schema/record_values.rs",
            "runtime/src/ledger_schema/records.rs", "runtime/src/ledger_schema/trees.rs",
            "runtime/src/native_state/create.rs", "runtime/src/native_state/read.rs", "runtime/src/plan.rs",
            "runtime/src/plan/continuation.rs", "runtime/src/plan/diagnostics.rs",
            "runtime/src/preparation.rs", "runtime/src/preparation/cursor.rs",
            "runtime/src/preparation/cursor/advance.rs", "runtime/src/preparation/cursor/context.rs",
            "runtime/src/preparation/cursor/counters.rs", "runtime/src/preparation/cursor/driver.rs",
            "runtime/src/preparation/cursor/finish.rs", "runtime/src/preparation/cursor/inactive.rs",
            "runtime/src/preparation/cursor/lists.rs", "runtime/src/preparation/cursor/maps.rs",
            "runtime/src/preparation/cursor/merkle.rs", "runtime/src/preparation/cursor/reads.rs",
            "runtime/src/preparation/cursor/records.rs", "runtime/src/preparation/cursor/refused_tests.rs",
            "runtime/src/preparation/cursor/stack.rs", "runtime/src/preparation/cursor/tokens.rs",
            "runtime/src/preparation/ops.rs", "runtime/src/preparation/probe.rs",
            "runtime/src/preparation/reads.rs", "runtime/src/primitives.rs", "runtime/src/return_views.rs",
            "runtime/src/value.rs", "runtime/src/value/encoding.rs", "runtime/src/value/unsigned.rs",
            "runtime/tests/sdk_constructor_abi.rs", "scripts/proofs/sdk-constructor-abi.mjs",
            "proofs/SDKInitializerABI.lean", "proofs/SDKInspectABI.lean",
            "proofs/SDKInitializerPolicy.lean", "proofs/SDKInitializerVerification.lean",
            "proofs/SDKInitializerBridge.lean", "proofs/SDKInitializerOperation.lean",
            "proofs/SDKConstructorInspectPolicy.lean", "proofs/SDKConstructorInspectRelation.lean",
            "proofs/SDKConstructorInspectImpact.lean",
        } | set(native) | set(CHECK["INITIAL"]["SUPPORT"]) | set(CHECK["INSPECT"]["SUPPORT"])
        self.assertEqual(set(CHECK["SUPPORT"]), support)
        for name, pin in CHECK["SUPPORT"].items():
            self.assertEqual(sha256((ROOT / name).read_bytes()).hexdigest(), pin, name)

    def test_retained_report(self):
        self.assertEqual(self.expected["framesSha256"], CHECK["FRAMES"])
        runtime = CHECK["NAMED"]["retained"](ROOT / CHECK["RUNTIME"], CHECK, ROOT)
        for key, value in self.expected.items():
            self.assertEqual(runtime[key], value)
        self.assertEqual(runtime["rustTest"], "generated_constructor_abi_cells")
        self.assertEqual(runtime["proofReportSha256"], sha256((ROOT / CHECK["RETAINED"]).read_bytes()).hexdigest())
        self.assertEqual(runtime["clientSha256"], CHECK["CLIENT"])
        self.assertEqual(set(CHECK["CLIENT"]), {
            "package.json", "dist/ConstructorPreflight.inspect.js", "node_modules/@noctium/sdk/package.json",
            "node_modules/@noctium/sdk/dist/index.js", "node_modules/@noctium/sdk/dist/binding.js",
        })

    def test_exhaustive_canonical_streams(self):
        self.assertEqual(self.check_frames(), self.expected)

    def test_crossed_constructor_values(self):
        frame = b'{"seedValue":"19"}\n'
        wrong_frame = b'{"seedValue":"20"}\n'
        cell = b'{"initialAmount":"19","spent":false}\n'
        for streams, row, replacement, text in (
            (("lean",), frame, wrong_frame, "wrong Lean row for seed 19"),
            (("generated",), frame, wrong_frame, "wrong SDK row for seed 19"),
            (("lean", "generated"), frame, wrong_frame, "wrong Lean row for seed 19"),
            (("cells",), cell, b'{"initialAmount":"20","spent":false}\n',
             "wrong native Cell row for seed 19"),
            (("cells",), cell, b'{"initialAmount":"19","spent":true}\n',
             "wrong native Cell row for seed 19"),
        ):
            with self.subTest(streams=streams, replacement=replacement):
                self.assert_rejected({
                    stream: self.inputs[stream][1].replace(row, replacement, 1)
                    for stream in streams
                }, text)

    def test_noncanonical_records(self):
        frame = b'{"seedValue":"19"}\n'
        cell = b'{"initialAmount":"19","spent":false}\n'
        rows = {"lean": "Lean", "generated": "SDK", "cells": "native Cell"}
        for stream, row, replacement in (
            ("lean", frame, b'{"seedValue":19}\n'),
            ("generated", frame, b'{"seedValue":"019"}\n'),
            ("generated", frame, b'{"seedValue":"19"}\r\n'),
            ("generated", frame, b'{"seedValue":"19","other":null}\n'),
            ("cells", cell, b'{"initialAmount":19,"spent":false}\n'),
            ("cells", cell, b'{"initialAmount":"19","spent":0}\n'),
            ("cells", cell, b'{"initialAmount":"19"}\n'),
            ("cells", cell, b'{"spent":false,"initialAmount":"19"}\n'),
        ):
            with self.subTest(stream=stream, replacement=replacement):
                self.assert_rejected({
                    stream: self.inputs[stream][1].replace(row, replacement, 1)
                }, f"wrong {rows[stream]} row for seed 19")

    def test_reordered_records(self):
        in_order = b'{"seedValue":"19"}\n{"seedValue":"20"}\n'
        reordered = b'{"seedValue":"20"}\n{"seedValue":"19"}\n'
        self.assert_rejected({
            stream: self.inputs[stream][1].replace(in_order, reordered, 1)
            for stream in ("lean", "generated")
        }, "wrong Lean row for seed 19")

    def test_truncated_and_extra_records(self):
        rows = {"lean": "Lean", "generated": "SDK", "cells": "native Cell"}
        for stream, (_, content) in self.inputs.items():
            before_last, last = content[:-1].rsplit(b"\n", 1)
            wrong = f"incomplete run: wrong {rows[stream]} row for seed 65535"
            for change, replacement, text in (
                ("truncated", content[:-1], wrong),
                ("missing last row", before_last + b"\n", wrong),
                ("extra row", content + last + b"\n", "extra constructor rows"),
                ("trailing newline", content + b"\n", "extra constructor rows"),
            ):
                with self.subTest(stream=stream, change=change):
                    self.assert_rejected({stream: replacement}, text)


if __name__ == "__main__":
    unittest.main()
