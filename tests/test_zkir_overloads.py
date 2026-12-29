"""Check that the ZKIR overload checker rejects incomplete and stale inventories."""

import copy
import hashlib
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check-zkir-overloads.py"
spec = importlib.util.spec_from_file_location("check_zkir_overloads", SCRIPT)
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)

REVISION = "0123456789abcdef"
TYPES = """
pub enum IrType {
    Native,
    Bool, // a comment, Ignored
    Bytes(u32),
    Accumulator,
}
impl IrType {
    fn name(&self) -> String {
        match self {
            IrType::Native => "Scalar<BLS12-381>".to_string(),
            IrType::Bool => "Bool".to_string(),
            IrType::Bytes(n) => format!("Bytes<{n}>"),
            IrType::Accumulator => "Accumulator".to_string(),
        }
    }
}
"""
INSTRUCTIONS = """
pub enum Instruction {
    Neg {
        a: Operand,
    },
    Not {
        a: Operand,
    },
    Reverse {
        bytes: Operand,
    },
    ReverseBytes {
        bytes: Operand,
    },
    PublicInput {
        guard: Option<Operand>,
    },
    Sha512 {
        inputs: Vec<Operand>,
    },
    IntoBytes32 {
        input: Operand,
    },
    Copy {
        val: Operand,
    },
    Output {
        vals: Vec<Operand>,
    },
    InnerProof {
        guard: Operand,
    },
    Accumulate {
        inputs: Vec<Operand>,
    },
    VerifyAccumulator {
        input: Operand,
    },
}
"""
CIRCUIT = """
fn fab_decode_to_bytes_atom(align: &AlignmentAtom) -> Result<(), Error> {
    match align {
        AlignmentAtom::Field => {
            Ok(())
        }
        AlignmentAtom::Compress => {
            Err(Error::Synthesis("no".into()))
        }
    }
}
    fn circuit(&self) -> Result<(), Error> {
            match ins {
                I::Neg { a } => {
                    let result = neg_incircuit(std, layouter, &a_val)?;
                }
                I::Not { a } => {
                    let a: AssignedNative<_> = a_val.try_into()?;
                }
                I::Reverse { bytes } | I::ReverseBytes { bytes } => {
                    let mut bytes: Vec<AssignedByte<outer::Scalar>> = bytes.try_into()?;
                }
                I::PublicInput {
                    guard: _,
                } => {
                    assign_incircuit(std, layouter, val_t, &[value])?;
                }
                I::Sha512 { inputs } => {
                    let x: AssignedNative<_> = x.try_into()?;
                }
                I::IntoBytes32 { input } => {
                    let bytes = circuit_value_to_bytes32(to_bytes_incircuit(std, layouter, &x)?)?;
                }
                I::Copy { val } => {
                    if let CircuitValue::Accumulator(_) = val {
                        return Err(Error::Synthesis("no".into()));
                    }
                }
                I::Output { vals } => {
                    outputs.push(value);
                }
                I::InnerProof { guard: _ } => {
                    proofs.insert(output.clone(), proof_value);
                }
                I::Accumulate { inputs } => {
                    let acc = accumulate_incircuit(std, layouter, &accs)?;
                }
                I::VerifyAccumulator { input } => {
                    let acc: AssignedAccumulator<_> = input.try_into()?;
                }
            }
    }
"""
HELPERS = """
pub fn neg_incircuit(
    x: &CircuitValue,
) -> Result<CircuitValue, plonk::Error> {
    match x {
        Native(a) => std_lib.neg(layouter, a),
        Bool(a) => std_lib.not(layouter, a),

        _ => Err(plonk::Error::Synthesis("no".into())),
    }
}
pub fn to_bytes_incircuit(
    value: &CircuitValue,
) -> Result<CircuitValue, plonk::Error> {
    match value {
        Native(x) => std_lib.assigned_to_le_bytes(layouter, x),
        Bool(x) => {
            sec1_compress_incircuit(std_lib, layouter, x)
        }
    }
}
pub fn assign_incircuit(
    t: &IrType,
) -> Result<Vec<CircuitValue>, Error> {
    match t {
        IrType::Native => {
            assign()
        }
        IrType::Bytes(n) => {
            assign()
        }
    }
}
"""
NATIVE = checker.NATIVE
FILES = {"ir_types.rs": TYPES, "ir.rs": INSTRUCTIONS, "ir_vm.rs": CIRCUIT, "helpers.rs": HELPERS}
TESTED = {
    "signature": NATIVE,
    "status": "tested",
    "fixture": "runtime/tests/fixtures/a.zkir",
    "test": "runtime/tests/a.rs::accepts",
    "theorem": None,
    "proof": None,
}
RELATION = {
    "inputs": [{"name": "%x", "type": "Scalar<Secp256k1>"}],
    "instructions": [
        {"op": "public_input", "guard": "%g", "type": NATIVE, "output": "%n"},
        {"op": "ec_mul_generator", "scalar": "%x", "output": "%p"},
        {"op": "into_coordinates", "point": "%p", "outputs": ["%u", "%v"]},
        {"op": "add", "a": "%u", "b": "%v", "output": "%s"},
        {"op": "to_bytes", "input": "%p", "output": "%b"},
        {"op": "bytes_into_natives", "bytes": "%b", "outputs": ["%l", "%h"]},
        {"op": "impact", "guard": "%n", "inputs": ["%l", "0x01"]},
        {"op": "output", "vals": ["%h"]},
    ],
}


class DerivationTests(unittest.TestCase):
    def test_overloads_follow_circuit_synthesis(self):
        native, octets = NATIVE, "Bytes<n>"
        self.assertEqual(
            checker.PinnedSource(FILES).overloads(),
            {
                "input": {native, "Bool", octets, "Accumulator"},
                "neg": {native, "Bool"},
                "not": {native},
                "reverse": {octets},
                "reverse_bytes": {octets},
                "public_input": {native, octets, f"{native} if guard", f"{octets} if guard"},
                "sha512": {"field atom"},
                "into_bytes32": {native},
                "copy": {native, "Bool", octets},
                "output": {native, "Bool", octets, "Accumulator"},
                "inner_proof": {native},
                "accumulate": {"Accumulator"},
                "verify_accumulator": {"Accumulator"},
            },
        )

    def test_unmatched_instruction_is_refused(self):
        files = FILES | {"ir.rs": INSTRUCTIONS.replace("    Not {", "    Inv {")}
        with self.assertRaisesRegex(ValueError, "could not be matched to circuit synthesis"):
            checker.PinnedSource(files)

    def test_unknown_operand_rule_is_refused(self):
        files = FILES | {"ir_vm.rs": CIRCUIT.replace("let a: AssignedNative<_>", "let a: Other")}
        with self.assertRaisesRegex(ValueError, "operand types of not"):
            checker.PinnedSource(files).overloads()

    def test_relation_types_follow_the_operations(self):
        self.assertEqual(
            checker.Relation(RELATION).found,
            {
                ("input", "Scalar<Secp256k1>"),
                ("public_input", f"{NATIVE} if guard"),
                ("ec_mul_generator", "Scalar<Secp256k1>"),
                ("into_coordinates", "Point<Secp256k1>"),
                ("add", "Base<Secp256k1>"),
                ("to_bytes", "Point<Secp256k1>"),
                ("bytes_into_natives", "Bytes<n>"),
                ("impact", f"{NATIVE} if guard"),
                ("output", NATIVE),
            },
        )


class PinnedSourceTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.home = Path(directory.name)
        self.source = self.home / "git/checkouts/midnight-zkir-1" / REVISION[:7] / "zkir/src"
        (self.source / "ir_instructions").mkdir(parents=True)
        sources = {}
        for name, text in FILES.items():
            path = f"ir_instructions/{name}" if name == "helpers.rs" else name
            (self.source / path).write_text(text)
            sources[name] = {
                "revision": REVISION,
                "path": f"zkir/src/{path}",
                "sha256": hashlib.sha256(text.encode()).hexdigest(),
            }
        self.matrix = {"target": {"zkirRevision": REVISION}, "sources": sources}

    def test_recorded_digests_are_required(self):
        checker.read_source(self.home, self.matrix)
        (self.source / "ir.rs").write_text(INSTRUCTIONS + "\n")
        with self.assertRaisesRegex(ValueError, r"digest mismatch: zkir/src/ir\.rs"):
            checker.read_source(self.home, self.matrix)

    def test_unpinned_helper_is_refused(self):
        (self.source / "ir_instructions/new.rs").write_text("")
        with self.assertRaisesRegex(ValueError, r"without a recorded digest: \['new\.rs'\]"):
            checker.read_source(self.home, self.matrix)

    def test_absent_checkout_is_reported(self):
        self.matrix["target"]["zkirRevision"] = "f" * 40
        with self.assertRaisesRegex(ValueError, "run cargo fetch"):
            checker.read_source(self.home, self.matrix)


class CoverageTests(unittest.TestCase):
    def test_missing_and_extra_rows_are_refused(self):
        recorded = {"not": {NATIVE: TESTED}}
        checker.check_coverage(recorded, {"not": {NATIVE}})
        with self.assertRaisesRegex(ValueError, r"not has no row for \['Bool'\]"):
            checker.check_coverage(recorded, {"not": {NATIVE, "Bool"}})
        with self.assertRaisesRegex(ValueError, "inv has no row"):
            checker.check_coverage(recorded, {"not": {NATIVE}, "inv": {NATIVE}})
        with self.assertRaisesRegex(ValueError, "does not admit"):
            checker.check_coverage(recorded, {"not": set()})

    def test_duplicate_rows_are_refused(self):
        entry = {"jsonOpcode": "not", "overloads": [TESTED, TESTED]}
        with self.assertRaisesRegex(ValueError, "duplicate overload row"):
            checker.rows({"entries": [entry]})

    def test_row_claims_are_checked(self):
        missing = {
            "signature": NATIVE,
            "status": "missing",
            "note": "n",
            "implementation": dict.fromkeys(checker.IMPLEMENTATION, "x"),
            "proof": None,
        }
        checker.check_row("row", missing, {"not"}, set())
        redundant = {
            "signature": NATIVE,
            "status": "redundant",
            "replacement": ["not"],
            "note": "n",
            "proof": "native_constraints",
        }
        checker.check_row("row", redundant, {"not"}, set())
        cases = [
            (TESTED | {"status": "planned"}, "unknown status"),
            (TESTED | {"note": "n"}, "wrong fields"),
            ({key: TESTED[key] for key in TESTED if key != "proof"}, "wrong fields"),
            (TESTED | {"theorem": "Noctium.absent"}, "theorem that does not exist"),
            (redundant | {"replacement": ["gone"]}, "unknown replacement"),
            (missing | {"implementation": {"source": "x"}}, "incomplete implementation note"),
            (missing | {"status": "later"}, "wrong fields"),
        ]
        for row, message in cases:
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                checker.check_row("row", row, {"not"}, set())


class EmissionTests(unittest.TestCase):
    RUST = """
#[test]
fn accepts() {
    include_str!("fixtures/a.zkir");
}

#[test]
#[ignore = "slow"]
fn waits() {}
"""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        (self.root / "runtime/tests/fixtures").mkdir(parents=True)
        (self.root / "runtime/tests/a.rs").write_text(self.RUST)
        self.relations = {TESTED["fixture"]: {("not", NATIVE)}}

    def refuse(self, change, message, relations=None):
        recorded = {"not": {NATIVE: TESTED | change}}
        with self.assertRaisesRegex(ValueError, message):
            checker.check_emission(self.root, recorded, relations or self.relations)

    def test_tested_rows_need_an_emitted_relation_and_a_running_test(self):
        checker.check_emission(self.root, {"not": {NATIVE: TESTED}}, self.relations)
        self.refuse({"test": "runtime/tests/a.rs::absent"}, "test that does not exist")
        self.refuse({"test": "runtime/tests/b.rs::accepts"}, "test that does not exist")
        self.refuse({"test": "runtime/tests/a.rs::waits"}, "ignored test")
        self.refuse({}, "does not occur in", {TESTED["fixture"]: {("neg", NATIVE)}})
        other = "runtime/tests/fixtures/b.zkir"
        self.refuse({"fixture": other}, "does not load", {other: {("not", NATIVE)}})

    def test_only_a_module_of_the_test_file_itself_may_load_the_fixture(self):
        other = "runtime/tests/fixtures/b.zkir"
        for folder, accepted in (("a", True), ("common", False)):
            with self.subTest(folder):
                (self.root / "runtime/tests" / folder).mkdir()
                (self.root / "runtime/tests" / folder / "data.rs").write_text('"../fixtures/b.zkir"')
                (self.root / "runtime/tests/a.rs").write_text(
                    f'#[path = "{folder}/data.rs"]\nmod data;\n{self.RUST}')
                if accepted:
                    row = {"not": {NATIVE: TESTED | {"fixture": other}}}
                    checker.check_emission(self.root, row, {other: {("not", NATIVE)}})
                else:
                    self.refuse({"fixture": other}, "does not load", {other: {("not", NATIVE)}})

    def test_emitted_overload_cannot_stay_missing(self):
        self.refuse({"status": "missing"}, "but the compiler emits it")
        self.refuse({"status": "later"}, "but the compiler emits it")

    def test_a_row_awaits_its_test_until_its_fixture_has_the_pinned_profile(self):
        relation = {"inputs": [{"name": "%x", "type": NATIVE}]}
        relation["instructions"] = [{"op": "not", "a": "%x", "output": "%y"}]
        fixture = self.root / TESTED["fixture"]
        fixture.write_text(json.dumps(relation))
        waiting = {"status": "only-on-zkir-3.2.1"}
        checker.check_emission(self.root, {"not": {NATIVE: TESTED | waiting}}, {"other": set()})
        self.refuse(waiting, "already has the pinned profile")
        self.refuse({}, "does not occur in", {"other": set()})
        self.refuse(waiting | {"test": "runtime/tests/a.rs::absent"}, "does not exist", {"o": set()})
        relation["instructions"][0]["op"] = "neg"
        fixture.write_text(json.dumps(relation))
        self.refuse(waiting, "does not occur in", {"other": set()})

    def test_only_compiled_relations_of_the_pinned_profile_count(self):
        fixtures = self.root / "runtime/tests/fixtures"
        for name in ("compiled", "older", "handwritten"):
            (fixtures / f"{name}.zkir").write_text(json.dumps(RELATION))
        for name, revision in (("compiled", REVISION), ("older", "other")):
            plan = {"targetProfile": {"nativeSource": {"revision": revision}}}
            (fixtures / f"{name}.impact.json").write_text(json.dumps(plan))
        found = checker.compiled_relations(self.root, REVISION)
        self.assertEqual(list(found), ["runtime/tests/fixtures/compiled.zkir"])


class RepositoryTests(unittest.TestCase):
    def test_recorded_rows_match_retained_relations_and_tests(self):
        matrix = json.loads((ROOT / checker.MATRIX).read_text())
        recorded = checker.rows(matrix)
        relations = checker.compiled_relations(ROOT, matrix["target"]["zkirRevision"])
        checker.check_emission(ROOT, recorded, relations)
        changed = copy.deepcopy(recorded)
        changed["mul"][NATIVE]["status"] = "missing"
        with self.assertRaisesRegex(ValueError, "mul .* but the compiler emits it"):
            checker.check_emission(ROOT, changed, relations)


if __name__ == "__main__":
    unittest.main()
