"""Hosts load a circuit through the compiler record or from a verified bundle.

The type enforces validation. This test also lists each
place outside the tests that loads a circuit, so a new one needs a decision.

The test reads text, not types. It cannot see a new caller of a function that already loads a
circuit, a listed load that takes its bytes from elsewhere, or a decode of a struct that holds a
circuit. A review has to look for these.
"""

import re
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LOADS = {
    "scripts/offline_cost.rs": (2, "checked compiler output for the cost driver"),
    "runtime/src/localnet/point_and_list_cells.rs": (4, "verified bundle circuits in localnet tests"),
    "runtime/src/localnet/record_map_updates.rs": (7, "verified bundle circuits and sizes in localnet tests"),
    "runtime/src/localnet/reset_and_sealed_state.rs": (7, "verified bundle circuits and sizes in localnet tests"),
    "runtime/src/assembly/continuation.rs": (1, "the caller circuit from the verified bundle"),
    "runtime/src/assembly/prepared_callee.rs": (1, "the callee circuit from the verified bundle"),
    "runtime/src/circuit.rs": (2, "CheckedCircuit wraps the decoded program after validation"),
    "runtime/src/inner_proofs.rs": (1, "checks the key digest and reconstructs the program from the trusted base"),
    "runtime/src/lib.rs": (1, "load_circuit itself"),
    "runtime/src/artifacts.rs": (3, "its loader, a verified bundle, and the keys after the check"),
    "runtime/src/compiler_record.rs": (1, "compares both digests first"),
    "runtime/src/funding.rs": (1, "the dust circuit, after the comparison with its pinned digest"),
    "runtime/src/native_ffi/composition_owner.rs": (1, "a verified bundle"),
    "runtime/src/proof/key_material.rs": (1, "a verified bundle, and the key material made from it"),
    "runtime/src/proof/service.rs": (3, "a verified bundle, and the key material made from it"),
    "runtime/src/proof/composition.rs": (1, "only the size, of a circuit fixture in a test"),
    "runtime/src/proof/tests.rs": (1, "circuit fixtures in unit tests"),
    "runtime/src/witness_execution/tests.rs": (1, "circuit fixtures in unit tests"),
    "runtime/src/assembly/argument_record/tests.rs": (1, "compiled circuits of the grouped call tests"),
    "runtime/src/assembly/replay/tests.rs": (2, "the import and loader for ordered sibling fixtures from one compiler run"),
    "runtime/src/assembly/tests.rs": (3, "circuit fixtures in unit tests"),
    "runtime/src/bin/noctium-bundle.rs": (2, "only the size, from the bundle it just made"),
    "runtime/src/bin/noctium-replay.rs": (1, "size only, from the Compact twin by entry name, never paired with a plan"),
    "runtime/src/localnet_store/live_project.rs": (1, "the circuit role of a verified bundle"),
    "runtime/src/localnet/live_contract.rs": (2, "test code, from a verified bundle"),
    "runtime/examples/claim_deployment/mod.rs": (2, "only its size; the assembler checks it"),
    "runtime/examples/effect_rows.rs": (2, "the import and call for generated rows in the Rust and Lean comparison"),
    "runtime/examples/row_constraints/main.rs": (2, "the import and call for circuits that it builds itself"),
    "runtime/examples/confidential_token_localnet.rs": (2, "a verified bundle"),
    "runtime/examples/hostile_wires/planting.rs": (2, "only the type; load_files checks the circuit in report.rs"),
    "runtime/examples/native_client/race.rs": (1, "a verified bundle, after the check of its keys"),
    "runtime/examples/native_client.rs": (3, "verified standalone and sequence bundles for parameters and cost"),
    "runtime/examples/opaque_byte_map_localnet.rs": (3, "verified bundles"),
    "scripts/localnet10/counter/src/main.rs": (1, "the counter tool, which makes its own keys"),
}
TEST_FILE = re.compile(r"_tests?\.rs$|/tests/|/proof/guarded_(partials|reads)")
TEST_ITEM = re.compile(r"#\[cfg\((?:all\()?test\b[^\]]*\)\]")
HOSTS = ("runtime/src", "runtime/examples", "runtime/web", "scripts/localnet10", "scripts/offline_cost.rs")
LOAD = re.compile(
    r"\bIrSource\s*>?\s*::\s*(?:load(?:_ir_from_tagged)?|deserialize)\b"
    r"|(?<!fn )\bload_circuit\b"
    r"|::\s*<[^;{}=]*(?<!ProverKey<)\bIrSource\b[^;{}=]*>\s*\("
    r"|\blet\s+(?:mut\s+)?\w+\s*:[^;=]*\bIrSource\b"
    r"|\bIrSource\s+as\b"
    r"|\btype\s+\w+\s*=[^;]*\bIrSource\b"
)
NOT_CODE = re.compile(
    r"//[^\n]*|/\*.*?\*/"
    r'|\bb?r(#*)".*?"\1'
    r'|"(?:\\.|[^"\\])*"'
    r"|'(?:\\(?:u\{[0-9a-fA-F_]+\}|x[0-9a-fA-F]{2}|.)|[^\\'\n])'",
    re.DOTALL,
)
REVIEW = (
    "A place that loads a circuit is new or gone. Show why the circuit belongs to its plan, then "
    "change LOADS. Look yourself for new callers of a listed function and for a listed load that "
    "takes its bytes from elsewhere: this test does not see them."
)


def without_tests(text: str) -> str:
    """Remove comments, literals and each item under `#[cfg(test)]` with its braces."""
    text = NOT_CODE.sub('""', text)
    while match := TEST_ITEM.search(text):
        depth, end = 0, len(text)
        for index in range(match.end(), len(text)):
            depth += {"{": 1, "}": -1}.get(text[index], 0)
            if depth == 0 and text[index] in ";}":
                end = index + 1
                break
        text = text[: match.start()] + text[end:]
    return text


def loads() -> dict[str, int]:
    listed = subprocess.run(
        ["git", "ls-files", "-co", "--exclude-standard", *HOSTS],
        cwd=ROOT, capture_output=True, text=True, check=True,
    ).stdout.splitlines()
    sources = [name for name in listed if name.endswith(".rs") and not TEST_FILE.search(name)]
    counts = {
        name: len(LOAD.findall(without_tests((ROOT / name).read_text()))) for name in sources
    }
    return {name: count for name, count in counts.items() if count}


class CircuitLoaderTest(unittest.TestCase):
    def test_hosts_load_circuits_only_where_listed(self) -> None:
        self.assertEqual(loads(), {name: count for name, (count, _) in LOADS.items()}, REVIEW)

    def test_each_way_to_load_a_circuit_counts(self) -> None:
        for text in (
            "IrSource::load(x)",
            "crate::zkir::IrSource::load_ir_from_tagged(x)",
            "crate::load_circuit(x)",
            "IrSource\n    ::load(x)",
            "<IrSource>::load(x)",
            "bytes.map(IrSource::load)",
            "bytes.map(crate::load_circuit)",
            "use crate::load_circuit as other;",
            "use crate::zkir::IrSource as Other;",
            "type Other = crate::zkir::IrSource;",
            "serde_json::from_slice::<IrSource>(x)",
            "let circuit: zkir::IrSource = serde_json::from_slice(x)?;",
            "let circuit: Result<IrSource> = decode(x);",
            "let (plan, circuit) = decode::<(Plan, IrSource)>(x)?;",
            "decode::<Option<IrSource>>(x)",
            "IrSource::deserialize(x)",
        ):
            self.assertEqual(len(LOAD.findall(text)), 1, text)

    def test_naming_the_circuit_type_does_not_count(self) -> None:
        for text in (
            "pub fn load_circuit(bytes: &[u8]) -> Result<IrSource> {",
            "fn check(circuit: &IrSource) {",
            "pub struct Checked { circuit: IrSource, prover: ProverKey<IrSource> }",
            "use crate::zkir::IrSource;",
            "key_payload::<ProverKey<IrSource>>(bytes)?;",
            "bundle.load(x)",
        ):
            self.assertEqual(LOAD.findall(text), [], text)

    def test_test_items_do_not_count_but_later_code_does(self) -> None:
        text = "#[cfg(test)]\nmod a { fn b() { IrSource::load(x) } }\nfn c() { IrSource::load(y) }"
        self.assertEqual(LOAD.findall(without_tests(text)), ["IrSource::load"])
        self.assertIn("load(y)", without_tests(text))
        self.assertEqual(without_tests("#[cfg(test)]\nmod a;\nfn b() {}"), "\nfn b() {}")

    def test_braces_and_names_outside_code_do_not_count(self) -> None:
        load = "\nfn c() { IrSource::load(y) }"
        for text in (
            '"{"', '"\\"{"', 'r#"{ " {"#', 'br"{"', "'{'", "b'{'", "'\\''; '{'",
            "1; // {", "/* {\n{ */ 1",
        ):
            code = without_tests(f"#[cfg(test)]\nmod a {{ fn b<'a>() {{ {text};\n}} }}{load}")
            self.assertEqual(LOAD.findall(code), ["IrSource::load"], text)
        for text in ("// IrSource::load(x)", '"IrSource::load(x)"', "/* load_circuit(x) */"):
            self.assertEqual(LOAD.findall(without_tests(text)), [], text)


if __name__ == "__main__":
    unittest.main()
