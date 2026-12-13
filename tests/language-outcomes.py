"""Exercise the Noctium source CLI on valid controls and first-error mutations."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


PROFILE = "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
CLI = ["lake", "env", "lean", "--run", "NoctiumMain.lean", "compile"]


def replace_once(text, before, after):
    assert text.count(before) == 1, before
    return text.replace(before, after)


def compile_case(root, label, source, error=None, *, witness=False, library=None):
    case = root / label
    case.mkdir()
    if isinstance(source, Path):
        path = source
    else:
        path = case / "Source.lean"
        path.write_text(source)
    output = case / "out"
    args = CLI + [str(path), "--target", PROFILE, "--emit", "ledger"]
    if witness:
        args.extend(["--emit", "witness"])
    env = dict(os.environ)
    if library is not None:
        env["LEAN_PATH"] = str(library)
    run = subprocess.run(args + ["--output", str(output)], env=env, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if error is None:
        assert run.returncode == 0, run.stdout
        assert list(output.glob("*.zkir")) and list(output.glob("*.impact.json"))
        print(label, "emitted")
        return output
    assert run.returncode != 0 and not output.exists(), run.stdout
    diagnostic = next((line for line in run.stdout.splitlines() if "error:" in line), "")
    assert diagnostic and error in diagnostic, run.stdout
    print(label, diagnostic.split("Source.lean:")[-1])
    return diagnostic


def check_locations(root):
    record = Path("tests/UnknownRecordField.lean").read_text()
    receipt = json.loads(Path("tests/unknown-record-field-evidence.json").read_text())
    control = compile_case(root, "record", Path("tests/UnknownRecordField.lean"), witness=True)
    for name, digest in receipt["acceptedArtifactSha256"]["noctium"].items():
        assert hashlib.sha256((control / name).read_bytes()).hexdigest() == digest, name

    rejected = replace_once(record, "    c := add(seed, 3)\n",
                            "    c := add(seed, 3),\n    mistyped := 1\n")
    indexed = Path("tests/FixedByteIndexDiagnostic.lean").read_text()
    compile_case(root, "index", Path("tests/FixedByteIndexDiagnostic.lean"))
    excessive = replace_once(indexed, "byteAt(source, 2)", "byteAt(source, 3)")
    for label, text, anchor, error in [
        ("field", rejected, "  let reading :=", "unknown record field 'mistyped'"),
        ("byte", excessive, "  output selected", "byte index must be less than the byte string length 3"),
    ]:
        spans = []
        for variant, content in [("original", text), ("shifted", replace_once(text, anchor, "\n" + anchor))]:
            result = compile_case(root, label + "-" + variant, content, error, witness=label == "field")
            match = re.search(r"Source\.lean:(\d+):(\d+): error:", result)
            assert match, result
            spans.append(tuple(map(int, match.groups())))
            if label == "field":
                key = "rejectedLean" if variant == "original" else "shiftedLean"
                assert hashlib.sha256(content.encode()).hexdigest() == receipt["generatedInputSha256"][key]
                span = receipt["observed"][variant]["noctium"]["span"]
                assert spans[-1] == (span["line"], span["column"])
        assert spans[1] == (spans[0][0] + 1, spans[0][1])
        if label == "byte":
            assert spans[0] == (8, indexed.splitlines()[7].index(", 2)") + 2)


def check_modules(root):
    library = root / "Included.lean"
    library.write_text("""import Noctium.Frontend
open scoped Noctium
noctium_circuit included where
  output value : Native := 7
end
""")
    subprocess.run(["lake", "env", "lean", "--root", str(root),
                    "-o", str(root / "Included.olean"), str(library)], check=True)
    consumer = """import Included
import Noctium.Frontend
open scoped Noctium
noctium_contract SameScope where
  entry inspect uses included where
    return result : Native := value
  end
end
"""
    output = compile_case(root, "same-scope", consumer, library=root)
    plan = json.loads((output / "SameScope.inspect.impact.json").read_text())
    assert plan["circuit"]["outputs"][0]["expression"]["value"] == "7"
    compile_case(root, "missing", consumer.replace("import Included", "import AbsentLanguageInput"),
                 "AbsentLanguageInput", library=root)
    compile_case(root, "cycle", """import Noctium.Frontend
open Noctium
open scoped Noctium
def cycleA : Modules.Definition := {imports := [{viewName := "b", target := `cycleB}]}
def cycleB : Modules.Definition := {imports := [{viewName := "a", target := `cycleA}]}
noctium_module from cycleA
noctium_module from cycleB
def cycleRequest : Modules.Request := {sourceName := `cycleA, arguments := []}
noctium_module_contract Cyclic from cycleRequest
""", "module import cycle")
    diagnostic = Path("tests/modules/ImportedTypeVisibilityDiagnostic.lean").read_text()
    selection = '{sourceName := "Count", localName := "LocalCount"}'
    ambiguous = replace_once(diagnostic, selection, selection + ', {sourceName := "Secret", localName := "LocalCount"}')
    compile_case(root, "ambiguous", ambiguous, "ambiguous local name in Noctium module import view", witness=True)


def main():
    scratch = Path("build/experiments")
    scratch.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=scratch.resolve()) as location:
        root = Path(location)
        check_locations(root)
        check_modules(root)
        compile_case(root, "mismatched-default", """import Noctium.Frontend
open scoped Noctium
noctium_uint_type Amount := UInt 8
noctium_uint_type Count := UInt 8
noctium_circuit badDefault where
  private input : Amount
  output result : Count := default(Amount)
end
""", "nominal UInt values require an explicit cast and must match the target type")
        compile_case(root, "swapped-kinds", Path("tests/NestedGenericForwardingInvalid.lean").read_text(),
                     "specialization kind mismatch for 'U'")
        compile_case(root, "wide-octet", Path("tests/TypedOctetCastInvalid.lean").read_text(),
                     "packBytes element requires an unsigned type within UInt8", witness=True)


if __name__ == "__main__":
    main()
