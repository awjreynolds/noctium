#!/usr/bin/env python3
"""Check the ZKIR overload rows against the pinned native source and the retained relations."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from collections import Counter
from collections.abc import Callable
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MATRIX = Path("docs/compatibility/zkir-feature-matrix.json")
RELATIONS = Path("runtime/tests/fixtures")
CHECKOUT = "git/checkouts/midnight-zkir-*"
HEADER = "input"
NATIVE = "Scalar<BLS12-381>"
HASHES = {"persistent_hash", "keccak256", "sha512"}
IMPLEMENTATION = {"source", "lowering", "validation", "test", "neededBy"}
STATUS_FIELDS = {
    "tested": {"fixture", "test", "theorem"},
    "only-on-zkir-3.2.1": {"fixture", "test", "theorem"},
    "redundant": {"replacement", "note"},
    "deprecated": {"replacement", "note"},
    "missing": {"note", "implementation"},
    "later": {"note"},
}
# Text in the in-circuit arm of each operation that fixes its operands to one type.
FIXED = {
    "Native": "AssignedNative<_>",
    "Bool": "resolve_bit_list(",
    "Bytes": "Vec<AssignedByte<outer::Scalar>>",
    "Accumulator": "AssignedAccumulator<_>",
}
Arms = dict[str, str]


def fail(message: str) -> None:
    raise ValueError(message)


def snake(name: str) -> str:
    return re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "_", name).lower()


def braces(text: str, start: int) -> str:
    """Return the block that opens at the first brace after start."""
    opening = text.index("{", start)
    depth = 0
    for index in range(opening, len(text)):
        depth += {"{": 1, "}": -1}.get(text[index], 0)
        if depth == 0:
            return text[opening + 1 : index]
    fail("unbalanced braces in the pinned source")


def variants(text: str, enum: str) -> list[str]:
    body = re.sub(r"//.*", "", braces(text, text.index(f"pub enum {enum} ")))
    return re.findall(r"^    ([A-Z]\w*)", body, re.M)


class PinnedSource:
    """The admitted overloads that the pinned circuit synthesis defines."""

    def __init__(self, files: dict[str, str]):
        self.files = files
        self.type_names = variants(files["ir_types.rs"], "IrType")
        self.json_types = self._json_types()
        names = variants(files["ir.rs"], "Instruction")
        self.arms = self._instruction_arms(names)

    def _json_types(self) -> dict[str, str]:
        text = self.files["ir_types.rs"]
        found = dict(re.findall(r'IrType::(\w+) => "([^"]+)"\.to_string\(\)', text))
        found["Bytes"] = "Bytes<n>"
        if set(found) != set(self.type_names):
            fail("the pinned type names could not be read")
        return found

    def _instruction_arms(self, names: list[str]) -> Arms:
        text = self.files["ir_vm.rs"]
        body = braces(text, text.index("fn circuit("))
        pattern = re.compile(r"^ {16}(?:\| )?I::(\w+)", re.M)
        starts = [(match.start(), match[1]) for match in pattern.finditer(body)]
        arms = {}
        pending = []
        for index, (start, name) in enumerate(starts):
            end = starts[index + 1][0] if index + 1 < len(starts) else len(body)
            pending.append(name)
            if "=>" in body[start:end]:
                arms.update({snake(each): body[start:end] for each in pending})
                pending = []
        # An alternative pattern on one line names its second operation after `|`.
        for first, second in re.findall(r"^ {16}I::(\w+) \{[^}]*\} \| I::(\w+) \{", body, re.M):
            arms[snake(second)] = arms[snake(first)]
        if set(arms) != {snake(name) for name in names}:
            fail("the pinned instructions could not be matched to circuit synthesis")
        return {snake(name): arms[snake(name)] for name in names}

    def helper_arms(self, function: str) -> Arms:
        """Map each type accepted by an in-circuit helper to the code that handles it."""
        for text in self.files.values():
            if (start := text.find(f"pub fn {function}_incircuit(")) >= 0:
                break
        else:
            fail(f"pinned helper {function} is missing")
        signature_end = text.index("Error> {", start)
        body = braces(text, signature_end)
        pattern = re.compile(r"^ {8}\(?(?:\w+::)?(" + "|".join(self.type_names) + r")\(?\b", re.M)
        starts = [(match.start(), match[1]) for match in pattern.finditer(body)]
        ends = [start for start, _ in starts[1:]] + [len(body)]
        return {name: body[start:end] for (start, name), end in zip(starts, ends, strict=True)}

    def _operand_types(self, operation: str) -> list[str]:
        arm = self.arms[operation]
        helpers = re.findall(r"\b(\w+)_incircuit\(", arm)
        if operation == "ec_mul_generator":
            return re.findall(r"IrType::(\w+) => (?:\{\s*)?CircuitValue::", arm)
        if operation == "concat":
            return re.findall(r"CircuitValue::(\w+)\(\w+\) => bytes\.", arm)
        if operation in {"into_bytes32", "from_bytes32"}:
            arms = self.helper_arms(helpers[0])
            return [name for name, code in arms.items() if "sec1_compress_incircuit" not in code]
        if operation in {"copy", "output"}:
            refused = re.findall(r"if let CircuitValue::(\w+)\(_\) = val \{\s*return Err", arm)
            return [name for name in self.type_names if name not in refused]
        if operation == "accumulate":
            return ["Accumulator"]
        if operation == "inner_proof":
            return ["Native"]
        if operation in {"bytes_into_natives", "bytes32_into_low_high"}:
            return ["Bytes"]
        if operation == "bytes32_from_low_high":
            return ["Native"]
        if helpers and FIXED["Native"] not in arm:
            return list(self.helper_arms(helpers[0]))
        if operation == "cond_select":
            return list(self.helper_arms("select"))
        matches = [name for name, marker in FIXED.items() if marker in arm]
        if len(matches) != 1:
            fail(f"the operand types of {operation} could not be derived")
        return matches

    def _hash_atoms(self) -> list[str]:
        text = self.files["ir_vm.rs"]
        body = braces(text, text.index("Error> {", text.index("fn fab_decode_to_bytes_atom(")))
        arms = re.split(r"^ {8}AlignmentAtom::", body, flags=re.M)[1:]
        accepted = [arm for arm in arms if "Ok(())" in arm]
        return [f"{re.match(r'\w+', arm)[0].lower()} atom" for arm in accepted]

    def overloads(self) -> dict[str, set[str]]:
        """Return the admitted signatures of each operation and of the circuit header."""
        result = {HEADER: set(self.json_types.values())}
        for operation in self.arms:
            if operation in HASHES:
                result[operation] = set(self._hash_atoms())
                continue
            signatures = {self.json_types[name] for name in self._operand_types(operation)}
            if operation in {"public_input", "private_input", "impact"}:
                signatures |= {f"{signature} if guard" for signature in signatures}
            result[operation] = signatures
        return result


def read_source(cargo_home: Path, matrix: dict) -> PinnedSource:
    """Read the pinned checkout after comparing every recorded digest."""
    revision = matrix["target"]["zkirRevision"]
    roots = list(cargo_home.glob(f"{CHECKOUT}/{revision[:7]}"))
    if not roots:
        fail(f"no midnight-zkir checkout of {revision[:7]} in {cargo_home}: run cargo fetch")
    files = {}
    for source in matrix["sources"].values():
        if source.get("revision") != revision or not source["path"].startswith("zkir/src/"):
            continue
        data = (roots[0] / source["path"]).read_bytes()
        if hashlib.sha256(data).hexdigest() != source["sha256"]:
            fail(f"pinned source digest mismatch: {source['path']}")
        files[Path(source["path"]).name] = data.decode()
    present = {path.name for path in (roots[0] / "zkir/src/ir_instructions").glob("*.rs")}
    if unpinned := present - set(files) - {"mod.rs"}:
        fail(f"pinned source files without a recorded digest: {sorted(unpinned)}")
    return PinnedSource(files)


class Relation:
    """Infer the operand types of one compiled relation."""

    FIRST_OPERAND = {
        **dict.fromkeys(
            ("add", "mul", "neg", "inv", "not", "test_eq", "constrain_eq", "cond_select"), "a"
        ),
        **dict.fromkeys(("less_than", "ec_mul"), "a"),
        **dict.fromkeys(("copy", "constrain_bits", "constrain_to_boolean"), "val"),
        **dict.fromkeys(("encode", "to_bytes"), "input"),
        **dict.fromkeys(("slice", "nth", "reverse", "bytes_into_natives"), "bytes"),
        "ec_mul_generator": "scalar",
        "into_coordinates": "point",
        "jubjub_scalar_from_native": "native",
        "assert": "cond",
    }
    RESULTS: dict[str, Callable[[str], str]] = {
        "ec_mul_generator": lambda ty: ty.replace("Scalar", "Point"),
        "into_coordinates": lambda ty: (
            NATIVE if ty == "Point<Jubjub>" else ty.replace("Point", "Base")
        ),
        "from_coordinates": lambda ty: (
            "Point<Jubjub>" if ty == NATIVE else ty.replace("Base", "Point")
        ),
    }
    FIXED_RESULTS = {
        **dict.fromkeys(("and", "or", "xor"), "Bool"),
        "nth": "Byte",
        "hash_to_curve": "Point<Jubjub>",
        "jubjub_scalar_from_native": "Scalar<Jubjub>",
    }
    BYTE_RESULTS = {
        "to_bytes",
        "slice",
        "bytes_from_natives",
        "concat",
        "persistent_hash",
        "keccak256",
        "sha512",
    }
    SAME_TYPE = {"add", "mul", "neg", "inv", "cond_select", "copy", "ec_mul", "reverse"}

    def __init__(self, relation: dict):
        self.types = {entry["name"]: general(entry["type"]) for entry in relation["inputs"]}
        self.found = {(HEADER, ty) for ty in self.types.values()}
        for instruction in relation["instructions"]:
            self._visit(instruction)

    def _type(self, operand: str) -> str:
        return NATIVE if operand.startswith(("0x", "-0x")) else self.types[operand]

    def _operands(self, instruction: dict) -> set[str]:
        operation = instruction["op"]
        if operation in self.FIRST_OPERAND:
            return {self._type(instruction[self.FIRST_OPERAND[operation]])}
        if "type" in instruction:
            guarded = " if guard" if instruction.get("guard") is not None else ""
            return {general(instruction["type"]) + guarded}
        if operation in HASHES:
            return {f"{segment['value']['tag']} atom" for segment in instruction["alignment"]}
        operands = {self._type(each) for each in instruction.get("inputs", instruction.get("vals"))}
        if operation == "impact" and instruction["guard"] != "0x01":
            return {f"{ty} if guard" for ty in operands}
        return operands

    def _result(self, instruction: dict, operands: set[str]) -> str:
        operation = instruction["op"]
        if "type" in instruction:
            return general(instruction["type"])
        if operation in self.BYTE_RESULTS:
            return "Bytes<n>"
        if operation in self.FIXED_RESULTS:
            return self.FIXED_RESULTS[operation]
        if operation in self.SAME_TYPE:
            return min(operands)
        return self.RESULTS.get(operation, lambda _: NATIVE)(min(operands, default=NATIVE))

    def _visit(self, instruction: dict) -> None:
        operands = self._operands(instruction)
        self.found |= {(instruction["op"], signature) for signature in operands}
        outputs = [instruction["output"]] if "output" in instruction else []
        outputs += instruction.get("outputs", [])
        for output in outputs:
            self.types[output] = self._result(instruction, operands)


def general(ty: str) -> str:
    return re.sub(r"Bytes<\d+>", "Bytes<n>", ty)


def compiled_relations(root: Path, revision: str) -> dict[str, set[tuple[str, str]]]:
    """Scan the relations that the compiler emitted for the pinned profile."""
    result = {}
    for path in sorted((root / RELATIONS).rglob("*.zkir")):
        plan = path.with_suffix(".impact.json")
        if not plan.exists():
            continue
        profile = json.loads(plan.read_text()).get("targetProfile", {})
        if profile.get("nativeSource", {}).get("revision") != revision:
            continue
        relation = json.loads(path.read_text())
        result[path.relative_to(root).as_posix()] = Relation(relation).found
    return result


def rows(matrix: dict) -> dict[str, dict[str, dict]]:
    """Index the recorded rows by operation and signature."""
    result = {}
    for entry in matrix["entries"]:
        operation = entry.get("jsonOpcode", HEADER)
        for row in entry["overloads"]:
            indexed = result.setdefault(operation, {})
            if row["signature"] in indexed:
                fail(f"duplicate overload row: {operation} {row['signature']}")
            indexed[row["signature"]] = row
    return result


def check_coverage(recorded: dict[str, dict], derived: dict[str, set[str]]) -> None:
    for operation in sorted(recorded.keys() | derived.keys()):
        expected = derived.get(operation, set())
        present = set(recorded.get(operation, {}))
        if missing := expected - present:
            fail(f"{operation} has no row for {sorted(missing)}")
        if extra := present - expected:
            fail(f"{operation} has rows that the pinned source does not admit: {sorted(extra)}")


def check_test(root: Path, label: str, row: dict) -> None:
    path, _, function = row["test"].partition("::")
    text = (root / path).read_text() if (root / path).is_file() else ""
    declared = re.search(rf"#\[test\]\s+((?:#\[[^\n]*\]\s+)*)fn {re.escape(function)}\(", text)
    if not function or not declared:
        fail(f"{label} names a test that does not exist: {row['test']}")
    if "ignore" in declared[1]:
        fail(f"{label} names an ignored test: {row['test']}")
    own = re.findall(rf'#\[path = "({re.escape(Path(path).stem)}/[^"]+)"\]\s+mod \w+;', text)
    texts = [text, *((root / path).parent.joinpath(name).read_text() for name in own)]
    if not any(row["fixture"].removeprefix("runtime/tests/") in text for text in texts):
        fail(f"{label} names a test that does not load {row['fixture']}")


def theorem_names(root: Path) -> set[str]:
    names = set()
    for directory in ("Noctium", "proofs"):
        for path in (root / directory).rglob("*.lean"):
            text = path.read_text()
            theorems = re.findall(r"^theorem (\S+)", text, re.M)
            for space in re.findall(r"^namespace (\S+)", text, re.M):
                names |= {f"{space}.{name}" for name in theorems}
    return names


def check_row(label: str, row: dict, operations: set[str], theorems: set[str]) -> None:
    status = row["status"]
    if status not in STATUS_FIELDS:
        fail(f"{label} has an unknown status: {status}")
    if set(row) != {"signature", "status", "proof"} | STATUS_FIELDS[status]:
        fail(f"{label} has the wrong fields for status {status}")
    if unknown := set(row.get("replacement", [])) - operations:
        fail(f"{label} names an unknown replacement: {sorted(unknown)}")
    if status == "missing" and set(row["implementation"]) != IMPLEMENTATION:
        fail(f"{label} has an incomplete implementation note")
    if row.get("theorem") is not None and row["theorem"] not in theorems:
        fail(f"{label} names a theorem that does not exist: {row['theorem']}")


def fixture_overloads(
    root: Path, label: str, row: dict, relations: dict[str, set[tuple[str, str]]]
) -> set[tuple[str, str]]:
    """Read the overloads of a row's fixture, which must have the profile that its status claims."""
    if row["status"] == "tested":
        return relations.get(row["fixture"], set())
    if row["fixture"] in relations:
        fail(f"{label} awaits a new test but {row['fixture']} already has the pinned profile")
    return Relation(json.loads((root / row["fixture"]).read_text())).found


def check_emission(
    root: Path, recorded: dict[str, dict], relations: dict[str, set[tuple[str, str]]]
) -> None:
    emitted = set().union(*relations.values()) if relations else set()
    for operation, indexed in recorded.items():
        for signature, row in indexed.items():
            label = f"{operation} {signature}"
            if row["status"] in {"tested", "only-on-zkir-3.2.1"}:
                if (operation, signature) not in fixture_overloads(root, label, row, relations):
                    fail(f"{label} does not occur in {row['fixture']}")
                check_test(root, label, row)
            elif (operation, signature) in emitted:
                fail(f"{label} is recorded as {row['status']} but the compiler emits it")


def check(root: Path, cargo_home: Path) -> Counter:
    matrix = json.loads((root / MATRIX).read_text())
    source = read_source(cargo_home, matrix)
    recorded = rows(matrix)
    check_coverage(recorded, source.overloads())
    lifecycles = {
        entry["jsonOpcode"]: entry["lifecycle"]["status"]
        for entry in matrix["entries"]
        if "jsonOpcode" in entry
    }
    theorems = theorem_names(root)
    counts = Counter()
    for operation, indexed in recorded.items():
        for signature, row in indexed.items():
            check_row(f"{operation} {signature}", row, set(source.arms), theorems)
            if (row["status"] == "deprecated") and lifecycles.get(operation) != "deprecated":
                fail(f"{operation} {signature} is recorded as deprecated but the operation is not")
            counts[row["status"]] += 1
            counts["with theorem"] += row.get("theorem") is not None
            counts["with proof"] += row["proof"] is not None
    revision = matrix["target"]["zkirRevision"]
    check_emission(root, recorded, compiled_relations(root, revision))
    return counts


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cargo-home",
        type=Path,
        default=Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")),
        help="Cargo home that holds the pinned midnight-zkir checkout",
    )
    args = parser.parse_args()
    try:
        counts = check(ROOT, args.cargo_home)
    except (OSError, ValueError) as error:
        sys.exit(f"{parser.prog}: {error}")
    total = sum(counts[status] for status in STATUS_FIELDS)
    summary = ", ".join(f"{counts[status]} {status}" for status in STATUS_FIELDS)
    evidence = f"{counts['with theorem']} with a theorem, {counts['with proof']} with a proof"
    print(f"ZKIR overloads: {total} rows, {summary}, {evidence}")


if __name__ == "__main__":
    main()
