import copy
import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PLAN = ROOT / "tests/fixtures/stop-plan/EitherKey.stop.impact.json"
RECORD = ROOT / "docs/development/either-key-second-plan.json"
PLAN_SHA = json.loads(RECORD.read_text())["planSha256"]
CIRCUIT_SHA = "7a2d931e9de573c64bdc3362810933fc3baa8334b49feab2a2e64163624e96d2"
CODES = (bytes(range(32)), bytes(range(32, 64)))


class Refused(ValueError):
    pass


def require(ok, why):
    if not ok:
        raise Refused(why)


def decode_plan(raw):
    require(len(raw) == 3978 and hashlib.sha256(raw).hexdigest() == PLAN_SHA,
            "plan digest mismatch")
    return json.loads(raw)


def read_circuit(root=ROOT):
    parts = {}
    for suffix in ("Front", "Back"):
        source = (root / "proofs" / ("EitherKeyBytes" + suffix + ".lean")).read_text()
        for n, values in re.findall(r"def part(\d+) : ArtifactBytes.Bytes := \[(.*?)\]", source, re.S):
            require(int(n) not in parts, "duplicate circuit part")
            parts[int(n)] = bytes(int(item.strip()) for item in values.split(","))
    require(sorted(parts) == list(range(len(parts))), "missing circuit part")
    raw = b"".join(parts[i] for i in range(len(parts)))
    require(len(raw) == 13698 and hashlib.sha256(raw).hexdigest() == CIRCUIT_SHA,
            "circuit digest mismatch")
    return json.loads(raw)


@dataclass(frozen=True)
class Cell:
    width: int
    atom: bytes

    def __post_init__(self):
        require(0 < self.width <= 32 and len(self.atom) <= self.width and
                self.atom == self.atom.rstrip(b"\0"), "noncanonical cell")

    def fields(self):
        chunks = [int.from_bytes(self.atom[i:i+31], "little")
                  for i in range(0, len(self.atom), 31)]
        return [1, self.width] + [0] * ((self.width + 30)//31 - len(chunks)) + chunks[::-1]

    def integer(self):
        return int.from_bytes(self.atom, "little")

    def record(self):
        return {"kind": "cell", "alignment": f"bytes:{self.width}",
                "normalizedAtomHex": self.atom.hex(),
                "fieldRepr": self.fields()}


def cell(width, value):
    if isinstance(value, int):
        require(0 <= value < 1 << (8 * width), "cell integer out of range")
        value = value.to_bytes(width, "little")
    require(type(value) is bytes and len(value) == width, "byte width mismatch")
    return Cell(width, value.rstrip(b"\0"))


@dataclass(frozen=True)
class StackItem:
    strong: bool
    value: object

    def record(self):
        value = self.value
        if isinstance(value, Cell):
            value = value.record()
        elif isinstance(value, tuple):
            value = {"kind": "array", "cells": [v.record() for v in value]}
        return {"strength": "strong" if self.strong else "weak", "value": value}


def state(stopped=False):
    return tuple(cell(32, hashlib.sha256(code).digest()) for code in CODES) + (
        cell(1, int(stopped)),)


def start_stack(values):
    context = {"kind": "array", "entries": [
        {"cell": "synthetic contract address"}, {"map": {}},
        {"cell": "synthetic tblock"}, {"cell": "synthetic tblock_err"},
        {"cell": "synthetic parent block hash"}, {"map": {}}, {"null": True},
        {"cell": "synthetic last block time"}]}
    effects = {"kind": "array", "entries": [{"map": {}} for _ in range(9)]}
    return [StackItem(False, context), StackItem(False, effects), StackItem(True, values)]


def expression(expr, bindings):
    tag = expr["tag"]
    if tag == "reference":
        require(expr["name"] in bindings, "unbound expression")
        return bindings[expr["name"]]
    if tag == "constant":
        return int(expr["value"])
    if tag == "bool":
        require(type(expr["value"]) is bool, "invalid bool")
        return int(expr["value"])
    if tag == "cast":
        require(expr["type"] == "Native", "unsupported cast")
        return expression(expr["value"], bindings)
    if tag == "select":
        choice = expression(expr["condition"], bindings)
        require(choice in (0, 1), "nonboolean selection")
        return expression(expr["yes"] if choice else expr["no"], bindings)
    raise Refused("unknown expression: " + tag)


def aligned(op, bindings):
    alignment = op["alignment"]
    require(alignment == "bytes32" or re.fullmatch(r"bytes:[1-9][0-9]*", alignment),
            "unsupported alignment")
    width = 32 if alignment == "bytes32" else int(alignment.split(":")[1])
    require(1 <= width <= 32, "unsupported alignment width")
    return cell(width, expression(op["expression"], bindings))


def read_name(op):
    expr = op["expression"]
    if expr["tag"] == "cast":
        expr = expr["value"]
    require(expr["tag"] == "reference", "read is not a reference")
    return expr["name"]


def read_operands(name, plan):
    declarations = [d for d in plan["reads"] if d["name"] == name]
    require(len(declarations) == 1, "ambiguous read declaration")
    declaration = declarations[0]
    if declaration["type"] == "Bytes<32>":
        projections = declaration["projections"]
        require(len(projections) == 2 and [p["type"] for p in projections] ==
                ["UIntRange<256>", f"UIntRange<{1 << 248}>"], "invalid byte projections")
        return ["%input_" + p["name"] for p in projections]
    require(declaration["type"] == "Bool", "unsupported read type")
    return ["%input_" + name]


def execute(plan, initial, bindings):
    stack = start_stack(initial)
    initial_stack = copy.deepcopy(stack)
    operations = plan["operations"]
    steps, reads = [], []
    read_bindings = {}

    def pop():
        require(len(stack) > 2, "plan attempted to consume context/effects")
        return stack.pop()

    for i, op in enumerate(operations, 1):
        kind = op["op"]
        symbolic = []
        if kind == "dup":
            require(len(stack) > 2, "dup missing state")
            stack.append(stack[-1])
            words = [0x30]
        elif kind == "index":
            item = pop()
            require(op["pushPath"] is False, "unsupported pushPath")
            require(isinstance(item.value, tuple), "index requires array")
            slot = op["slot"]
            require(type(slot) is int and 0 <= slot < len(item.value), "index slot out of bounds")
            stack.append(StackItem(item.strong, item.value[slot]))
            words = [0x50] + cell(1, slot).fields()
        elif kind == "popeq":
            item = pop()
            expected = aligned(op, bindings)
            name = read_name(op)
            require(isinstance(item.value, Cell), f"popeq requires cell: {name}")
            require(expected == item.value, f"read mismatch: {name}")
            reads.append({"name": name, "value": item.value.record()})
            words = [0x0c] + expected.fields()
            operands = read_operands(name, plan)
            require(len(operands) == len(words[3:]), "read field count mismatch")
            for operand, word in zip(operands, words[3:]):
                require(operand not in read_bindings, "duplicate read binding")
                read_bindings[operand] = word
            symbolic = words[:3] + operands
        elif kind == "push":
            require("storage" in op, "missing storage mark")
            require(type(op["storage"]) is bool, "invalid storage mark")
            value = aligned(op, bindings)
            stack.append(StackItem(op["storage"], value))
            words = [0x10 + int(op["storage"]), 1] + value.fields()
        elif kind == "insert":
            require(op["n"] == 1, "unsupported insert count")
            value, key, container = pop(), pop(), pop()
            require(isinstance(container.value, tuple) and isinstance(key.value, Cell),
                    "insert requires array and cell key")
            slot = key.value.integer()
            require(0 <= slot < len(container.value), "insert slot out of bounds")
            replacement = list(container.value)
            replacement[slot] = value.value
            stack.append(StackItem(value.strong and container.strong, tuple(replacement)))
            words = [0x90 | op["n"]]
        else:
            raise Refused("unknown step: " + kind)
        steps.append({"step": i, "op": kind, "words": words,
                      "symbolicWords": symbolic or words, "stackDepth": len(stack)})
    require(len(stack) == 3, "final stack wrong length")
    require(stack[-1].strong, "weak state returned")
    require(stack[:2] == initial_stack[:2], "context or effects changed")
    require(isinstance(stack[-1].value, tuple), "final state is not array")
    return {"initialStack": [x.record() for x in initial_stack],
            "finalStack": [x.record() for x in stack],
            "stateBefore": [x.record() for x in initial],
            "stateAfter": [x.record() for x in stack[-1].value],
            "reads": reads, "readBindings": read_bindings, "steps": steps}


def immediate(text):
    require(text.startswith("0x") and len(text) > 2, "unsupported immediate")
    return int.from_bytes(bytes.fromhex(text[2:]), "little")


def compare_impact(result, circuit):
    rows = circuit["instructions"]
    names = set()
    constants = {}
    actual = []
    for number, row in enumerate(rows, 1):
        if row["op"] == "public_input":
            require(row["output"] not in names, "duplicate public read name")
            names.add(row["output"])
        if row["op"] == "cond_select" and all(row[key].startswith("0x") for key in ("bit", "a", "b")):
            selector = immediate(row["bit"])
            require(selector in (0, 1), "nonboolean circuit constant selector")
            constants[row["output"]] = immediate(row["a"] if selector else row["b"])
        if row["op"] == "impact":
            require(row["guard"] == "0x01", "nonconstant true impact guard")
            words = []
            for operand in row["inputs"]:
                if operand.startswith("0x"):
                    words.append(immediate(operand))
                elif operand in constants:
                    words.append(constants[operand])
                else:
                    require(operand in names, "impact input is not a declared public read")
                    words.append(operand)
            actual.append((number, words))
    steps = result["steps"]
    require(len(steps) == len(actual), "impact step count mismatch")
    for step, (number, words) in zip(steps, actual):
        require(step["symbolicWords"] == words, f"impact words mismatch at step {step['step']}")
        resolved = [result["readBindings"][w] if isinstance(w, str) else w for w in words]
        require(step["words"] == resolved, f"resolved impact words mismatch at step {step['step']}")
        step["circuitRow"] = number
        step["circuitWords"] = words
        step["resolvedCircuitWords"] = resolved
    return result


def run_decoded(plan, circuit, initial, bindings):
    require(len(plan["operations"]) == sum(r["op"] == "impact" for r in circuit["instructions"]),
            "impact step count mismatch")
    return compare_impact(execute(plan, initial, bindings), circuit)


def run(raw, circuit, initial=None, expected_stopped=False):
    if initial is None:
        initial = state()
    bindings = {"a": hashlib.sha256(CODES[0]).digest(), "b": hashlib.sha256(CODES[1]).digest(),
                "already": int(expected_stopped)}
    plan = decode_plan(raw)
    return run_decoded(plan, circuit, initial, bindings)


def report():
    return run(PLAN.read_bytes(), read_circuit())


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
