import argparse
import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "tests/fixtures/whole-call"
RECORD = ROOT / "docs/development/whole-call-second-evaluator.json"
P = 0xd201000000010000**4 - 0xd201000000010000**2 + 1
NATIVE = "Scalar<BLS12-381>"


class Refusal(ValueError):
    def __init__(self, stage, step, reason):
        self.stage, self.step, self.reason = stage, step, reason
        super().__init__(f"{stage} {step}: {reason}")


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def field(n):
    check(type(n) is int and 0 <= n < P, "noncanonical field")
    return n


def boolean(n):
    check(type(n) is int and n in (0, 1), "nonboolean native")
    return bool(n)


def bound(n, bits):
    check(0 <= bits < 255 and field(n) < 1 << bits, "range check failed")
    return n


def immediate(s):
    check(s.startswith("0x"), "unsupported immediate")
    return field(int.from_bytes(bytes.fromhex(s[2:]), "little"))


def verify_bytes(raw, sha):
    if hashlib.sha256(raw).hexdigest() != sha:
        raise Refusal("artifact", None, "digest mismatch")
    return json.loads(raw)


def stop_bytes():
    parts = {}
    for suffix in ("Front", "Back"):
        source = (ROOT / f"proofs/EitherKeyBytes{suffix}.lean").read_text()
        for n, v in re.findall(r"def part(\d+) : ArtifactBytes.Bytes := \[(.*?)\]", source, re.S):
            check(int(n) not in parts, "duplicate part")
            parts[int(n)] = bytes(int(x.strip()) for x in v.split(","))
    check(sorted(parts) == list(range(len(parts))), "missing part")
    return b"".join(parts[i] for i in range(len(parts)))


def circuit_run(circuit, public, private):
    memory = {}
    inputs = {"public_input": iter(public), "private_input": iter(private)}
    impacts, outputs = [], []
    row = None

    def value(s):
        return memory[s] if s.startswith("%") else immediate(s)

    def write(s, v):
        memory[s] = v

    try:
        check(circuit["version"] == {"major": 4, "minor": 0} and not circuit["inputs"],
              "unsupported circuit signature")
        for row, ins in enumerate(circuit["instructions"], 1):
            op = ins["op"]
            if op in inputs:
                check(ins["type"] == NATIVE, "unsupported input type")
                if ins["guard"] is None or boolean(value(ins["guard"])):
                    try:
                        out = field(next(inputs[op]))
                    except StopIteration:
                        raise ValueError("missing " + op) from None
                else:
                    out = 0
                write(ins["output"], out)
            elif op == "constrain_bits":
                bound(value(ins["val"]), ins["bits"])
            elif op == "constrain_to_boolean":
                boolean(value(ins["val"]))
            elif op == "less_than":
                write(ins["output"], int(bound(value(ins["a"]), ins["bits"]) <
                                         bound(value(ins["b"]), ins["bits"])))
            elif op == "assert":
                check(boolean(value(ins["cond"])), "assertion failed")
            elif op == "test_eq":
                a, b = value(ins["a"]), value(ins["b"])
                check(type(a) is type(b), "equality type mismatch")
                write(ins["output"], int(a == b))
            elif op == "cond_select":
                a, b = value(ins["a"]), value(ins["b"])
                check(type(a) is type(b), "selection type mismatch")
                write(ins["output"], a if boolean(value(ins["bit"])) else b)
            elif op in ("add", "mul"):
                a, b = field(value(ins["a"])), field(value(ins["b"]))
                write(ins["output"], (a + b if op == "add" else a * b) % P)
            elif op == "neg":
                write(ins["output"], -field(value(ins["a"])) % P)
            elif op == "not":
                write(ins["output"], int(not boolean(value(ins["a"]))))
            elif op == "persistent_hash":
                check(ins["alignment"] == [{"tag": "atom", "value": {"tag": "bytes", "length": 32}}],
                      "unsupported hash alignment")
                high, low = (value(s) for s in ins["inputs"])
                raw = bound(low, 248).to_bytes(31, "little") + bound(high, 8).to_bytes(1, "little")
                write(ins["output"], hashlib.sha256(raw).digest())
            elif op == "bytes_into_natives":
                raw = value(ins["bytes"])
                check(type(raw) is bytes and len(raw) == 32 and len(ins["outputs"]) == 2,
                      "unsupported bytes packing")
                for name, n in zip(ins["outputs"], [int.from_bytes(raw[:31], "little"), raw[31]]):
                    write(name, n)
            elif op == "load_constant":
                check(ins["type"] == "Bool" and len(ins["encoding"]) == 1, "unsupported constant")
                write(ins["output"], boolean(value(ins["encoding"][0])))
            elif op in ("and", "or"):
                vals = [value(s) for s in ins["inputs"]]
                check(vals and all(type(v) is bool for v in vals), "expected Bool operands")
                write(ins["output"], all(vals) if op == "and" else any(vals))
            elif op == "encode":
                val = value(ins["input"])
                check(type(val) is bool and len(ins["outputs"]) == 1, "unsupported encode")
                write(ins["outputs"][0], int(val))
            elif op == "impact":
                active = boolean(value(ins["guard"]))
                impacts.append({"row": row, "active": active,
                                "words": [field(value(v)) for v in ins["inputs"]] if active else None})
            elif op == "output":
                outputs = [field(value(s)) for s in ins["vals"]]
                check(circuit["outputs"] == [NATIVE] * len(outputs), "output type mismatch")
            else:
                raise ValueError("unknown operation: " + op)
        for kind, values in inputs.items():
            check(next(values, None) is None, "unused " + kind)
    except (KeyError, ValueError, TypeError, OverflowError) as exc:
        raise Refusal("circuit", row, str(exc)) from None
    return impacts, outputs


@dataclass(frozen=True)
class Cell:
    alignment: int
    number: int

    def __post_init__(self):
        check(type(self.number) is int and 0 <= self.number, "invalid cell number")
        check((self.alignment == P-2 and self.number < P) or
              (1 <= self.alignment <= 32 and self.number < 1 << (8*self.alignment)),
              "cell alignment or range mismatch")

    def words(self):
        if self.alignment == 32:
            return [1, 32, self.number >> 248, self.number & ((1 << 248)-1)]
        return [1, self.alignment, self.number]


@dataclass(frozen=True)
class Map:
    alignment: int
    entries: dict


def bits_cell(n):
    return Cell(1, int(n))


def decode_aligned(words, i):
    check(i+3 <= len(words) and words[i] == 1, "invalid alignment segment count")
    width = words[i+1]
    if width == 32:
        check(i+4 <= len(words), "truncated bytes32")
        check(0 <= words[i+2] < 256 and 0 <= words[i+3] < 1 << 248, "bad bytes32 limbs")
        return Cell(32, (words[i+2] << 248) + words[i+3]), i+4
    return Cell(width, words[i+2]), i+3


def decode_step(words):
    check(words, "empty ledger step")
    opcode, i = words[0], 1
    if opcode == 0x30:
        op = ("dup",)
    elif opcode in (0x50, 0x51, 0x70, 0x71):
        keys = []
        for _ in range((opcode & 15)+1):
            key, i = decode_aligned(words, i)
            keys.append(key)
        op = ("index", opcode >= 0x70, keys)
    elif opcode == 0x0c:
        value, i = decode_aligned(words, i)
        op = ("popeq", value)
    elif opcode in (0x10, 0x11):
        check(i < len(words) and words[i] == 1, "push requires cell")
        value, i = decode_aligned(words, i+1)
        op = ("push", opcode == 0x11, value)
    elif opcode in (0x91, 0x92):
        op = ("insert", opcode & 15)
    elif opcode == 0x18:
        op = ("member",)
    elif opcode == 0x0e:
        check(i < len(words), "missing add immediate")
        op, i = ("addImmediate", words[i]), i+1
    else:
        raise ValueError("word is no supported ledger step")
    check(i == len(words), "unused ledger words")
    return op


def lookup(container, key):
    if isinstance(container, tuple):
        check(key.alignment == 1 and 0 <= key.number < len(container), "invalid array slot")
        return container[key.number]
    check(isinstance(container, Map), "index requires array or map")
    check(key.alignment == container.alignment, "map key type mismatch")
    return container.entries.get(key)


def replacement(container, key, val):
    if isinstance(container, tuple):
        check(key.alignment == 1 and 0 <= key.number < len(container), "invalid array slot")
        out = list(container)
        out[key.number] = val
        return tuple(out)
    check(isinstance(container, Map), "insert requires array or map")
    check(key.alignment == container.alignment, "map key type mismatch")
    return Map(container.alignment, {**container.entries, key: val})


def ledger_run(impacts, state):
    stack = [(False, "context"), (False, "effects"), (True, state)]
    step = None

    def pop():
        check(len(stack) > 2, "ledger stack underflow")
        return stack.pop()

    try:
        for step, impact in enumerate(impacts, 1):
            if not impact["active"]:
                continue
            instruction = decode_step(impact["words"])
            kind, *args = instruction
            if kind == "dup":
                check(len(stack) > 2, "dup underflow")
                stack.append(stack[-1])
            elif kind == "index":
                push_path, keys = args
                strong, current = pop()
                for key in keys:
                    if push_path:
                        stack.extend([(strong, current), (False, key)])
                    current = lookup(current, key)
                stack.append((strong, current))
            elif kind == "popeq":
                _, actual = pop()
                check(actual == args[0], "ledger read mismatch")
            elif kind == "push":
                stack.append(tuple(args))
            elif kind == "member":
                _, key = pop()
                _, container = pop()
                check(isinstance(container, Map) and isinstance(key, Cell), "member requires map/key")
                check(container.alignment == key.alignment, "map key type mismatch")
                stack.append((True, bits_cell(key in container.entries)))
            elif kind == "addImmediate":
                _, val = pop()
                check(isinstance(val, Cell), "add requires cell")
                result = val.number + args[0]
                check(result < 1 << 64, "arithmetic overflow")
                stack.append((True, Cell(8, result)))
            elif kind == "insert":
                strong, val = pop()
                for _ in range(args[0]):
                    _, key = pop()
                    container_strength, container = pop()
                    val = replacement(container, key, val)
                    strong = strong and container_strength
                stack.append((strong, val))
        check(len(stack) == 3, "final stack length mismatch")
        check(stack[-1][0], "weak state returned")
        return stack[-1][1]
    except (ValueError, TypeError, AttributeError) as exc:
        raise Refusal("ledger", step, str(exc)) from None


def width(typ):
    if typ == "Native":
        return P-2
    if typ == "Bytes<32>":
        return 32
    if typ == "Bool":
        return 1
    match = re.fullmatch(r"UIntRange<(\d+)>", typ)
    check(match is not None, "unknown type")
    return (int(match[1])-1).bit_length() // 8


def typed_value(typ, val):
    w = width(typ)
    return Cell(w, int.from_bytes(bytes.fromhex(val), "little") if w == 32 else int(val))


def state_from(plan, raw):
    if plan is None:
        return tuple(typed_value("Bytes<32>" if i < 2 else "Bool", v) for i,v in enumerate(raw))
    out = []
    for descriptor, value in zip(plan["state"], raw):
        kind = descriptor["kind"]
        if "cell" in kind:
            out.append(typed_value(kind["cell"], value))
        elif "tree" in kind:
            out.append(Cell(8, value))
        elif "map" in kind:
            key, val = kind["map"]
            out.append(Map(width(key), {typed_value(key, k): typed_value(val, v) for k,v in value.items()}))
        else:
            raise ValueError("unsupported state kind")
    check(len(out) == len(raw) == len(plan["state"]), "state length mismatch")
    return tuple(out)


def cell_out(c):
    if c.alignment == 32:
        return c.number.to_bytes(32, "little").hex()
    return c.number


def state_out(s):
    return [{str(cell_out(k)): cell_out(v) for k,v in x.entries.items()} if isinstance(x,Map)
            else cell_out(x) for x in s]


def expr(e, ctx):
    tag = e["tag"]
    if tag == "reference":
        return ctx[e["name"]]
    if tag in ("constant", "uint", "bool"):
        return int(e["value"])
    if tag == "cast":
        return expr(e["value"], ctx)
    if tag == "let":
        return expr(e["body"], {**ctx, e["name"]: expr(e["value"], ctx)})
    if tag == "persistentHash32":
        digest = hashlib.sha256(expr(e["value"], ctx).to_bytes(32, "little")).digest()
        return int.from_bytes(digest, "little")
    if tag == "bytesField":
        value = expr(e["value"], ctx)
        return value >> 248 if e["index"] == 0 else value & ((1 << 248) - 1)
    if tag == "select":
        return expr(e["yes"] if expr(e["condition"], ctx) else e["no"], ctx)
    left, right = expr(e["left"], ctx), expr(e["right"], ctx)
    if tag == "eq":
        return int(left == right)
    if tag == "ult":
        return int(left < right)
    if tag in ("boolAnd", "boolOr", "boolXor"):
        return {"boolAnd": left & right, "boolOr": left | right, "boolXor": left ^ right}[tag]
    if tag == "uadd":
        return left + right
    if tag == "usub":
        return left - right
    raise ValueError("unknown plan expression " + tag)


def plan_bindings(plan, case):
    ctx = {item["name"]: int.from_bytes(bytes.fromhex(case["inputs"][item["name"]]), "little")
           if item["type"] == "Bytes<32>" else case["inputs"][item["name"]]
           for item in plan["circuit"]["inputs"]}
    public = iter(case["public"])
    for read in plan["reads"]:
        if "guard" in read and not expr(read["guard"], ctx):
            value = 0
        elif read["type"] == "Bytes<32>":
            high, low = next(public), next(public)
            value = (high << 248) + low
        else:
            value = next(public)
        ctx[read["name"]] = value
    check(next(public, None) is None, "unused plan public input")
    return ctx


def plan_cell(alignment, value):
    w = P-2 if alignment == "field" else 32 if alignment == "bytes32" else 1 if alignment == "bit" else int(alignment.split(":")[1])
    return Cell(w, value)


def plan_words(plan, case):
    ctx = plan_bindings(plan, case)
    out = []
    for original in plan["operations"]:
        active = original["op"] != "guarded" or bool(expr(original["guard"], ctx))
        operation = original if original["op"] != "guarded" else original["operation"]
        if not active:
            out.append((False, None))
            continue
        kind = operation["op"]
        if kind == "dup":
            words = [0x30]
        elif kind in ("index", "indexPath"):
            keys = [Cell(1, operation["slot"])]
            if "key" in operation:
                key = operation["key"]
                keys.append(plan_cell(key["alignment"], expr(key["expression"], ctx)))
            check(not operation.get("keys"), "unsupported additional index keys")
            words = [(0x70 if operation["pushPath"] else 0x50) + len(keys)-1]
            for key in keys:
                words += key.words()
        elif kind in ("popeq", "push"):
            val = plan_cell(operation["alignment"], expr(operation["expression"], ctx))
            words = ([0x0c] if kind == "popeq" else [0x10+int(operation["storage"]), 1]) + val.words()
        elif kind == "member":
            words = [0x18]
        elif kind == "insert":
            words = [0x90+operation["n"]]
        elif kind == "addImmediate":
            words = [0x0e, operation["amount"]]
        else:
            raise ValueError("unknown plan op " + kind)
        out.append((True,words))
    return out


def load_operation(name, hashes, stop_plan=None):
    if name == "EitherKey.stop":
        record = json.loads(RECORD.read_text())
        return (verify_bytes(stop_bytes(), record["stopCircuitSha256"]),
                None if stop_plan is None else verify_bytes(stop_plan, record["stopPlanSha256"]))
    circuit = verify_bytes((FIXTURES / (name+".zkir")).read_bytes(), hashes[name+".zkir"])
    plan = verify_bytes((FIXTURES / (name+".impact.json")).read_bytes(), hashes[name+".impact.json"])
    return circuit, plan


def assess(case, hashes, stop_plan=None):
    circuit, plan = load_operation(case["operation"], hashes, stop_plan)
    try:
        impacts, outputs = circuit_run(circuit, case["public"], case["private"])
    except Refusal as why:
        return {"accepted": False, "stage": why.stage, "step": why.step, "reason": why.reason}
    comparison = None
    if plan is not None:
        expected = plan_words(plan, case)
        actual = [(x["active"], x["words"]) for x in impacts]
        comparison = expected == actual
    try:
        result = ledger_run(impacts, state_from(plan, case["stateBefore"]))
    except Refusal as why:
        return {"accepted": False, "stage": why.stage, "step": why.step,
                "reason": why.reason, "planMatches": comparison, "impacts": impacts}
    return {"accepted": True, "stateAfter": state_out(result), "outputs": outputs,
            "planMatches": comparison, "impacts": impacts}


def report(stop_plan=None):
    record = json.loads(RECORD.read_text())
    return [dict(operation=case["operation"], case=case["case"],
                 found=assess(case, record["fixtureSha256"], stop_plan))
            for case in record["casesExpectedBeforeRun"]]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--stop-plan", type=Path)
    args = parser.parse_args()
    print(json.dumps(report(args.stop_plan.read_bytes() if args.stop_plan else None), indent=2))
