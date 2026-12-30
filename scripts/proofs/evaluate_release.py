#!/usr/bin/env python3
"""Independent, finite evaluation of the unproved TwoCodeRelease artifacts."""
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "tests/fixtures/two-code-release"
CIRCUIT = "TwoCodeRelease.approve.zkir"
PLAN = "TwoCodeRelease.approve.impact.json"
CIRCUIT_SHA = "846727d8bd91d9b7001d09ac8e0ce1b911a5060ae98a03faca55165fdb7499e1"
PLAN_SHA = "793767d30da905ba4ed598687f17567dee062ac5dbd295a46a643a495f2c9efc"
CONTRACT_SHA = "5bdba030a76d68ef74760c6ef75aa5bd9c0dc7783dac44ea54d2c5e43b7b5e4f"
BASE_COMMIT = "77191826a673a860c8ebd38560d1d2a208fd5bb4"
DISCLAIMER = "This contract is not proved and no claim about it is accepted."
MODULUS = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
CODES = {"A": bytes([3])*32, "B": bytes([2])*32, "wrong": bytes([9])*32}
FINGERPRINTS = tuple(hashlib.sha256(CODES[c]).digest() for c in ("A", "B"))
# Table transcribed from header before inspecting the circuit or plan.
EXPECTED = {
    (False, False): [(False, (True, False)), (False, (False, True)),
                     ("unknown code", (False, False))],
    (True, False): [("already approved", (True, False)), (True, (True, True)),
                    ("unknown code", (True, False))],
    (False, True): [(True, (True, True)), ("already approved", (False, True)),
                    ("unknown code", (False, True))],
    (True, True): [("already approved", (True, True)), ("already approved", (True, True)),
                   ("unknown code", (True, True))],
}


class Refusal(ValueError):
    def __init__(self, row, reason):
        super().__init__(f"row {row}: {reason}")
        self.row, self.reason = row, reason


def need(ok, what):
    if not ok:
        raise ValueError(what)


def unique(pairs):
    d = {}
    for k, v in pairs:
        need(k not in d, f"duplicate field {k}")
        d[k] = v
    return d


def decode(data, size, digest):
    need(len(data) == size and hashlib.sha256(data).hexdigest() == digest,
         "artifact digest/size mismatch")
    return json.loads(data, object_pairs_hook=unique)


def artifacts():
    return (decode((FIXTURES/CIRCUIT).read_bytes(), 16173, CIRCUIT_SHA),
            decode((FIXTURES/PLAN).read_bytes(), 9350, PLAN_SHA))


def native(value):
    need(type(value) is int and 0 <= value < MODULUS, "invalid native scalar")
    return value


def bit(value):
    need(type(value) in (int, bool) and value in (0, 1), "not a bit")
    return bool(value)


def fab(data):
    """Ledger bytes32: high one-byte then low 31-byte native (FAB order)."""
    need(type(data) is bytes and len(data) == 32, "invalid bytes32")
    return [data[-1], int.from_bytes(data[:-1], "little")]


def inputs_for(code, state):
    need(len(code) == 32, "expected 32 private bytes")
    inputs = {f"%input_code_byte_{i}": n for i, n in enumerate(code)}
    for name, data in zip(("expectedA", "expectedB"), state[:2]):
        for i, n in enumerate(fab(data)):
            inputs[f"%input__noctium_bytes_{name}_{i}"] = n
    inputs["%input_earlierA"], inputs["%input_earlierB"] = map(int, state[2:])
    return inputs


def evaluate(circuit, inputs):
    """Run 18 operations of this exact ZKIR subset; preserve row numbers."""
    need(circuit["version"] == {"minor": 0, "major": 4}
         and circuit["inputs"] == [] and circuit["outputs"] == ["Scalar<BLS12-381>"],
         "unexpected circuit interface")
    memory, read, words = {}, set(), []
    answer = None

    def value(x):
        if isinstance(x, str) and x.startswith("0x"):
            return native(int.from_bytes(bytes.fromhex(x[2:]), "little"))
        need(x in memory, f"missing variable {x}")
        return memory[x]

    def set_value(key, val):
        need(key not in memory, f"duplicate output {key}")
        memory[key] = val

    for row, ins in enumerate(circuit["instructions"]):
        op = ins["op"]
        try:
            if op in ("private_input", "public_input"):
                key = ins["output"]
                need(ins["guard"] is None and ins["type"] == "Scalar<BLS12-381>",
                     "unsupported input type or guard")
                need(key in inputs, f"missing input {key}")
                read.add(key)
                set_value(key, native(inputs[key]))
            elif op == "constrain_bits":
                need(native(value(ins["val"])) < 1 << ins["bits"], "range check")
            elif op == "constrain_to_boolean":
                bit(value(ins["val"]))
            elif op in ("mul", "add"):
                a, b = native(value(ins["a"])), native(value(ins["b"]))
                set_value(ins["output"], (a*b if op == "mul" else a+b) % MODULUS)
            elif op == "persistent_hash":
                need(ins["alignment"] == [{"value": {"tag": "bytes", "length": 32}, "tag": "atom"}],
                     "unsupported hash alignment")
                high, low = [native(value(n)) for n in ins["inputs"]]
                need(high < 256 and low < 1 << 248, "hash alignment")
                data = low.to_bytes(31, "little") + high.to_bytes(1, "little")
                set_value(ins["output"], hashlib.sha256(data).digest())
            elif op == "bytes_into_natives":
                data = value(ins["bytes"])
                need(type(data) is bytes and len(data) == 32 and len(ins["outputs"]) == 2,
                     "unsupported native encoding")
                for target, limb in zip(ins["outputs"], reversed(fab(data))):
                    set_value(target, limb)
            elif op == "test_eq":
                set_value(ins["output"], int(value(ins["a"]) == value(ins["b"])))
            elif op == "cond_select":
                set_value(ins["output"], value(ins["a"] if bit(value(ins["bit"])) else ins["b"]))
            elif op == "load_constant":
                need(ins["type"] == "Bool" and len(ins["encoding"]) == 1, "unsupported constant")
                set_value(ins["output"], bit(value(ins["encoding"][0])))
            elif op in ("and", "or"):
                vals = [value(n) for n in ins["inputs"]]
                need(vals and all(type(v) is bool for v in vals), "Boolean gate needs Bool")
                set_value(ins["output"], all(vals) if op == "and" else any(vals))
            elif op == "not":
                set_value(ins["output"], int(not bit(value(ins["a"]))))
            elif op == "encode":
                need(len(ins["outputs"]) == 1, "unsupported encoding")
                set_value(ins["outputs"][0], int(bit(value(ins["input"]))))
            elif op == "assert":
                if not bit(value(ins["cond"])):
                    raise Refusal(row, {150: "unknown code", 163: "already approved"}.get(row, "assertion"))
            elif op == "impact":
                need(bit(value(ins["guard"])), "guarded-off impact outside release subset")
                words.append([row, [native(value(v)) for v in ins["inputs"]]])
            elif op == "output":
                need(answer is None and len(ins["vals"]) == 1, "unexpected output count")
                answer = bit(value(ins["vals"][0]))
            else:
                raise ValueError(f"unknown operation {op}")
        except Refusal:
            raise
        except (ValueError, TypeError, KeyError) as error:
            raise Refusal(row, str(error)) from error
    need(set(inputs) == read, "unused input")
    need(answer is not None, "missing output")
    return answer, words


def cell_words(value, length):
    """Alignment singleton Bytes(length), then value."""
    if length == 32:
        return [1, 32] + fab(value)
    need(length == 1 and type(value) in (int, bool) and 0 <= value < 256, "invalid byte cell")
    return [1, 1, int(value)]


def decode_cell(words):
    need(len(words) >= 3 and words[0] == 1, "invalid alignment")
    if words[1] == 32:
        need(len(words) == 4 and 0 <= words[2] < 256 and 0 <= words[3] < 1<<248,
             "invalid bytes32 limbs")
        return words[3].to_bytes(31, "little") + words[2].to_bytes(1, "little")
    need(words[1] == 1 and len(words) == 3 and 0 <= words[2] < 256, "invalid byte cell")
    return words[2]


def ledger(words, state):
    # Context and effects are unused by these opcodes. Top of stack is last.
    stack = [("context", False), ("effects", False), (tuple(state), True)]
    steps = []
    for row, w in words:
        try:
            need(w and stack, "empty instruction/stack")
            op = w[0]
            if op == 0x30:
                need(len(w) == 1, "dup shape")
                stack.append(stack[-1])
            elif op == 0x50:
                index = decode_cell(w[1:])
                container, strong = stack.pop()
                need(type(index) is int and isinstance(container, tuple) and 0 <= index < len(container),
                     "array index")
                stack.append((container[index], strong))
            elif op == 0x0C:
                expected = decode_cell(w[1:])
                actual, _ = stack.pop()
                need(type(actual) is type(expected) and actual == expected
                     or type(actual) is bool and type(expected) is int and actual == expected,
                     "ledger read mismatch")
            elif op in (0x10, 0x11):
                need(w[1] == 1, "not a pushed state cell")
                stack.append((decode_cell(w[2:]), op == 0x11))
            elif op == 0x91:
                need(len(w) == 1 and len(stack) >= 3, "insert shape")
                val, strong = stack.pop()
                slot, _ = stack.pop()
                container, original_strong = stack.pop()
                need(type(slot) is int and isinstance(container, tuple) and 0 <= slot < len(container),
                     "insert index")
                updated = list(container)
                updated[slot] = val
                stack.append((tuple(updated), strong and original_strong))
                steps.append({"row": row, "slot": slot, "value": val})
            else:
                raise ValueError(f"unknown ledger opcode {op}")
        except (ValueError, IndexError, TypeError) as error:
            raise Refusal(row, str(error)) from error
    need(len(stack) == 3 and stack[-1][1], "final state wrong stack length or weak")
    need(stack[:2] == [("context", False), ("effects", False)], "context/effects changed")
    return stack[-1][0], steps


def expr(e, env):
    tag = e["tag"]
    if tag == "reference":
        need(e["name"] in env, "plan missing reference")
        return env[e["name"]]
    if tag == "bool":
        return bit(e["value"])
    if tag == "constant":
        return int(e["value"])
    if tag == "persistentHash32":
        return hashlib.sha256(expr(e["value"], env)).digest()
    if tag == "bytesField":
        return fab(expr(e["value"], env))[e["index"]]
    if tag == "cast":
        need(e["type"] == "Native", "unsupported cast")
        return int(bit(expr(e["value"], env)))
    if tag == "select":
        return expr(e["yes"] if bit(expr(e["condition"], env)) else e["no"], env)
    if tag == "eq":
        return expr(e["left"], env) == expr(e["right"], env)
    if tag in ("boolOr", "boolAnd", "boolXor"):
        a, b = (bit(expr(e[k], env)) for k in ("left", "right"))
        return {"boolOr": a or b, "boolAnd": a and b, "boolXor": a != b}[tag]
    raise ValueError(f"unknown plan expression {tag}")


def plan_run(plan, state, code):
    need(plan["contractName"] == "TwoCodeRelease" and plan["entrypoint"] == "approve",
         "incorrect plan identity")
    env = dict(zip(("expectedA", "expectedB", "earlierA", "earlierB"), state))
    env["code"] = code
    for i, guard in enumerate(plan["guards"]):
        if not bit(expr(guard, env)):
            return ("unknown code", "already approved")[i], []
    words = []
    for op in plan["operations"]:
        kind = op["op"]
        if kind == "dup":
            w = [0x30]
        elif kind == "index":
            need(op["pushPath"] is False, "unsupported index path")
            w = [0x50] + cell_words(op["slot"], 1)
        elif kind == "popeq":
            w = [0x0c] + cell_words(expr(op["expression"], env),
                                   {"bytes32": 32, "bytes:1": 1}[op["alignment"]])
        elif kind == "push":
            w = [0x10 + int(op["storage"]), 1] + cell_words(expr(op["expression"], env),
                                                           {"bytes:1": 1}[op["alignment"]])
        elif kind == "insert":
            need(op["n"] == 1, "unsupported insert count")
            w = [0x91]
        else:
            raise ValueError(f"unknown plan operation {kind}")
        words.append(w)
    need(len(plan["returns"]) == 1 and plan["returns"][0]["name"] == "released",
         "unexpected plan result")
    return bit(expr(plan["returns"][0]["expression"], env)), words


def constructor_allowed(plan, fingerprints):
    env = dict(zip(("codeHashA", "codeHashB"), fingerprints))
    actions = plan["constructor"]["actions"]
    need(len(actions) == 1 and actions[0]["effect"]["op"] == "require", "constructor guard")
    return bit(expr(actions[0]["effect"]["condition"], env))


def call(circuit, plan, state, code):
    plan_answer, plan_words = plan_run(plan, state, code)
    try:
        answer, words = evaluate(circuit, inputs_for(code, state))
    except Refusal as e:
        need(e.row in (150, 163) and plan_answer == e.reason, f"plan/circuit disagreement: {e}")
        return {"answer": e.reason, "after": state, "row": e.row, "words": [], "writes": []}
    need(answer == plan_answer, "plan/circuit answer differs")
    need([w for _, w in words] == plan_words, "plan/circuit ledger words differ")
    after, writes = ledger(words, state)
    need(after[:2] == state[:2], "fingerprints changed")
    need(answer == all(map(bit, after[2:])), "answer bit differs from state")
    return {"answer": answer, "after": after, "row": 194, "words": words, "writes": writes}


def compare(circuit, plan):
    cases, transitions = [], {}
    for flags, expected in EXPECTED.items():
        for (name, code), (expected_answer, expected_after) in zip(CODES.items(), expected):
            state = FINGERPRINTS + flags
            result = call(circuit, plan, state, code)
            after = tuple(map(bit, result["after"][2:]))
            need(type(result["answer"]) is type(expected_answer) and result["answer"] == expected_answer
                 and after == expected_after, f"table mismatch: {flags} {name}")
            transitions[flags, name] = after
            cases.append({"before": flags, "code": name, "expectedAnswer": expected_answer,
                          "expectedAfter": expected_after, "observedAnswer": result["answer"],
                          "observedAfter": after, "row": result["row"],
                          "writes": result["writes"], "publishedWords": result["words"]})
    return cases, transitions


def orders(transitions):
    """Explore every order, including refused calls (unchanged state)."""
    released, counts = [], []
    for n in range(0, 7):
        count = 0
        for order in itertools.product(CODES, repeat=n):
            state = (False, False)
            for code in order:
                state = transitions[state, code]
            if all(state):
                need("A" in order and "B" in order, "one code released")
                released.append(list(order))
                count += 1
        counts.append({"length": n, "orders": 3**n, "released": count})
    return counts, released


def report():
    circuit, plan = artifacts()
    cases, transitions = compare(circuit, plan)
    counts, released = orders(transitions)
    a, b = [cases[i] for i in (0, 1)]
    public_diff = []
    for (ra, wa), (rb, wb) in zip(a["publishedWords"], b["publishedWords"]):
        need(ra == rb, "different impact row order")
        if wa != wb:
            public_diff.append({"row": ra, "A": wa, "B": wb})
    equal = (FINGERPRINTS[0], FINGERPRINTS[0], False, False)
    bypass = call(circuit, plan, equal, CODES["A"])
    need(bypass["answer"] is True and all(bypass["after"][2:]), "equal case unexpected")
    need(constructor_allowed(plan, FINGERPRINTS) and not constructor_allowed(plan, equal[:2]),
         "constructor check differs")
    return {"notice": DISCLAIMER, "baseCommit": BASE_COMMIT, "contractSha256": CONTRACT_SHA,
            "source": {
                "zkirCommit": "57039d9cb4648424f563197b07be89dd198df704",
                "ledgerCommit": "e95ea686c5c586be7607af360b24f8e296cf6114",
                "zkir/src/ir_vm.rs": {
                    "input": "449-487", "constrain": "340-364,497-500",
                    "encode/add/mul": "374-398", "not": "409-412",
                    "and": "323-338,413-416", "or": "417-420",
                    "select": "432-437", "assert/test_eq": "438-448",
                    "persistent_hash": "584-618", "impact": "619-650",
                    "bytes_into_natives": "756-775", "constant/output": "857-883"},
                "zkir/src/ir_instructions/encode.rs": "36-51 (low-first native limbs)",
                "onchain-vm/src/ops.rs": "104-109,531-546,556-577 (field words)",
                "onchain-vm/src/vm.rs": {
                    "dupe": "840-846", "index": "232-254,855-875,959-975",
                    "read": "667-680", "push": "697-719",
                    "insert": "977-982,1051-1063,1097-1110"},
                "onchain-vm/src/result_mode.rs": "44-59 (compare full aligned value)",
                "onchain-state/src/state.rs": "401-409 (cell tag)",
                "onchain-runtime/src/context.rs": "923-946,981-986 (stack)",
                "transient-crypto/src/fab.rs": "377-385,427-435,500-523,542-553 (FAB packing and zero padding)"},
            "limitations": ["Finite sequence exploration only; three chosen public codes.",
                            "Row evaluation, not constraint synthesis or a proof.",
                            "No gas, timing, cache/cost or finality model; one contract.",
                            "Binding input and communications commitment not included.",
                            "Constructor plan guard evaluated; no installation or maintenance-authority check."],
            "circuitSha256": CIRCUIT_SHA, "planSha256": PLAN_SHA,
            "publicTestCodes": {name: code.hex() for name, code in CODES.items()},
            "fingerprints": {name: d.hex() for name, d in zip(("A", "B"), FINGERPRINTS)},
            "fingerprintsUnchangedInAllAcceptedCalls": True,
            "cases": cases, "orderCounts": counts, "totalOrders": sum(n["orders"] for n in counts),
            "releasedOrderCount": len(released), "allReleasedOrders": released,
            "publicDifferenceFromFreshState": public_diff,
            "publicMeaning": "Both codes can approve from a fresh state; public writes at rows 181 and 188 differ. Other states do not permit both distinct codes to approve. The header says progress is public. No proof/privacy claim.",
            "equalFingerprints": {"constructorPlanRefuses": True,
                                  "artificialBypassAnswer": bypass["answer"],
                                  "artificialBypassAfter": list(bypass["after"][2:]),
                                  "row": bypass["row"], "writes": bypass["writes"]}}


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
