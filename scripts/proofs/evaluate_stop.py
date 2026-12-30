import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "docs/development/either-key-third-evaluator.json"
DIGEST = json.loads(RECORD.read_text())["circuitSha256"]
BLS_PARAMETER = 0xd201000000010000
MODULUS = BLS_PARAMETER**4 - BLS_PARAMETER**2 + 1
NATIVE = "Scalar<BLS12-381>"
ALIGNMENT = [{"value": {"tag": "bytes", "length": 32}, "tag": "atom"}]
OPS = set("private_input public_input constrain_bits constrain_to_boolean not assert mul add persistent_hash bytes_into_natives test_eq cond_select load_constant or encode impact output".split())


class Refused(Exception):
    pass


def require(condition, reason):
    if not condition:
        raise Refused(reason)


def circuit_bytes(root=ROOT):
    parts = {}
    for suffix in ("Front", "Back"):
        text = (root / "proofs" / f"EitherKeyBytes{suffix}.lean").read_text()
        for index, values in re.findall(
            r"def part(\d+) : ArtifactBytes.Bytes := \[(.*?)\]", text, re.S
        ):
            index = int(index)
            require(index not in parts, "duplicate part")
            parts[index] = bytes(int(x.strip()) for x in values.split(","))
    require(sorted(parts) == list(range(len(parts))), "missing part")
    return b"".join(parts[i] for i in range(len(parts)))


def decode_circuit(raw):
    require(len(raw) == 13698 and hashlib.sha256(raw).hexdigest() == DIGEST,
            "circuit digest mismatch")
    circuit = json.loads(raw)
    require(circuit["version"] == {"major": 4, "minor": 0}, "wrong version")
    require(circuit["inputs"] == [], "unexpected raw inputs")
    require(circuit["outputs"] == [NATIVE], "unexpected output signature")
    require(len(circuit["instructions"]) == 165, "wrong row count")
    return circuit


def native(x):
    require(type(x) is int and 0 <= x < MODULUS, "invalid native field element")
    return x


def bit(x):
    require(type(x) is int and x in (0, 1), "expected native boolean")
    return bool(x)


def limbs(raw):
    return [int.from_bytes(raw[i:i+31], "little") for i in range(0, len(raw), 31)]


def fingerprint(code):
    digest = hashlib.sha256(bytes(code)).digest()
    low, high = limbs(digest)
    return high, low


def fixture(a, b, stopped=0):
    ah, al = fingerprint(a)
    bh, bl = fingerprint(b)
    public = [ah, al, bh, bl, stopped]
    instructions = [
        [0x30], [0x50, 1, 1, 0], [0x0c, 1, 32, ah, al],
        [0x30], [0x50, 1, 1, 1], [0x0c, 1, 32, bh, bl],
        [0x30], [0x50, 1, 1, 2], [0x0c, 1, 1, stopped],
        [0x10, 1, 1, 1, 2], [0x11, 1, 1, 1, 1], [0x91],
    ]
    return public, [x for row in instructions for x in row]


def evaluate(raw, private, public, transcript):
    try:
        circuit = decode_circuit(raw)
    except Refused as exc:
        return {"accepted": False, "row": None, "reason": str(exc)}
    return evaluate_rows(circuit, private, public, transcript)


def evaluate_rows(circuit, private, public, transcript):
    memory = {}
    cursors = {"private_input": 0, "public_input": 0}
    sources = {"private_input": private, "public_input": public}
    impact_rows, pis, skips, output = [], [], [], []
    impact_cursor = 0
    row_number = None

    def operand(name):
        if name.startswith("%"):
            require(name in memory, "unknown variable")
            return memory[name]
        require(name.startswith(("0x", "-0x")), "invalid operand")
        negative = name.startswith("-")
        value = native(int.from_bytes(bytes.fromhex(name[3 if negative else 2:]), "little"))
        return (-value) % MODULUS if negative else value

    def store(name, value):
        memory[name] = value

    def write_many(names, values):
        require(len(names) == len(values), "wrong output arity")
        for name, value in zip(names, values):
            store(name, value)

    try:
        for row_number, row in enumerate(circuit["instructions"], 1):
            op = row["op"]
            require(op in OPS, "unknown operation: " + op)
            if op in sources:
                require(row["type"] == NATIVE, "unsupported input type")
                if row["guard"] is not None and not bit(operand(row["guard"])):
                    value = 0
                else:
                    cursor = cursors[op]
                    require(cursor < len(sources[op]), "missing " + op)
                    value = native(sources[op][cursor])
                    cursors[op] += 1
                store(row["output"], value)
            elif op == "constrain_bits":
                value, width = native(operand(row["val"])), row["bits"]
                require(0 <= width < 255 and value < 1 << width, "bit range failed")
            elif op == "constrain_to_boolean":
                bit(operand(row["val"]))
            elif op == "not":
                store(row["output"], int(not bit(operand(row["a"]))))
            elif op == "assert":
                require(bit(operand(row["cond"])), "assertion failed")
            elif op in ("add", "mul"):
                a, b = native(operand(row["a"])), native(operand(row["b"]))
                store(row["output"], (a + b if op == "add" else a * b) % MODULUS)
            elif op == "persistent_hash":
                require(row["alignment"] == ALIGNMENT and len(row["inputs"]) == 2,
                        "unsupported hash alignment")
                high, low = (native(operand(x)) for x in row["inputs"])
                require(high < 256 and low < 1 << 248, "invalid FAB byte limbs")
                data = low.to_bytes(31, "little") + high.to_bytes(1, "little")
                store(row["output"], hashlib.sha256(data).digest())
            elif op == "bytes_into_natives":
                data = operand(row["bytes"])
                require(type(data) is bytes, "expected bytes")
                write_many(row["outputs"], limbs(data))
            elif op == "test_eq":
                a, b = operand(row["a"]), operand(row["b"])
                require(type(a) is type(b), "equality type mismatch")
                store(row["output"], int(a == b))
            elif op == "cond_select":
                a, b = operand(row["a"]), operand(row["b"])
                require(type(a) is type(b), "selection type mismatch")
                store(row["output"], a if bit(operand(row["bit"])) else b)
            elif op == "load_constant":
                require(row["type"] == "Bool" and len(row["encoding"]) == 1,
                        "unsupported constant type")
                store(row["output"], bit(operand(row["encoding"][0])))
            elif op == "or":
                values = [operand(x) for x in row["inputs"]]
                require(values and all(type(x) is bool for x in values), "expected Bool inputs")
                store(row["output"], any(values))
            elif op == "encode":
                value = operand(row["input"])
                require(type(value) is bool, "unsupported encode type")
                write_many(row["outputs"], [int(value)])
            elif op == "impact":
                if bit(operand(row["guard"])):
                    values = [native(operand(x)) for x in row["inputs"]]
                    require(transcript[impact_cursor:impact_cursor+len(values)] == values,
                            "public transcript mismatch")
                    impact_cursor += len(values)
                    skips.append(None)
                    impact_rows.append(values)
                else:
                    values = [0] * len(row["inputs"])
                    skips.append(len(values))
                pis.extend(values)
            elif op == "output":
                require(len(row["vals"]) == 1 and circuit["outputs"] == [NATIVE],
                        "output signature mismatch")
                output = [native(operand(x)) for x in row["vals"]]
        require(all(cursors[k] == len(sources[k]) for k in cursors), "unused input")
        require(impact_cursor == len(transcript), "unused transcript")
    except Refused as exc:
        return {"accepted": False, "row": row_number, "reason": str(exc)}
    return {"accepted": True, "row": None, "publicReads": list(public),
            "impactRows": impact_rows, "publicImpactInputs": pis, "piSkips": skips,
            "output": output}


def cases():
    a, b, wrong = bytes(range(32)), bytes(range(32, 64)), bytes(range(64, 96))
    public, transcript = fixture(a, b)
    stopped_public, stopped_transcript = fixture(a, b, 1)
    equal_public, equal_transcript = fixture(a, a)
    oversized = list(a)
    oversized[0] = 256
    oversized[1] = 0
    return {
        "codeA": (list(a), public, transcript),
        "codeB": (list(b), public, transcript),
        "wrong": (list(wrong), public, transcript),
        "stoppedA": (list(a), stopped_public, stopped_transcript),
        "stoppedB": (list(b), stopped_public, stopped_transcript),
        "equalFingerprints": (list(a), equal_public, equal_transcript),
        "equalWrong": (list(b), equal_public, equal_transcript),
        "missingInput": (list(a[:-1]), public, transcript),
        "oversizedByte": (oversized, public, transcript),
    }


def report():
    raw = circuit_bytes()
    result = {name: evaluate(raw, *args) for name, args in cases().items()}
    result["changedByte"] = evaluate(raw[:-1] + b" ", *cases()["codeA"])
    circuit = decode_circuit(raw)
    circuit["instructions"][0]["op"] = "unknown"
    result["unknownOperation"] = evaluate_rows(circuit, *cases()["codeA"])
    return result


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
