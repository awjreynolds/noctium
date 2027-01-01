"""Planted compiler faults: what a wrong lowering or a wrong plan would have written."""

import json
from hashlib import sha256


def on(op, change):
    """Change every row of one kind. None drops the row."""

    def plant(rows):
        found = []
        for row in rows:
            row = change(dict(row)) if row["op"] == op else row
            found += [row] if row is not None else []
        return found

    return plant


def swap(left, right):
    return lambda row: {**row, left: row[right], right: row[left]}


def private_check_lost(rows):
    """Forget the range check of each private input."""
    private = {row["output"] for row in rows if row["op"] == "private_input"}
    return [row for row in rows if not (row["op"] == "constrain_bits" and row["val"] in private)]


def boolean_input_ignored(rows):
    """Compute as if each Bool input were true. Its own rows and the public statement keep it."""
    given = {row["output"] for row in rows if row["op"] in ("private_input", "public_input")}
    checked = given & {row["val"] for row in rows if row["op"] == "constrain_to_boolean"}

    def fixed(value):
        if isinstance(value, list):
            return [fixed(item) for item in value]
        return "0x01" if isinstance(value, str) and value in checked else value

    untouched = ("private_input", "public_input", "constrain_to_boolean", "impact")
    return [
        row if row["op"] in untouched else {key: fixed(value) for key, value in row.items()}
        for row in rows
    ]


def limit_raised(rows):
    """Let each comparison with a constant accept one more value."""
    return on(
        "less_than",
        lambda row: {**row, "b": f"0x{raised(row['b'])}"} if row["b"].startswith("0x") else row,
    )(rows)


def raised(text):
    value = int.from_bytes(bytes.fromhex(text[2:]), "little") + 1
    return value.to_bytes((value.bit_length() + 7) // 8, "little").hex()


def on_step(names, change):
    """Change plan operations, also behind a guard."""

    def plant(steps):
        found = []
        for step in steps:
            if step["op"] == "guarded" and step["operation"]["op"] in names:
                found.append({**step, "operation": change(dict(step["operation"]))})
            else:
                found.append(change(dict(step)) if step["op"] in names else step)
        return found

    return plant


CIRCUIT = {
    "comparison-swapped": on("less_than", swap("a", "b")),
    "select-swapped": on("cond_select", swap("a", "b")),
    "sum-doubles-left": on("add", lambda row: {**row, "b": row["a"]}),
    "product-is-sum": on("mul", lambda row: {**row, "op": "add"}),
    "negation-lost": on(
        "neg", lambda row: {"op": "copy", "val": row["a"], "output": row["output"]}
    ),
    "assert-lost": on("assert", lambda row: None),
    "equality-lost": on("constrain_eq", lambda row: None),
    "range-one-bit-wide": on("constrain_bits", lambda row: {**row, "bits": row["bits"] + 1}),
    "private-range-lost": private_check_lost,
    "boolean-check-lost": on("constrain_to_boolean", lambda row: None),
    "boolean-input-ignored": boolean_input_ignored,
    "limit-raised": limit_raised,
    "and-is-or": on("and", lambda row: {**row, "op": "or"}),
    "not-lost": on("not", lambda row: {"op": "copy", "val": row["a"], "output": row["output"]}),
    "byte-order-kept": on(
        "reverse", lambda row: {"op": "copy", "val": row["bytes"], "output": row["output"]}
    ),
    "join-swapped": on("concat", lambda row: {**row, "inputs": row["inputs"][::-1]}),
    "byte-index-next": on("nth", lambda row: {**row, "index": max(row["index"] - 1, 0)}),
    "guard-of-instructions-lost": on("impact", lambda row: {**row, "guard": "0x01"}),
    "guard-of-read-lost": on("public_input", lambda row: {**row, "guard": None}),
}


def increment_zero(steps, rows):
    """Replace the increment and its public instruction by addition of zero."""
    if not any(step["op"] == "addImmediate" for step in steps):
        return False
    for step in steps:
        if step["op"] == "addImmediate":
            step["amount"] = {"tag": "uint", "maximum": "4294967295", "value": "0"}
    for row in rows:
        if row["op"] == "impact" and row["inputs"][0] == "0x0e":
            row["inputs"][1] = "0x00"
    return True


def nested_remove_lost(steps, rows):
    """Drop a final two-key removal and the matching index, push, remove and insert."""
    if not steps or steps[-1]["op"] != "mapRemove" or len(steps[-1]["keys"]) != 2:
        return False
    impacts = [i for i, row in enumerate(rows) if row["op"] == "impact"]
    if [rows[i]["inputs"][0] for i in impacts[-4:]] != ["0x71", "0x10", "0x19", "0x92"]:
        return False
    steps.pop()
    for index in reversed(impacts[-4:]):
        rows.pop(index)
    return True


def event_tail(steps, rows, count):
    """Find trailing direct events and their push and log instruction pairs."""
    if len(steps) < count or any(step["op"] != "emitEvent" for step in steps[-count:]):
        return []
    indices = [i for i, row in enumerate(rows) if row["op"] == "impact"][-2 * count :]
    if [rows[i]["inputs"][0] for i in indices] != ["0x10", "0x09"] * count:
        return []
    return indices


def event_field_changed(steps, rows):
    """Replace a ShieldedSpend nullifier with a different 32-byte literal."""
    pair = event_tail(steps, rows, 1)
    if not pair or steps[-1]["tag"] != 0:
        return False
    payload = steps[-1]["payload"]
    if payload["tag"] not in ("bytesLiteral", "bytes32Literal"):
        return False
    value = 1 if payload["values"][0] != 1 else 2
    payload["values"] = [value] + [0] * 31
    rows[pair[0]]["inputs"][-2:] = ["0x00", f"0x{value:02x}"]
    return True


def events_swapped(steps, rows):
    """Move the first push and log after the second, leaving value definitions in place."""
    pairs = event_tail(steps, rows, 2)
    if not pairs or steps[-2] == steps[-1]:
        return False
    first, log, _, last = pairs
    steps[-2], steps[-1] = steps[-1], steps[-2]
    rows[last + 1 : last + 1] = [rows[first], rows[log]]
    del rows[log], rows[first]
    return True


def event_dropped(steps, rows):
    """Remove a final emission and both public instructions."""
    pair = event_tail(steps, rows, 1)
    if not pair:
        return False
    steps.pop()
    del rows[pair[1]], rows[pair[0]]
    return True


EVENTS = {
    "event-field-changed": event_field_changed,
    "events-swapped": events_swapped,
    "event-dropped": event_dropped,
}
LEDGER = {"increment-zero": increment_zero, "nested-remove-lost": nested_remove_lost}
PLAN = {
    "add-is-subtract": on_step(("addImmediate",), lambda step: {**step, "op": "subImmediate"}),
    "write-not-stored": on_step(("push",), lambda step: {**step, "storage": False}),
    "insert-depth": on_step(("insert",), lambda step: {**step, "n": 1}),
    "remove-is-emptiness-of-other-slot": on_step(("mapRemove",), lambda step: {**step, "slot": 0}),
    "raise-is-lower": on_step(("counterRaiseTo",), lambda step: {**step, "op": "counterLowerTo"}),
}
TOGETHER = LEDGER | EVENTS


def steps_cut(control):
    """Let the host run one private step."""
    return {**control, "limits": {**control["limits"], "maxSteps": 1}}


def asserts_changed(change):
    """Change every private assert that has a text."""

    def changed(value):
        if isinstance(value, list):
            return [changed(item) for item in value]
        if not isinstance(value, dict):
            return value
        value = {key: changed(item) for key, item in value.items()}
        return change(value) if value.get("tag") == "assert" and "message" in value else value

    return lambda control: {**control, "functions": changed(control["functions"])}


PRIVATE = {
    "private-steps-cut": (steps_cut, "[WitnessLimit]"),
    "private-assert-renamed": (
        asserts_changed(lambda row: {**row, "message": "another rule"}),
        "[WitnessCompletion]",
    ),
    "private-assert-unnamed": (
        asserts_changed(lambda row: {k: v for k, v in row.items() if k != "message"}),
        "[WitnessStopped]",
    ),
}


def source_cause_renamed(call):
    """Record another cause than the one that the source stopped at."""
    return {**call, "sourceReason": "another cause"} if "sourceReason" in call else call


def later_cause_renamed(call):
    """Record another later stop, for a call that has one."""
    return {**call, "laterRefusal": {"reason": "another cause"}} if "laterRefusal" in call else call


CAUSE = {
    "source-cause-renamed": source_cause_renamed,
    "later-cause-renamed": later_cause_renamed,
}


def shows_cause(name, complaint):
    """Return whether the complaint can come from the renamed cause."""
    if "[Witness" not in complaint and "[Wallet" not in complaint:
        return True
    return name == "source-cause-renamed" and "[WitnessStopped]" in complaint


FAULTS = [*CIRCUIT, *PLAN, *EVENTS, *PRIVATE, *CAUSE]


def plant(name, artifacts):
    """Write the fault into every file of a compiled contract. Return whether a file changed."""
    if name in PRIVATE:
        return plant_private(PRIVATE[name][0], artifacts)
    if name in CAUSE:
        return plant_cause(CAUSE[name], artifacts.parent / "refused.json")
    metadata = artifacts / "noctium.json"
    record = json.loads(metadata.read_text())
    changed = False
    for contract in record["contracts"]:
        for entry in contract["entrypoints"]:
            circuit, plan = (
                artifacts / entry["nativeCircuitFile"],
                artifacts / entry["nativePlanFile"],
            )
            if name in TOGETHER:
                body, relation = json.loads(plan.read_text()), json.loads(circuit.read_text())
                if not TOGETHER[name](body["operations"], relation["instructions"]):
                    continue
                plan.write_text(json.dumps(body))
                circuit.write_text(json.dumps(relation))
                changed = True
            else:
                path, key, table = (
                    (circuit, "instructions", CIRCUIT)
                    if name in CIRCUIT
                    else (plan, "operations", PLAN)
                )
                content = json.loads(path.read_text())
                rows = table[name](content[key])
                changed |= rows != content[key]
                content[key] = rows
                path.write_text(json.dumps(content))
            entry["nativeCircuitSha256"] = sha256(circuit.read_bytes()).hexdigest()
            entry["nativePlanSha256"] = sha256(plan.read_bytes()).hexdigest()
            rebind(artifacts / f"{contract['name']}.{entry['name']}.witness.control.json", circuit)
    metadata.write_text(json.dumps(record))
    return changed


def plant_private(change, artifacts):
    """Write the fault into the private steps alone. Return whether a file changed."""
    touched = False
    for control in artifacts.glob("*.witness.control.json"):
        content = json.loads(control.read_text())
        planted = change(content)
        touched |= planted != content
        control.write_text(json.dumps(planted))
    return touched


def plant_cause(change, recording):
    """Write another cause into the recorded refused calls. Return whether the file changed."""
    content = json.loads(recording.read_text())
    planted = [change(call) for call in content]
    recording.write_text(json.dumps(planted))
    return planted != content


def rebind(control, circuit):
    """The control file repeats the circuit, as the compiler would have written it."""
    if not control.exists():
        return
    content = json.loads(control.read_text())
    binding = json.loads(content["binding"])
    binding["nativeRelation"] = json.loads(circuit.read_text())
    content["binding"] = json.dumps(binding)
    control.write_text(json.dumps(content))
