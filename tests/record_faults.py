"""Change every entry of a good record, one at a time, and find what its check still accepts.

In a test of a checker:

    from record_faults import refuse_every_change
    refuse_every_change(self, record, check, free={("removed", ("note",)), ("changed", ("note",))})

`check(record)` returns False or raises for a bad record. A record is JSON data or a text of lines.
`free` names each change that the check accepts on purpose. Each name in it must still be accepted.
"""
import copy

REFUSALS = (ArithmeticError, AssertionError, AttributeError, LookupError, OSError, SystemExit, TypeError,
            ValueError)
OTHER = "an entry that nobody knows"


def places(value, place=()):
    """Return the path of every entry of nested dicts and lists."""
    items = value.items() if isinstance(value, dict) else enumerate(value) if isinstance(value, list) else ()
    for key, child in items:
        yield (*place, key)
        yield from places(child, (*place, key))


def another(value):
    """Return a value of the same type that differs, or an empty one for a dict or a list."""
    if isinstance(value, bool):
        return not value
    if isinstance(value, int | float):
        return value + 1
    if isinstance(value, str):
        return value + "x"
    return type(value)() if value else {OTHER: OTHER}


def stranger(value):
    """Return an entry of the same form that no list holds yet."""
    if isinstance(value, dict):
        return {key: another(child) if isinstance(child, str) else copy.deepcopy(child)
                for key, child in value.items()}
    return another(value)


def edited(record, place, kind):
    """Return a copy of the record with one change, or None when the change does not apply."""
    changed = copy.deepcopy(record)
    holder = changed
    for key in place[:-1]:
        holder = holder[key]
    key = place[-1]
    if kind == "removed":
        del holder[key]
    elif kind == "changed":
        holder[key] = another(holder[key])
    elif kind == "doubled" and isinstance(holder, list):
        holder.insert(key, copy.deepcopy(holder[key]))
    elif kind == "unknown" and isinstance(holder, dict):
        holder[f"{key} {OTHER}"] = copy.deepcopy(holder[key])
    elif kind == "unknown":
        holder.insert(key, stranger(holder[key]))
    else:
        return None
    return changed


def changes(record):
    """Return each change as its kind, its place and the changed record. A text counts by lines."""
    lines = record.splitlines(keepends=True) if isinstance(record, str) else None
    whole = record if lines is None else lines
    for place in list(places(whole)):
        for kind in ("removed", "doubled", "unknown", "changed"):
            changed = edited(whole, place, kind) if lines is None else edited_line(lines, place[0], kind)
            if changed is not None and changed != whole:
                yield kind, place, changed if lines is None else "".join(changed)


def edited_line(lines, number, kind):
    line = lines[number]
    end = "\n" if line.endswith("\n") else ""
    new = {"removed": [], "doubled": [line.removesuffix("\n") + "\n", line],
           "unknown": [f"{OTHER}\n", line], "changed": [line.removesuffix("\n") + "x" + end]}[kind]
    return [*lines[:number], *new, *lines[number + 1:]]


def accepts(check, record):
    try:
        return check(record) is not False
    except REFUSALS:
        return False


def accepted_changes(record, check):
    """Return the kind and place of each change that the check does not refuse."""
    if not accepts(check, record):
        raise ValueError("the check refuses the good record")
    return {(kind, place) for kind, place, changed in changes(record) if accepts(check, changed)}


def refuse_every_change(case, record, check, free=()):
    """Fail the test for each change that the check accepts and `free` does not name."""
    accepted, free = accepted_changes(record, check), set(free)
    lines = [f"accepted, but not in free: {kind} {place}" for kind, place in sorted(accepted - free, key=str)]
    lines += [f"in free, but refused: {kind} {place}" for kind, place in sorted(free - accepted, key=str)]
    if lines:
        case.fail("\n".join(lines))
