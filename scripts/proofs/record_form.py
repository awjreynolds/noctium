"""Read a record of a run and refuse every other form than the expected one.

A form is a dict with exactly these keys, an Each, a Least, a pattern for a whole text, the type
bool, or a number or None that must be equal. A boolean is no number.
"""
from dataclasses import dataclass
import json
import re

DIGEST, COMMIT = "[0-9a-f]{64}", "[0-9a-f]{40}"


@dataclass(frozen=True)
class Least:
    """A whole number that is not below a limit."""

    limit: int


@dataclass(frozen=True)
class Each:
    """A dict of entries, each with a key of one pattern and a value of one form."""

    key: str
    form: object


def once(pairs):
    repeated = sorted({key for key, _ in pairs if [name for name, _ in pairs].count(key) > 1})
    if repeated:
        raise SystemExit(f"the record gives {repeated[0]} twice")
    return dict(pairs)


def read(path):
    """Read JSON and refuse an object that gives one key twice."""
    return json.loads(path.read_text(), object_pairs_hook=once)


def misfit(value, form, place):
    """Say where a value leaves its form, or return None."""
    if isinstance(form, dict | Each):
        if not isinstance(value, dict):
            return f"{place} is no object"
        return misfit_entries(value, form, place)
    if form is bool:
        return None if isinstance(value, bool) else f"{place} is no boolean"
    if isinstance(form, Least):
        fits = type(value) is int and value >= form.limit
        return None if fits else f"{place} is no whole number from {form.limit}"
    if isinstance(form, str):
        fits = isinstance(value, str) and re.fullmatch(form, value)
        return None if fits else f"{place} has another text"
    return None if type(value) is type(form) and value == form else f"{place} is not {form}"


def misfit_entries(value, form, place):
    if isinstance(form, Each):
        if other := sorted(key for key in value if not re.fullmatch(form.key, key)):
            return f"{place} has another entry: {other[0]}"
        form = dict.fromkeys(value, form.form)
    if missing := sorted(form.keys() - value.keys()):
        return f"{place}.{missing[0]} is missing"
    if other := sorted(value.keys() - form.keys()):
        return f"{place} has another entry: {other[0]}"
    found = (misfit(value[key], item, f"{place}.{key}") for key, item in form.items())
    return next(filter(None, found), None)


def fit(value, form, place):
    """Refuse a value that leaves its form."""
    if reason := misfit(value, form, place):
        raise SystemExit(reason)
