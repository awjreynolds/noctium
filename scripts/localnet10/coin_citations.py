import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from compiler_identity import compiler_digest
from localnet10.coin_readiness import COIN_ROWS, RECORD, REQUIRED_ROWS, SOURCE, OPERATION_CONTRACT, check_reuse, unique

HISTORY = RECORD.replace("-v2.json", ".json")
INPUTS = "build/experiments/evidence-refresh/R9c.current/inputs.json"


def verified(record, current, compiler):
    if current.get("compiler") != compiler or not check_reuse(record, current):
        raise ValueError("coin execution inputs differ from the reviewed build")
    applied = {(call["contract"], call["operation"]) for call in record["calls"] if call["result"] == "applied"}
    if not all((OPERATION_CONTRACT[op], op) in applied for names in COIN_ROWS.values() for op in names):
        raise ValueError("coin feature lacks an applied call")


def citations(text, collection, field, expected):
    data = json.loads(text, object_pairs_hook=unique)
    found = set()
    for row in data[collection]:
        names = row[field]
        references = [name for name in names if name in (HISTORY, RECORD)]
        if not references:
            continue
        if len(references) != 1 or row["id"] in found:
            raise ValueError("ambiguous coin references")
        found.add(row["id"])
        if collection == "features" and SOURCE not in names:
            raise ValueError("missing coin source")
        if references == [HISTORY] and row.get("status") == "accepted":
            raise ValueError("open the row before changing its evidence")
        names[names.index(references[0])] = RECORD
    if found != set(expected):
        raise ValueError("coin citation inventory differs")
    if collection == "rows":
        return json.dumps(data, indent=2, ensure_ascii=False) + "\n"
    updated = text.replace(HISTORY, RECORD)
    if json.loads(updated) != data:
        raise ValueError("unexpected coin reference outside the reviewed rows")
    return updated


def summary():
    return f"Verified {len(COIN_ROWS)} Compact and {len(REQUIRED_ROWS)} native coin citations"


def promote(root):
    record = json.loads((root / RECORD).read_bytes(), object_pairs_hook=unique)
    current = json.loads((root / INPUTS).read_bytes(), object_pairs_hook=unique)
    verified(record, current, compiler_digest(root, "HEAD", SOURCE))
    matrix = root / "docs/compatibility/compact-feature-matrix.json"
    native = root / "docs/compatibility/native-220.json"
    features = citations(matrix.read_text(), "features", "observedEvidence", COIN_ROWS)
    rows = citations(native.read_text(), "rows", "evidence", REQUIRED_ROWS)
    matrix.write_text(features)
    native.write_text(rows)
    print(summary())


if __name__ == "__main__":
    promote(ROOT)
