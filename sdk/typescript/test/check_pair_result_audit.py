"""Review the public named-call records offline. No RPC or private journals."""
from itertools import combinations
import json

from replay_pair_results import AUDIT, ROOT, build, require, validate

DOCS = ROOT / "docs/development"
RECORD = DOCS / "sdk-pair-result-audit.json"
PIN = "aac355d32b404fdc79f876f42e5b829c1b505ef46e86abc2d47b18d36fc5de54"
ARCHIVE = "3574cc3dec0772e452a492d4a29fe028deedc9123f0defd931359b6f6409a2aa"
AUDITOR = "ced8553d933d966ebc39331809c665be49b243f17f29b894e3abaac96dcc88dc"


def previous():
    control = build.checked(DOCS / "sdk-pair-results.json",
                            "9062bc71a2f76bbfc909b805e2dd8c88884b7a28f8611efe668de3b81fae429d")
    both = build.checked(DOCS / "sdk-pair-result-recovery.json",
                         "d46c3f3fca04fe5b37edcf22292720b9bde5b4f11a3e4acaec043676d1a3a748")
    return json.loads(control), json.loads(both)


def pairs(record, mode):
    for name in ("node", "browser"):
        row = record[name]
        require(type(row) is dict and set(row) == {"report", "start"}, "unexpected host evidence")
        yield validate(row["report"], name == "browser", row["start"], recovery=mode == "recovery")


def review(raw, pin):
    require(build.sha(raw) == pin, "unreviewed named receipt audit")
    data = json.loads(raw)
    control, earlier = previous()
    require(type(data) is dict and data.keys() == earlier.keys(), "wrong scenarios")
    all_pairs = list(pairs(control, "uninterrupted"))
    for mode, original in earlier.items():
        all_pairs.extend(pairs(original, mode))
        current = data[mode]
        require(type(current) is dict, "wrong audit record")
        # Only the package, auditor and live observations differ from the prior run.
        expected = dict(original, archiveSha256=ARCHIVE, auditorSha256=AUDITOR,
                        node=current["node"], browser=current["browser"])
        require(json.dumps(current, sort_keys=True) == json.dumps(expected, sort_keys=True),
                "changed audit inputs")
        all_pairs.extend(pairs(current, mode))
    require(raw == (json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n").encode(),
            "noncanonical audit record")
    require(len({pair["deployment"]["contractAddress"] for pair in all_pairs}) == 10,
            "reused deployment")
    receipts = [receipt for pair in all_pairs for receipt in pair.values()]
    for left, right in combinations(receipts, 2):
        AUDIT["distinct_receipts"](left, right)
    return {"liveLedgerRun": False, "releaseCredit": False, "recordSha256": pin,
            "auditedCalls": 4, "distinctDeployments": len(all_pairs), "distinctReceipts": len(receipts)}


if __name__ == "__main__":
    print(json.dumps(review(RECORD.read_bytes(), PIN), sort_keys=True))
