from code_rules.hits import Hit
from code_rules.withdrawn_rows import HOST_BASE, HOST_SPLITS, MERGED_BASE


TABLE = "docs/compatibility/native-220-replay.json"
STALE_STATE = "stale, needs a new receipt"
STALE_REASON = "no current result is bound to this source revision; replay and review the row"


def reviewed_replays(rows, revision, previous):
    if revision == previous or not revision:
        return set()
    return {row["id"] for row in rows if row["status"] == "accepted"
            and row["result"].get("revision") == revision
            and row["result"].get("acceptance", {}).get("commit") == revision}


def open_replays(rows, replay, previous):
    """Return the open rows that a later revision replayed and that name why they stay open."""
    if replay.get("revision") in (None, previous):
        return set()
    return {row["id"] for row in rows if row["status"] == "needs evidence"
            and replay["rows"].get(row["id"], {}).get("steps", 0) > 0
            and {"needs", "blockedBy", "awaitsReader"} & replay["rows"][row["id"]].keys()}


def mask_approved_replay_withdrawals(base, baseline, current, manifest, reviewed=(), still_open=()):
    found = []
    masked = dict(current)
    accepted = {manifest["baseRevision"], *manifest["acceptedBaseRevisions"]}
    if base not in accepted:
        return masked, found
    if base == HOST_BASE:
        for key in HOST_SPLITS:
            old = baseline.get(key)
            if key in reviewed and key != "C-ARTIFACT-HOST":
                if key != "C-STDLIB-SHIELDEDBURNADDRESS" and current.get(key, {}).get("history") != old:
                    found.append(Hit("relabelled-record", TABLE, 1, f"{key}: changed host replay history"))
                continue
            if key in still_open and old and (key == "C-STDLIB-SHIELDEDBURNADDRESS"
                                              or current[key].get("history") == old):
                masked[key] = old
                continue
            state = "paused" if key == "C-ARTIFACT-HOST" else "needs replay"
            expected = {"state": state, "steps": 0, "receipts": {}, "history": old}
            if key == "C-STDLIB-SHIELDEDBURNADDRESS" and old:
                expected = {**old, "blockedBy": ["C-STDLIB-CONTRACTADDRESS"]}
            if old and current.get(key) == expected:
                masked[key] = old
            else:
                found.append(Hit("relabelled-record", TABLE, 1, f"{key}: changed host replay history"))
    for key, entry in manifest["rows"].items():
        if base == HOST_BASE and key in HOST_SPLITS:
            continue
        row_base = entry.get("baseRevision")
        if (row_base or base == MERGED_BASE) and base != row_base:
            continue
        old, row = baseline.get(key), current.get(key)
        if old is None or row is None:
            found.append(Hit("relabelled-record", TABLE, 1,
                             f"{key}: withdrawal names a missing replay row"))
            continue
        if key in still_open:
            masked[key] = old
            continue
        expected = dict(old)
        if row_base:
            expected["state"] = "paused" if entry["withdrawnStatus"] == "paused" else "needs replay"
        else:
            expected["state"] = STALE_STATE
            expected["needs"] = [*old.get("needs", []), STALE_REASON]
        if row == expected:
            masked[key] = old
        else:
            changed = sorted(field for field in old.keys() | row.keys()
                             if old.get(field) != row.get(field))
            found.append(Hit("relabelled-record", TABLE, 1,
                             f"{key}: replay withdrawal changed {', '.join(changed)}"))
    return masked, found
