from code_rules.hits import Hit


TABLE = "docs/compatibility/native-220-replay.json"
STALE_STATE = "stale, needs a new receipt"
STALE_REASON = "no current result is bound to this source revision; replay and review the row"


def mask_approved_replay_withdrawals(base, baseline, current, manifest):
    found = []
    masked = dict(current)
    accepted = {manifest["baseRevision"], *manifest["acceptedBaseRevisions"]}
    if base not in accepted:
        return masked, found
    for key, entry in manifest["rows"].items():
        row_base = entry.get("baseRevision")
        if row_base and base != row_base:
            continue
        old, row = baseline.get(key), current.get(key)
        if old is None or row is None:
            found.append(Hit("relabelled-record", TABLE, 1,
                             f"{key}: withdrawal names a missing replay row"))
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
