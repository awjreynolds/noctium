from pathlib import Path
import hashlib
import json
import re


MANIFEST = "scripts/code_rules/withdrawn-rows.json"
RANK = {"paused": 0, "blocked": 1, "needs implementation": 2,
        "needs evidence": 3, "accepted": 4}
PUBLISHED_COINS = "docs/development/coin-claims-localnet-receipt.json"
REPEATED_COINS = "docs/development/coin-claims-localnet-receipt-v2.json"
DIGEST = re.compile(r"[0-9a-f]{64}")


def result_digest(result):
    raw = json.dumps(result, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def published_row(row):
    """Return an open row with the published coin record in place of the repeated one."""
    if row["status"] != "needs evidence":
        return row
    evidence = [PUBLISHED_COINS if name == REPEATED_COINS else name for name in row.get("evidence", [])]
    return {**row, "evidence": evidence} if "evidence" in row else row


def load(root):
    value = json.loads((root / MANIFEST).read_bytes())
    fields = {"version", "baseRevision", "acceptedBaseRevisions", "rows", "domainWithdrawals"}
    if set(value) - {"resolved"} != fields or value["version"] != 1:
        raise ValueError(f"{MANIFEST} has unexpected fields")
    if not re.fullmatch(r"[0-9a-f]{40}", value["baseRevision"]):
        raise ValueError(f"{MANIFEST} has no base revision")
    accepted = value["acceptedBaseRevisions"]
    if (not isinstance(accepted, list) or accepted != sorted(set(accepted))
            or any(not re.fullmatch(r"[0-9a-f]{40}", revision) for revision in accepted)
            or value["baseRevision"] in accepted):
        raise ValueError(f"{MANIFEST} has bad accepted base revisions")
    if not isinstance(value["rows"], dict):
        raise ValueError(f"{MANIFEST} has no row map")
    resolved = value.get("resolved", {})
    if not isinstance(resolved, dict) or resolved.keys() & value["rows"].keys():
        raise ValueError(f"{MANIFEST} has conflicting withdrawals")
    for key, row in (value["rows"] | resolved).items():
        required = {"baseStatus", "withdrawnStatus", "baseSubjectSha256", "baseResultSha256"}
        if set(row) not in (required, required | {"baseRevision"}):
            raise ValueError(f"{MANIFEST} has unexpected fields for {key}")
        if "baseRevision" in row and row["baseRevision"] not in {
                value["baseRevision"], *accepted}:
            raise ValueError(f"{MANIFEST} has an unapproved base for {key}")
        if row["baseStatus"] not in RANK or row["withdrawnStatus"] not in RANK:
            raise ValueError(f"{MANIFEST} has unknown status for {key}")
        if RANK[row["withdrawnStatus"]] >= RANK[row["baseStatus"]]:
            raise ValueError(f"{MANIFEST} gives {key} no loss of credit")
        if not all(DIGEST.fullmatch(row[field]) for field in
                   ("baseSubjectSha256", "baseResultSha256")):
            raise ValueError(f"{MANIFEST} has a bad digest for {key}")
    for key, item in value["domainWithdrawals"].items():
        if (key != "C-ADT-MAP-INSERTCOIN" or not item["reason"].strip()
                or not all(DIGEST.fullmatch(item[field]) for field in
                           ("unverifiedRowSha256", "publishedRowSha256"))):
            raise ValueError(f"{MANIFEST} has an invalid domain withdrawal for {key}")
    return value


def domain_withdrawal(manifest, base, old, row, previous_command, command):
    item = manifest.get("domainWithdrawals", {}).get(row["id"])
    row = published_row(row)
    if not item or row["status"] != "needs evidence" or result_digest(row) != item["publishedRowSha256"]:
        return False
    if base == HOST_BASE:
        prior = "a_contract_with_an_opaque_byte_key_is_not_deployed"
        return (old == row and previous_command.count(prior) == 1
                and command == previous_command.replace(prior, "binary_keys_use_the_exact_compact_atom"))
    return (base == manifest["baseRevision"] and command == previous_command
            and result_digest(old) == item["unverifiedRowSha256"]
            and row == {**old, "domain": row["domain"]})


def problems(base, baseline, current, manifest):
    found = []
    if base not in {manifest["baseRevision"], *manifest["acceptedBaseRevisions"]}:
        return [f"withdrawn rows require an approved base, found {base}"]
    entries = manifest["rows"]
    for key, entry in entries.items():
        entry_base = entry.get("baseRevision")
        allowed_bases = {entry_base} if entry_base else {
            manifest["baseRevision"], *manifest["acceptedBaseRevisions"]
        }
        if base not in allowed_bases:
            continue
        old, row = baseline.get(key), current.get(key)
        if old is None or row is None:
            found.append(f"{key}: withdrawal names a missing row")
            continue
        old_result = old.get("result")
        result = row.get("result")
        if old.get("status") != entry["baseStatus"]:
            found.append(f"{key}: withdrawal base status changed")
        if not isinstance(old_result, dict) or old_result.get("subjectSha256") != entry["baseSubjectSha256"]:
            found.append(f"{key}: withdrawal base subject changed")
        if not isinstance(old_result, dict) or result_digest(old_result) != entry["baseResultSha256"]:
            found.append(f"{key}: withdrawal base result changed")
        if row.get("status") != entry["withdrawnStatus"]:
            found.append(f"{key}: withdrawal must be removed after status changes")
        if result != old_result:
            found.append(f"{key}: withdrawal requires its old result to stay unchanged")
    for key in baseline.keys() | current.keys():
        old, row = baseline.get(key), current.get(key)
        if old is None or row is None:
            continue
        if old.get("status") == row.get("status"):
            continue
        old_result, result = old.get("result"), row.get("result")
        unchanged = isinstance(old_result, dict) and result == old_result
        if unchanged and RANK.get(row.get("status"), -1) > RANK.get(old.get("status"), -1):
            found.append(f"{key}: status gains credit without a new result")
        if (unchanged and RANK.get(row.get("status"), -1) < RANK.get(old.get("status"), -1)
                and (key not in entries or base not in (
                    {entries[key]["baseRevision"]} if "baseRevision" in entries[key]
                    else {manifest["baseRevision"], *manifest["acceptedBaseRevisions"]}))):
            found.append(f"{key}: credit loss has no withdrawal entry")
    return sorted(set(found))


HOST_BASE = "b71952b888f4c54958cf90e662497869383a73ec"
HOST_SPLITS = {
    "C-ADT-COUNTER-READ": "9728f7adc034ee5ae7337002ed39b01230f6dfa30ccb98515562442fbb122a6c",
    "C-ADT-LIST-ITERATOR": "3c7abaaeb73b34de4e1c876a6e15931f496747802fa7b65dde0b89aa4af0177c",
    "C-ADT-MAP-ITERATOR": "15010be6577420b9cf75c2d42894a17834acbd00130420fd1d5c8da02d0ebea5",
    "C-ARTIFACT-HOST": "4046d6b20d506a8c8d74c2bcc3a9ab7a545d3316f4e824b0ccaacf69c09b4609",
    "C-STDLIB-CONTRACTADDRESS": "8c3c2364dadc8cc1daa246dc761e30fa3a08159734580b1cc44cba21e307b980",
    "C-STDLIB-PUBLICADDRESS": "b76fe51bdef291eb4113197f50fc710a351232deea4fea1837388b3cfc4c6c9d",
    "C-STDLIB-SHIELDEDBURNADDRESS": "8bf75fc25aad44fb6156e8546e37d074068122fac9fbbb9074387335f60fe00d",
    "C-STDLIB-USERADDRESS": "63a56928b0d41a37ca5bb244a464c877da8d350d4e08a69bb6af12eb12f634c2"
}


def host_split(base, old, row):
    if not old or base != HOST_BASE or HOST_SPLITS.get(row.get("id")) != result_digest(row):
        return False
    paused = row.get("pausedHosts", {})
    result = row["result"]
    files = {**result["files"], **paused.get("files", {})}
    return (RANK[row["status"]] <= RANK[old["status"]]
            and {**result, "files": files} == old["result"]
            and set(row["evidence"]) | set(paused.get("evidence", [])) == set(old["evidence"]))
