from pathlib import Path
import hashlib
import json
import re
import subprocess


MERGED_BASE = "6effaab04d6beceb29acec7feb6b1f933a5a0af3"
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


def shared_base(root, branch):
    base = subprocess.check_output(
        ["git", "merge-base", f"refs/remotes/origin/{branch}", "HEAD"], cwd=root, text=True).strip()
    subprocess.run(["git", "merge-base", "--is-ancestor", MERGED_BASE, base], cwd=root, check=True)
    return base


def main_base(root):
    return shared_base(root, "main")


def shared_bases(root):
    """Return where HEAD left main, and next when that branch exists. Only reviewed work reaches both."""
    known = subprocess.run(["git", "rev-parse", "--verify", "--quiet", "refs/remotes/origin/next"],
                           cwd=root, capture_output=True, check=False).returncode == 0
    return {main_base(root), *([shared_base(root, "next")] if known else [])}


def merged(base, manifest):
    return base != HOST_BASE and base in manifest.get("acceptedBaseRevisions", ())


def load(root, base=None):
    value = json.loads((root / MANIFEST).read_bytes())
    fields = {"version", "baseRevision", "acceptedBaseRevisions", "rows", "domainWithdrawals"}
    if set(value) - {"resolved", "corrections"} != fields or value["version"] != 1:
        raise ValueError(f"{MANIFEST} has unexpected fields")
    if not re.fullmatch(r"[0-9a-f]{40}", value["baseRevision"]):
        raise ValueError(f"{MANIFEST} has no base revision")
    accepted = value["acceptedBaseRevisions"]
    if (not isinstance(accepted, list) or accepted != sorted(set(accepted))
            or any(not re.fullmatch(r"[0-9a-f]{40}", revision) for revision in accepted)
            or value["baseRevision"] in accepted):
        raise ValueError(f"{MANIFEST} has bad accepted base revisions")
    if base and base not in {value["baseRevision"], *accepted}:
        if base in shared_bases(root):
            accepted.append(base)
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
    for key, item in value.get("corrections", {}).items():
        if (set(item) - {"publishedSha256", "mergedSha256"} != {"baseSha256", "correctedSha256"}
                or not all(DIGEST.fullmatch(digest) for digest in item.values())):
            raise ValueError(f"{MANIFEST} has an invalid correction for {key}")
    for key, item in value["domainWithdrawals"].items():
        if (key != "C-ADT-MAP-INSERTCOIN" or not item["reason"].strip()
                or not all(DIGEST.fullmatch(item[field]) for field in
                           ("unverifiedRowSha256", "publishedRowSha256"))):
            raise ValueError(f"{MANIFEST} has an invalid domain withdrawal for {key}")
        if "correctedRowSha256" in item and (
                key not in value.get("corrections", {}) or not DIGEST.fullmatch(item["correctedRowSha256"])):
            raise ValueError(f"{MANIFEST} has an invalid corrected domain for {key}")
    return value


def text_digest(row, observation, recipes):
    key = row["id"]
    command = row.get("check", recipes["commands"].get(key))
    planned = recipes.get("replayChecks", {}).get(key)
    return result_digest([row, observation, command, planned])


def corrected_text(item, row, observation, recipes):
    return (row.get("status") == "needs evidence" and bool(row.get("result"))
            and observation.get("passed") is False
            and text_digest(published_row(row), observation, recipes) == item["correctedSha256"])


def correction_matches(manifest, base, old, observed, previous_recipes, row, seen, recipes):
    item = manifest.get("corrections", {}).get(row["id"])
    if not item or not old or not old.get("result"):
        return False
    if base == manifest["baseRevision"]:
        expected = item["baseSha256"]
    elif merged(base, manifest):
        expected = item["correctedSha256"]
        if base == "f06ae8c13d3495653ae08eeed4f8b4d13ddc1628":
            expected = item.get("mergedSha256", expected)
        old = published_row(old)
    elif base == HOST_BASE and base in manifest["acceptedBaseRevisions"]:
        expected = item.get("publishedSha256", item["baseSha256"])
    else:
        return False
    if row["id"] == "C-ADT-MAP-INSERTCOIN":
        domain = manifest["domainWithdrawals"].get(row["id"], {})
        prior = "publishedRowSha256" if base == HOST_BASE else "unverifiedRowSha256"
        if merged(base, manifest):
            prior = "correctedRowSha256"
        if (result_digest(old) != domain.get(prior)
                or result_digest(published_row(row)) != domain.get("correctedRowSha256")):
            return False
    return (text_digest(old, observed, previous_recipes) == expected
            and (old["result"] == row.get("result") or host_split(base, old, row))
            and corrected_text(item, row, seen, recipes))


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


def history_problems(previous, current):
    entries = current["rows"] | current.get("resolved", {})
    for key, entry in sorted((previous["rows"] | previous.get("resolved", {})).items()):
        if entries.get(key) != entry:
            yield f"{key}: missing or changed withdrawal"
    for section in ("corrections", "domainWithdrawals"):
        for key in sorted(previous.get(section, {}).keys() - current.get(section, {}).keys()):
            yield f"{key}: missing {section} entry"


def problems(base, baseline, current, manifest):
    found = []
    if base not in {manifest["baseRevision"], *manifest["acceptedBaseRevisions"]}:
        return [f"withdrawn rows require an approved base, found {base}"]
    entries = manifest["rows"]
    for key, entry in entries.items():
        entry_base = entry.get("baseRevision")
        historical = merged(base, manifest) and entry_base != base
        if entry_base and entry_base != base and not historical:
            continue
        old, row = baseline.get(key), current.get(key)
        if old is None or row is None:
            found.append(f"{key}: withdrawal names a missing row")
            continue
        old_result = old.get("result")
        result = row.get("result")
        if old.get("status") != entry["withdrawnStatus" if historical else "baseStatus"]:
            found.append(f"{key}: withdrawal base status changed")
        if not isinstance(old_result, dict) or old_result.get("subjectSha256") != entry["baseSubjectSha256"]:
            found.append(f"{key}: withdrawal base subject changed")
        if not isinstance(old_result, dict) or result_digest(old_result) != entry["baseResultSha256"]:
            found.append(f"{key}: withdrawal base result changed")
        if row.get("status") != entry["withdrawnStatus"]:
            found.append(f"{key}: withdrawal must be removed after status changes")
        if result != old_result:
            found.append(f"{key}: withdrawal requires its old result to stay unchanged")
    for key, old in baseline.items():
        row = current.get(key, {})
        if old.get("status") == row.get("status"):
            continue
        old_result, result = old.get("result"), row.get("result")
        unchanged = isinstance(old_result, dict) and result == old_result
        before, after = RANK.get(old.get("status"), -1), RANK.get(row.get("status"), -1)
        if unchanged and after > before:
            found.append(f"{key}: status gains credit without a new result")
        default_base = None if merged(base, manifest) else base
        applies = key in entries and entries[key].get("baseRevision", default_base) == base
        protected = unchanged or (merged(base, manifest) and old.get("status") == "accepted")
        if after < before and protected and not applies:
            found.append(f"{key}: credit loss has no withdrawal entry")
    return sorted(set(found))


HOST_BASE = "b71952b888f4c54958cf90e662497869383a73ec"
HOST_SPLITS = {
    "C-ADT-COUNTER-READ": "5cc88510a93294aacc4426461541c2e61e83da654e6ddfabdf251b75c17112ea",
    "C-ADT-LIST-ITERATOR": "3c7abaaeb73b34de4e1c876a6e15931f496747802fa7b65dde0b89aa4af0177c",
    "C-ADT-MAP-ITERATOR": "15010be6577420b9cf75c2d42894a17834acbd00130420fd1d5c8da02d0ebea5",
    "C-ARTIFACT-HOST": "4046d6b20d506a8c8d74c2bcc3a9ab7a545d3316f4e824b0ccaacf69c09b4609",
    "C-STDLIB-CONTRACTADDRESS": "8c3c2364dadc8cc1daa246dc761e30fa3a08159734580b1cc44cba21e307b980",
    "C-STDLIB-PUBLICADDRESS": "eba8c204491492d303cb19505906599b9dd9e67d0da4417f84aeac0a60ce36ba",
    "C-STDLIB-SHIELDEDBURNADDRESS": "6305a2c24efc9acabf20ad00d410d703ec77ea305e30280453839e64a762da5a",
    "C-STDLIB-USERADDRESS": "e61e83e835260bc0dfacf76d0208af51fccad5c6b9dd32f85409f1f4e5f1339c"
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
