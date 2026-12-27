#!/usr/bin/env python3
"""Check the public record of a restored development ledger. No node or archive needed."""
import argparse
import copy
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
CURRENT = runpy.run_path(str(HERE / "check-private-claim-current.py"))
read, require = CURRENT["read"], CURRENT["require"]
encode, digest = CURRENT["encode"], CURRENT["digest"]
CHECK_COMPILER = runpy.run_path(str(HERE.parent / "scripts/compiler_identity.py"))["check_compiler"]
RESTORED = HERE / "private-claim-restored.json"
ARCHIVE_REPORT_PIN = "29a98b276474f40d4a8c6fe68bd3ef26efd0f0af02476cd9b0e563bdde07472b"
HEADER = {
    "schemaVersion": 1,
    "recordKind": "private-claim-restored-development-audit",
    "operation": "PrivateClaim.claim",
    "releaseApproved": False,
    "compiledContractVerified": False,
    "archiveBytes": 312729600,
    "archiveSha256": "6a55b316120d48d0be2a027f920e9a5c64d208e7dccd5c14f01907722c982ce0",
    "previousAuditSha256": CURRENT["AUDIT_PIN"],
    "auditSha256": "75c836577f5c950c895271fe896b008a309f37112735b5dc999cfeabc2ee6908",
    "reconstructedAuditSha256": "4f6a1cffc1f7426b2cac5b30f5ec8ae0d3b58c3108cc610e238754d0a839247a",
}


def reconstruct(record, original):
    CHECK_COMPILER(original)
    CHECK_COMPILER(record, original["compilerDigest"])
    fields = dict(record)
    del fields["compilerDigest"]
    heads = [
        (fields.pop("currentFinalizedHeight"), fields.pop("currentFinalizedHash"), "auditSha256"),
        (fields.pop("reconstructedFinalizedHeight"), fields.pop("reconstructedFinalizedHash"),
         "reconstructedAuditSha256"),
    ]
    require(encode(fields) == encode(HEADER), "unexpected restored fields or pins")
    require(digest(encode(original)) == fields["previousAuditSha256"], "previous audit digest")
    # Only the finalized head advances, including after independent material reconstruction.
    audits = [original]
    for height, block, field in heads:
        previous = audits[-1]
        require(type(height) is int and height > previous["currentFinalizedHeight"]
                and block != previous["currentFinalizedHash"], "expected a later finalized head")
        audit = {**previous, "currentFinalizedHeight": height, "currentFinalizedHash": block}
        require(digest(encode(audit)) == fields[field], "replay digest mismatch " + field)
        audits.append(audit)
    return audits


def check_raw(root, current, record, audits):
    # Only the public archive report is consulted. Database bytes stay on the development host.
    archive = read(root / "public/database-archive.json", ARCHIVE_REPORT_PIN)
    require(archive["archiveSha256"] == record["archiveSha256"]
            and archive["archiveBytes"] == record["archiveBytes"]
            and archive["sourceSpecificationSha256"] == current["specificationSha256"],
            "archive report mismatch")
    folders = ("audit", "restored-audit", "reconstructed-audit")
    pins = (record["previousAuditSha256"], record["auditSha256"], record["reconstructedAuditSha256"])
    for folder, expected, pin in zip(folders, audits, pins, strict=True):
        run = root / folder
        require(encode(read(run / "audit.json", pin)) == encode(expected), "audit mismatch")
        invocation = read(run / "keygen-invocation.json", current["keygenInvocationSha256"])
        for role in ("prover", "verifier"):
            key = run / "keygen" / ("claim." + role)
            field = role + "KeySha256"
            require(key.is_file() and not key.is_symlink()
                    and digest(key.read_bytes()) == current["material"][field] == invocation[field],
                    "regenerated " + role + " key mismatch")


def controls(record, original):
    mutations = [
        ("archiveSha256", "0" * 64), ("archiveBytes", record["archiveBytes"] - 1),
        ("previousAuditSha256", record["auditSha256"]), ("auditSha256", record["previousAuditSha256"]),
        ("currentFinalizedHeight", original["currentFinalizedHeight"]),
        ("currentFinalizedHeight", record["currentFinalizedHeight"] + 1),
        ("currentFinalizedHash", "0" * 64), ("currentFinalizedHash", original["currentFinalizedHash"]),
        ("schemaVersion", True), ("compiledContractVerified", 0), ("releaseApproved", True),
        ("reconstructedAuditSha256", record["auditSha256"]),
        ("reconstructedFinalizedHeight", record["currentFinalizedHeight"]),
        ("reconstructedFinalizedHeight", record["reconstructedFinalizedHeight"] + 1),
        ("reconstructedFinalizedHash", record["currentFinalizedHash"]),
        ("reconstructedFinalizedHash", "0" * 64), ("observations", []),
        ("compilerDigest", "0" * 64),
    ]
    for key, value in mutations:
        try:
            reconstruct({**record, key: value}, original)
        except ValueError:
            continue
        raise AssertionError("accepted restored mutation " + key)
    changed = copy.deepcopy(original)
    changed["observations"][1]["contractStateSha256"] = "0" * 64
    try:
        reconstruct(record, changed)
    except ValueError:
        return len(mutations) + 1
    raise AssertionError("accepted changed original call state")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--raw", type=Path, help="also compare retained public audits and regenerated keys")
    args = parser.parse_args()
    current = read(CURRENT["CURRENT"])
    CURRENT["check"](current, read(CURRENT["LEDGER"], CURRENT["LEDGER_PIN"]))
    record = read(RESTORED)
    audits = reconstruct(record, current["audit"])
    if args.raw:
        check_raw(args.raw, current, record, audits)
    count = controls(record, current["audit"])
    heights = ", ".join(str(a["currentFinalizedHeight"]) for a in audits)
    print(f"PrivateClaim audits matched at heights {heights}, {count} mutations rejected, "
          f"raw checks {bool(args.raw)}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, TypeError, ValueError) as error:
        raise SystemExit(f"PrivateClaim restored audit rejected: {error}") from None
