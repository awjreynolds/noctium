#!/usr/bin/env python3
"""Compare the reviewed historical escrow receipt and a candidate receipt offline."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re


HISTORICAL_PIN = "6ecb50f39fa713e53eea3fabe83e5fc9ebe3ffd18c3dda02eef6069fd31723d1"
MAX_RECEIPT = 16 * 1024
WIDTHS = {"registry": 40, "vault": 87}
ROLES = set(WIDTHS)
FRESH_IDS = {"extrinsicHash", "transactionId", "intentId"}
HASH_FIELDS = FRESH_IDS | {
    "finalizedHash", "inclusionHash", "metadataSha256", "runtimeCodeHash",
    "registryAddress", "registryStateSha256", "vaultAddress", "vaultStateSha256",
}
REPLAY_FIELDS = {
    "registryNativeCheckRejected", "registryStateUnchanged",
    "vaultNativeCheckRejected", "vaultStateUnchanged",
}
CHAIN_FIELDS = {"genesis", "networkId", "profile", "specVersion", "transactionVersion"}
RELATION_FIELDS = {"circuitSha256", "impactSha256", "srsSha256", "verifierKeySha256"}
BUNDLE_FIELDS = RELATION_FIELDS | {"compilerRevision", "manifestSha256"}
RECEIPT_FIELDS = HASH_FIELDS | {
    "bundles", "chain", "event", "extrinsicIndex", "finalizedHeight", "inclusionHeight",
    "leanVerifiedStatements", "postFinalReplay",
}
STABLE_FIELDS = (
    {"event", "metadataSha256", "runtimeCodeHash", "registryStateSha256"}
    | {f"chain.{field}" for field in CHAIN_FIELDS}
    | {f"postFinalReplay.{field}" for field in REPLAY_FIELDS}
    | {f"bundles.{role}.{field}" for role in ROLES for field in RELATION_FIELDS}
    | {f"leanVerifiedStatements.{role}.fields" for role in ROLES}
)


class InvalidReceipt(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise InvalidReceipt(reason)


def exact_keys(value, fields, name):
    require(type(value) is dict and value.keys() == fields, f"unexpected fields in {name}")


def hex_id(value, width=64):
    return type(value) is str and re.fullmatch(f"[0-9a-f]{{{width}}}", value) and value != "0" * width


def uint(value, width, *, minimum=0):
    return type(value) is int and minimum <= value < 2**width


def unique_keys(pairs):
    value = dict(pairs)
    require(len(value) == len(pairs), "duplicate receipt JSON key")
    return value


def reject_constant(_token):
    raise InvalidReceipt("nonstandard JSON numeric constant")


def parse(raw, name):
    require(type(raw) is bytes and 0 < len(raw) <= MAX_RECEIPT, f"invalid {name} receipt size")
    try:
        record = json.loads(
            raw.decode("utf-8"), object_pairs_hook=unique_keys, parse_constant=reject_constant,
        )
    except (ValueError, RecursionError):
        raise InvalidReceipt(f"invalid {name} receipt JSON") from None
    require(type(record) is dict and record.keys() in (RECEIPT_FIELDS, RECEIPT_FIELDS | {"offlineReplay"}),
            f"unexpected fields in {name} receipt")
    for field in sorted(HASH_FIELDS):
        require(hex_id(record[field]), f"invalid {name} {field}")

    included, finalized = record["inclusionHeight"], record["finalizedHeight"]
    require(uint(included, 64, minimum=1) and uint(finalized, 64, minimum=included)
            and (included == finalized) == (record["inclusionHash"] == record["finalizedHash"]),
            f"invalid {name} finality")
    require(uint(record["extrinsicIndex"], 32), f"invalid {name} extrinsic index")
    require(record["event"] == "Call", f"invalid {name} event")
    require(record["registryAddress"] != record["vaultAddress"], f"reused {name} contract address")

    chain = record["chain"]
    exact_keys(chain, CHAIN_FIELDS, f"{name} chain")
    require(hex_id(chain["genesis"]) and all(type(chain[key]) is str for key in ("networkId", "profile"))
            and all(uint(chain[key], 32, minimum=1) for key in ("specVersion", "transactionVersion")),
            f"invalid {name} chain identity")
    replay = record["postFinalReplay"]
    exact_keys(replay, REPLAY_FIELDS, f"{name} postFinalReplay")
    require(all(result is True for result in replay.values()), f"unsuccessful {name} post-final replay")

    bundles, statements = record["bundles"], record["leanVerifiedStatements"]
    exact_keys(bundles, ROLES, f"{name} bundles")
    exact_keys(statements, ROLES, f"{name} statements")
    for role, width in WIDTHS.items():
        bundle, statement = bundles[role], statements[role]
        exact_keys(bundle, BUNDLE_FIELDS, f"{name} {role} bundle")
        exact_keys(statement, {"fields", "sha256"}, f"{name} {role} statement")
        require(all(hex_id(bundle[field]) for field in BUNDLE_FIELDS - {"compilerRevision"})
                and hex_id(bundle["compilerRevision"], 40), f"invalid {name} {role} bundle identity")
        require(type(statement["fields"]) is int and statement["fields"] == width
                and hex_id(statement["sha256"]), f"invalid {name} {role} statement")
    require(bundles["registry"]["compilerRevision"] == bundles["vault"]["compilerRevision"]
            and bundles["registry"]["manifestSha256"] != bundles["vault"]["manifestSha256"],
            f"inconsistent {name} bundle provenance")

    if "offlineReplay" in record:
        offline = record["offlineReplay"]
        exact_keys(offline, {"expectedSha256", "publicBundleSha256", "matchingStatementExports"},
                   f"{name} offlineReplay")
        require(hex_id(offline["expectedSha256"]) and hex_id(offline["publicBundleSha256"])
                and offline["matchingStatementExports"] == list(WIDTHS), f"invalid {name} offlineReplay")
    return record


def leaves(record, prefix=""):
    for key, value in record.items():
        path = prefix + key
        if type(value) is dict:
            yield from leaves(value, path + ".")
        else:
            yield path, value


def compare(historical_raw, fresh_raw, *, fresh_pin=None):
    historical = dict(leaves(parse(historical_raw, "historical")))
    historical_pin = sha256(historical_raw).hexdigest()
    require(historical_pin == HISTORICAL_PIN, "historical receipt SHA-256 mismatch")
    fresh = dict(leaves(parse(fresh_raw, "fresh")))
    fresh_digest = sha256(fresh_raw).hexdigest()
    require(fresh_pin is None or fresh_pin == fresh_digest, "fresh receipt SHA-256 mismatch")

    for field in sorted(STABLE_FIELDS):
        require(historical[field] == fresh[field], f"stable field differs: {field}")
    for field in sorted(FRESH_IDS):
        require(historical[field] != fresh[field], f"reused historical {field}")

    # The vault's tagged state includes the deployed registry pointer.
    if historical["registryAddress"] != fresh["registryAddress"]:
        require(historical["vaultStateSha256"] != fresh["vaultStateSha256"],
                "reused vault state digest with a different registry address")
    for role in WIDTHS:
        revision = f"bundles.{role}.compilerRevision"
        manifest = f"bundles.{role}.manifestSha256"
        statement = f"leanVerifiedStatements.{role}.sha256"
        address = role + "Address"
        if historical[revision] != fresh[revision]:
            require(historical[manifest] != fresh[manifest], f"reused {role} manifest with a different revision")
        if historical[address] != fresh[address]:
            require(historical[statement] != fresh[statement], f"reused {role} statement with a different address")

    return {
        "status": "matched",
        "scope": "retained funded escrow receipt comparison",
        "historicalSha256": historical_pin,
        "freshSha256": fresh_digest,
        "matchedStableFields": sorted(STABLE_FIELDS),
        "changedRunFields": sorted(path for path in historical.keys() | fresh.keys()
                                   if historical.get(path) != fresh.get(path)),
        "independentLedgerVerification": False,
    }


def read(path):
    if not path.is_file():
        raise OSError("receipt is not a regular file")
    with path.open("rb") as stream:
        return stream.read(MAX_RECEIPT + 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--historical", required=True, type=Path)
    parser.add_argument("--fresh", required=True, type=Path)
    parser.add_argument("--fresh-sha256", help="optional reviewed pin of the candidate receipt")
    args = parser.parse_args()
    try:
        result = compare(read(args.historical), read(args.fresh), fresh_pin=args.fresh_sha256)
    except OSError:
        result = {"status": "rejected", "reason": "unable to read receipt"}
    except InvalidReceipt as error:
        result = {"status": "rejected", "reason": str(error)}
    print(json.dumps(result, sort_keys=True))
    return 0 if result["status"] == "matched" else 1


if __name__ == "__main__":
    raise SystemExit(main())
