#!/usr/bin/env python3
"""Check the captures from the usual contracts against this exact checkout."""

import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
from record_form import DIGEST, read
from usual_plan import REFUSALS, SENT_AGAIN, SOURCES, plan

SRS = runpy.run_path(str(ROOT / "scripts/proving_parameters.py"))["SRS"]
CHAIN = runpy.run_path(str(ROOT / "scripts/development_chain.py"))
TARGET = read(ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json")
IDENTITY = {"networkId": "undeployed", "genesis": CHAIN["GENESIS"],
            "specVersion": CHAIN["SPEC_VERSION"], "transactionVersion": CHAIN["TRANSACTION_VERSION"],
            "profile": TARGET["name"]}
PRE = {"ER", "EF", "B", "ER.release", "B.voteA", "B.voteB"}
REFUSED = {*REFUSALS, *SENT_AGAIN}
INTENT_ALREADY_EXISTS = "Custom error: 244"
CLIENTS = {
    "Ballot.tally": "d913dfbb9c12f30a7e91e6ebc0b98cd0f9ab001789392bcff7498e5affbeabf5",
    "Ballot.vote": "f0ed8c84dc3c60280fa09e8a6cdb1a9459b87253fdb7ea06f2f1142728530067",
    "Escrow.refund": "6aaf0b7cb16ec18cf884019fd6e2c1afb366d02924ced32dea49beb25593a606",
    "Escrow.release": "fd28728ccaa8f007767a776664a8d47925f40fbc881b248b9afe6c19a66b440e",
    "Mine.mint": "759c1bcc356d90b9e96cd6f042b8be3ce0eaacff0991f998f88b585973f6991a",
    "Mine.transfer": "b90b1f5c29ad4db7094eae8d6ea8d07a8188cfb2749fb743153a7061b6228f3d",
    "Token.debit": "5dcefc6456032d1d2ee97f08bae4fd2fb5d344307200d6874c5caec6bece2bf1",
    "Vault.deposit": "04c4c1389f4a324ffb5fb945b74645a1523caf0a2e67e4c4f2bf66f2b0badbaa",
    "Vault.withdraw": "03d303c42efd738e3402a0d0d53d9987aa44564aa3ce804825e70ddf6c978d2b"
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def versions():
    packages = tomllib.loads((ROOT / "runtime/Cargo.lock").read_text())["package"]
    found = {"nodeLedger": CHAIN["published"]("node")["ledger"], "targetLedger": TARGET["ledger"]}
    for name, crate in (("ledger", "midnight-ledger-v10"), ("zkir", "midnight-zkir")):
        release = CHAIN["published"](name)
        source = f'?tag={release["tag"]}#{release["commit"]}'
        require(any(p["name"] == crate and p["source"].endswith(source) for p in packages),
                f"unrecognized proof producer {name}")
        found["proof" + name.capitalize()] = release["version"]
    return found


def pins():
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    return {"commit": commit, "node": CHAIN["NODE_IMAGE"], "runtime": CHAIN["RUNTIME"],
            "versions": versions(), "sources": {p: sha((ROOT / p).read_bytes()) for p in SOURCES.values()}}


def compact(n):
    for shift, size in enumerate((1, 2, 4)):
        if 0 <= n < 1 << (8 * size - 2):
            return ((n << 2) | shift).to_bytes(size, "little")
    require(0 <= n < 2**64, "unsupported SCALE length")
    size = max(4, (n.bit_length() + 7) // 8)
    return bytes([3 + 4 * (size - 4)]) + n.to_bytes(size, "little")


def hash_bytes(value):
    require(re.fullmatch(f"0x{DIGEST}", value), "bad header hash")
    return bytes.fromhex(value[2:])


def header_hash(header):
    logs = header["digest"]["logs"]
    data = (hash_bytes(header["parentHash"]) + compact(int(header["number"], 16))
            + hash_bytes(header["stateRoot"]) + hash_bytes(header["extrinsicsRoot"])
            + compact(len(logs)) + b"".join(bytes.fromhex(log.removeprefix("0x")) for log in logs))
    return hashlib.blake2b(data, digest_size=32).hexdigest()


def check_extrinsic(raw, payload, versions=(4,)):
    xt = bytes.fromhex(raw)
    length = compact(len(payload) + 3)
    require(xt.startswith(length) and len(xt) == len(length) + 3 + len(payload)
            and xt[len(length)] in versions
            and xt.endswith(payload), "wrong extrinsic bytes")


def clock(blocks, block):
    header = block["header"]
    height, time = int(header["number"], 16), block["time"]
    require(height > 0 and type(time) is int and time > 0, "bad chain clock")
    require(block["millis"] // 1000 == time and type(block["millis"]) is int, "timestamp mismatch")
    check_extrinsic(block["timestamp"].removeprefix("0x"), compact(block["millis"]), (4, 5))
    require(header_hash(header) == block["hash"], "wrong block hash")
    require(blocks.setdefault(height, block) == block, "two blocks at one height")
    return height


def check_host(step, host):
    if not step["entry"]:
        require(host is None, "deployment result")
        return
    balance = step["id"] == "P.balanceOf"
    require(host == {"type": "UInt32" if balance else "unit",
                     "alignment": ["Field"] if balance else [], "atoms": ["6b02"] if balance else [],
                     "outputWords": ["619"] if balance else [], "inputWords": host["inputWords"],
                     "commitment": host["commitment"]}, "host return type, alignment, atoms or words")
    require(all(re.fullmatch(r"0|[1-9][0-9]{0,76}", word)
                for word in [*host["inputWords"], host["commitment"]]), "noncanonical words")


def check_event(row, address):
    event = row["event"]
    if row["id"] != "P.pause":
        require(event is None, "extra event")
        return
    require(isinstance(event, dict), "missing Paused event")
    raw = bytes.fromhex(event["raw"])
    require(raw.startswith(b"midnight:impact-versioned-log-item[v1]:")
            and event == {"raw": raw.hex(), "sha256": sha(raw), "address": address,
                          "entry": "pause", "version": 1, "tag": 8, "payload": ""}, "wrong Paused log")


def check_receipt(row, blocks, tip, end):
    sealed, receipt = row["sealed"], row["receipt"]
    height = clock(blocks, row["inclusion"])
    require(tip < height <= end, "inclusion order")
    state = bytes(receipt["contractState"])
    require(state.startswith(b"midnight:contract-state[v9]") and sha(state) == row["stateSha256"],
            "state bytes")
    extrinsic = bytes.fromhex(sealed["extrinsic"])
    require(receipt == {"chain": IDENTITY, "transactionId": sealed["id"],
                        "intentId": sealed["intent"], "contractAddress": sealed["address"],
                        "blockHash": blocks[height]["hash"], "height": height, "finalizedHeight": end,
                        "finalizedHash": blocks[end]["hash"], "contractState": list(state),
                        "extrinsicHash": hashlib.blake2b(extrinsic, digest_size=32).hexdigest(),
                        "extrinsicIndex": receipt["extrinsicIndex"],
                        "event": "Deploy" if "." not in row["id"] else "Call"}
            and type(receipt["extrinsicIndex"]) is int and receipt["extrinsicIndex"] >= 0,
            "invalid receipt")
    check_event(row, sealed["address"])


def check_refusal(row, blocks, tip, end, deadline, prior):
    refusal = row["refusal"]
    before = clock(blocks, refusal["before"])
    error = refusal["error"]
    require(before <= tip < end and blocks[end]["time"] >= refusal["through"]
            >= blocks[tip]["time"] + 12, "short refusal observation")
    require(row["stateSha256"] == prior["stateSha256"], "refusal changed state")
    if row["id"] == "R.delay":
        require(blocks[before]["time"] >= deadline and blocks[tip]["time"] >= deadline,
                "early delayed release")
        require(error["code"] == 1010 and error["data"] == "Custom error: 104"
                and refusal["cause"] == "ReadMismatch",
                "wrong deadline refusal")
    else:
        banned = (error["code"] == 1012 and error.get("message") == "Transaction is temporarily banned"
                  and "data" not in error)
        duplicate = error["code"] == 1010 and error.get("data") == INTENT_ALREADY_EXISTS
        require(banned or duplicate, "wrong duplicate node refusal")
        require(row["sealed"] == prior["sealed"] and row["host"] == prior["host"], "another mint")
        require(refusal["cause"] in ("ReplayProtectionViolation", "DustDoubleSpend", "ReadMismatch"),
                "wrong replay cause")


def check_state(step, row):
    expected = step["state"]
    for value in expected.values():
        if isinstance(value, list):
            value.sort(key=lambda pair: json.dumps(pair[0], separators=(",", ":")))
    require(json.dumps(row["state"], sort_keys=True) == json.dumps(expected, sort_keys=True), f"{step['id']} state")


def check_rows(capture, *, client=False):
    blocks, lanes, seen = {}, {}, set()
    clock(blocks, capture["start"])
    deadline = capture["deadline"]
    require(type(deadline) is int and deadline >= capture["start"]["time"] + 1200, "deadline budget")
    steps = plan(deadline)
    rows = capture["rows"]
    require(len(rows) == len(steps), "wrong call count")
    previous = 0
    for step, row in zip(steps, rows, strict=True):
        name, lane = step["id"], step["lane"]
        require(row["id"] == name, f"expected {name}")
        check_state(step, row)
        sealed = row["sealed"]
        address = sealed["address"]
        require(all(re.fullmatch(DIGEST, sealed[k]) for k in ("address", "id", "intent")), "identity")
        if lane in lanes:
            require(lanes[lane]["sealed"]["address"] == address, "contract changed")
        else:
            require(address not in {r["sealed"]["address"] for r in lanes.values()}, "reused address")
        tx = bytes.fromhex(sealed["transaction"])
        require(tx.startswith(b"midnight:transaction[v13]") and sha(tx) == sealed["sha256"]
                == sealed["id"], "wrong transaction bytes")
        check_extrinsic(sealed["extrinsic"], compact(len(tx)) + tx)
        require(name == "R.replay" or sealed["id"] not in seen, "transaction reused")
        seen.add(sealed["id"])
        check_host(step, row["host"])
        proof, ready, tip, end = (clock(blocks, row[k]) for k in ("proof", "ready", "submitted", "finalized"))
        require(previous <= proof <= ready <= tip < end, f"{name} block order")
        previous = end
        if name in PRE or name == "R.delay":
            require(blocks[ready]["time"] + 49 < deadline, "missed pre-deadline margin")
        if name in PRE:
            require(blocks[end]["time"] < deadline, "late finality")
        if name in ("B.tally", "EF.refund"):
            require(blocks[proof]["time"] >= deadline, "early proof")
        latest = max(blocks[tip]["time"] + 12, blocks[end]["time"])
        require(sealed["ctime"] <= blocks[ready]["time"] and latest <= sealed["ctime"] + 10800
                and latest <= sealed["ttl"] <= blocks[ready]["time"] + 1209600, "transaction lifetime")
        keys = {"id", "parameters", "proof", "ready", "submitted", "finalized", "sealed", "host", "state", "stateSha256"}
        if name in REFUSED:
            require(row.keys() == keys | {"refusal"}, "refusal accepted")
            check_refusal(row, blocks, tip, end, deadline, lanes[lane])
        else:
            require(row.keys() == keys | {"receipt", "inclusion", "event"}, "missing success")
            check_receipt(row, blocks, tip, end)
        lanes[lane] = row
    if client:
        check_clients(capture, capture["clients"])
    heights = sorted(blocks)
    for a, b in zip(heights, heights[1:]):
        require(blocks[b]["time"] - blocks[a]["time"] >= 3 * (b - a), "impossible block spacing")
        if b == a + 1:
            require(blocks[b]["header"]["parentHash"] == "0x" + blocks[a]["hash"], "broken parent")


def check_clients(capture, reports, *, offline=False):
    rows = {row["id"]: row for row in capture["rows"]}
    steps = [step for step in plan(capture["deadline"])
             if step["contract"] != "Pausable" and step["id"] not in REFUSED]
    require(reports.keys() == {step["id"] for step in steps}, "missing or extra generated client step")
    for step in steps:
        name, contract = step["id"], step["contract"]
        row = rows[name]
        operation = step["entry"] or min(s["entry"] for s in steps if s["contract"] == contract and s["entry"])
        report = reports[name]
        maps = {k: v for k, v in row["state"].items() if isinstance(v, list)}
        expected = dict(contract=contract, entry=step["entry"], maps=maps,
                        stateSha256=row["stateSha256"], clientSha256=CLIENTS[f"{contract}.{operation}"])
        if name == "M.mint":
            expected["owner"] = dict(balance=maps["balances"][0][1], missing=True, invalid="invalid_value",
                                     refusal=dict(code="contract_refused", message="not the owner"))
        if offline:
            expected["address"] = row["address"]
        else:
            receipt = row["receipt"]
            expected.update(address=receipt["contractAddress"], finalizedHash=receipt["finalizedHash"])
        require(maps and json.dumps(report, sort_keys=True) == json.dumps(expected, sort_keys=True),
                f"{name} generated client differs from native replay or receipt")


def check(record, expected, *, client=False):
    require(record.keys() == expected.keys() | {"capture", "captureSha256"}, "wrong live record")
    for key, value in expected.items():
        require(record[key] == value, f"wrong {key}")
    capture = record["capture"]
    check_rows(capture, client=client)
    for row in capture["rows"]:
        require(bytes.fromhex(row["parameters"]).startswith(b"midnight:ledger-parameters[v8]:")
                and bytes.fromhex(row["sealed"]["transaction"]).startswith(
                    b"midnight:transaction[v13](signature[v2],proof-marker[v1],pedersen-schnorr[v1]):"),
                "expected native capture")
    expected_entries = {f"{step['contract']}.{step['entry']}" for step in plan(capture["deadline"])
                        if step["entry"]}
    keys = {"rows", "start", "deadline", "materials"}
    if client:
        keys.add("clients")
    require(capture.keys() == keys
            and capture["materials"].keys() == expected_entries, "missing proof material")
    for material in capture["materials"].values():
        require(material["srs"] == SRS[material["k"]]
                and all(re.fullmatch(DIGEST, material[key]) for key in ("circuit", "plan", "verifier")),
                "wrong proof material")
    require(sha(json.dumps(capture, sort_keys=True, separators=(",", ":")).encode())
            == record["captureSha256"], "changed native capture")


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("try", "client"):
        sys.exit("usage: usual-trace.py {try,client} RECORD")
    try:
        check(read(Path(sys.argv[2])), pins(), client=sys.argv[1] == "client")
    except (ValueError, KeyError, TypeError, OSError) as error:
        sys.exit(f"usual trace: {error}")
    print("PASS the record fits this checkout and the expected calls, states and block order")
