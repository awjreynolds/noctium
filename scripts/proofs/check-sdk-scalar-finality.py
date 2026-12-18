#!/usr/bin/env python3
"""Read-only audit of a fresh ScalarWitness deployment and call on the SDK dev ledger.

Input and output contain only public receipt and block fields. No journal, attempt ID,
wallet, witness input, proof, transaction body or contract state is exported.
The loopback node is the finality authority. The independently built Rust
auditor decodes ledger events and verifies the call proof against the deployment.
"""
import argparse
import hashlib
import http.client
import json
from pathlib import Path
import re
import subprocess
import sys

ENDPOINT = "http://127.0.0.1:39944"
GENESIS = "823383ec0302be8417cfcbcc62f21df08f4047bca37aaea89e3f54b550ebae1d"
SRS = "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d"
STATES = {
    "Deploy": "affbcd6f2b192893bb0d5b777a01446dffdb097b48af27f5aa0f2539a9cbfd4e",
    "Call": "f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600",
}
DIGESTS = {"transactionId", "contractAddress", "blockHash", "finalizedHash",
           "extrinsicHash", "contractStateSha256"}
FIELDS = DIGESTS | {"event", "height", "finalizedHeight", "extrinsicIndex"}
MAX_RPC = 32 * 1024 * 1024
MAX_REPORT = 4096


def require(ok):
    if not ok:
        raise ValueError("invalid ScalarWitness finality evidence")


def unique(pairs):
    row = dict(pairs)
    require(len(row) == len(pairs))
    return row


def number(value):
    require(type(value) is str and re.fullmatch(r"[1-9][0-9]{0,19}", value)
            and int(value) < 2**64)
    return int(value)


def validate(pair):
    """Reject partial outcomes, extra fields and noncanonical encodings before use."""
    require(type(pair) is dict and set(pair) == {"deployment", "call"})
    deploy, call = pair["deployment"], pair["call"]
    for row, event in ((deploy, "Deploy"), (call, "Call")):
        require(type(row) is dict and set(row) == FIELDS and row["event"] == event)
        require(all(type(row[k]) is str and re.fullmatch("[0-9a-f]{64}", row[k]) for k in DIGESTS))
        require(type(row["extrinsicIndex"]) is int and 0 <= row["extrinsicIndex"] < 2**32)
        require(row["contractStateSha256"] == STATES[event])
        height, finalized = number(row["height"]), number(row["finalizedHeight"])
        require(height <= finalized and (height == finalized) == (row["blockHash"] == row["finalizedHash"]))
    require(deploy["contractAddress"] == call["contractAddress"]
            and number(deploy["finalizedHeight"]) < number(call["height"]))
    require(all(deploy[k] != call[k] for k in ("transactionId", "extrinsicHash")))
    require({deploy["blockHash"], deploy["finalizedHash"]}.isdisjoint(
        {call["blockHash"], call["finalizedHash"]}))
    return {"deployment": dict(deploy), "call": dict(call)}


def validate_corpus(receipts, heads):
    """Recheck the shape, state pins and host projection of a retained public audit."""
    require(type(receipts) is dict and set(receipts) == {"normal", "dropped"})
    transactions = set()
    extrinsics = set()
    for scenario, hosts in receipts.items():
        require(type(hosts) is dict and set(hosts) == {"node", "browser"})
        for host, item in hosts.items():
            pair = validate(item)
            call = pair["call"]
            included, _, observed = heads[scenario][host]
            require(call["height"] == included and call["finalizedHeight"] == observed)
            for row in pair.values():
                transactions.add(row["transactionId"])
                extrinsics.add(row["extrinsicHash"])
    require(len(transactions) == len(extrinsics) == 8)


def start_height(start):
    """Only the pinned genesis block is a valid zero-height starting point."""
    require(type(start) is dict and set(start) == {"height", "blockHash"})
    digest = start["blockHash"]
    require(type(digest) is str and re.fullmatch("[0-9a-f]{64}", digest))
    at = 0 if start["height"] == "0" else number(start["height"])
    require((at == 0) == (digest == GENESIS))
    return at


def after_start(pair, start):
    at = start_height(start)
    require(at < number(pair["deployment"]["height"]))
    for row in pair.values():
        require({start["blockHash"], GENESIS}.isdisjoint({row["blockHash"], row["finalizedHash"]}))
    return at


def validate_fresh_corpus(receipts, heads, starts):
    """Join all four pre-worker observations to their public deployment and call pairs."""
    for groups in (heads, starts):
        require(type(groups) is dict and set(groups) == {"normal", "dropped"})
        for hosts in groups.values():
            require(type(hosts) is dict and set(hosts) == {"node", "browser"})
    for scenario, hosts in heads.items():
        for values in hosts.values():
            require(type(values) is list and len(values) == 3)
            included, acknowledged, observed = values
            if scenario == "normal":
                require(number(included) <= number(acknowledged) < number(observed))
            else:
                require(acknowledged is None)
    validate_corpus(receipts, heads)
    for scenario, hosts in receipts.items():
        for host, pair in hosts.items():
            after_start(pair, starts[scenario][host])


def parse(data):
    require(len(data) <= MAX_REPORT)
    return validate(json.loads(data.decode("utf-8"), object_pairs_hook=unique))


def rpc(method, params):
    # The disposable ledger uses a fixed loopback relay. Do not follow redirects
    # or pass the block and state requests through an environment proxy.
    conn = http.client.HTTPConnection("127.0.0.1", 39944, timeout=10)
    try:
        body = json.dumps({"jsonrpc": "2.0", "method": method, "params": params, "id": 1})
        conn.request("POST", "/", body, {"Content-Type": "application/json"})
        response = conn.getresponse()
        require(response.status == 200)
        data = response.read(MAX_RPC + 1)
        require(len(data) <= MAX_RPC)
        packet = json.loads(data, object_pairs_hook=unique)
        require(set(packet) == {"jsonrpc", "id", "result"} and packet["jsonrpc"] == "2.0"
                and type(packet["id"]) is int and packet["id"] == 1)
        return packet["result"]
    finally:
        conn.close()


def binary(value):
    require(type(value) is str)
    digits = value.removeprefix("0x")
    require(len(digits) % 2 == 0 and re.fullmatch("[0-9a-f]+", digits))
    return bytes.fromhex(digits)


def height(header):
    value = header["number"]
    require(type(value) is str and re.fullmatch("0x[0-9a-f]{1,16}", value))
    return int(value, 16)


def finalized_tip():
    require(rpc("chain_getBlockHash", [0]) == "0x" + GENESIS)
    head = rpc("chain_getFinalizedHead", [])
    require(type(head) is str and re.fullmatch("0x[0-9a-f]{64}", head))
    tip = height(rpc("chain_getHeader", [head]))
    require(rpc("chain_getBlockHash", [tip]) == head and (tip == 0) == (head == "0x" + GENESIS))
    return tip, head[2:]


def capture_start(endpoint):
    """Read the canonical finalized tip immediately before launching one host."""
    try:
        require(endpoint == ENDPOINT)
        tip, digest = finalized_tip()
        return {"height": str(tip), "blockHash": digest}
    except (OSError, ValueError, KeyError, TypeError, RecursionError, http.client.HTTPException):
        raise RuntimeError("ScalarWitness finality start check failed") from None


def check_chain(pair, start=None):
    tip, _ = finalized_tip()
    require(number(pair["call"]["finalizedHeight"]) <= tip)
    if start is not None:
        at = after_start(pair, start)
        require(rpc("chain_getBlockHash", [at]) == "0x" + start["blockHash"])
    for row in pair.values():
        included = number(row["height"])
        blocks = {included: row["blockHash"], number(row["finalizedHeight"]): row["finalizedHash"]}
        for at, digest in blocks.items():
            require(rpc("chain_getBlockHash", [at]) == "0x" + digest)
            state = binary(rpc("midnight_contractState", [row["contractAddress"], "0x" + digest]))
            require(len(state) == 1482 and hashlib.sha256(state).hexdigest() == row["contractStateSha256"])
        block = rpc("chain_getBlock", ["0x" + row["blockHash"]])["block"]
        require(height(block["header"]) == included)
        extrinsics = block["extrinsics"]
        require(type(extrinsics) is list)
        matches = [i for i, value in enumerate(extrinsics)
                   if hashlib.blake2b(binary(value), digest_size=32).hexdigest() == row["extrinsicHash"]]
        require(matches == [row["extrinsicIndex"]])


def verify(endpoint, receipts, auditor, srs, *, start=None):
    """Pass the captured start for a fresh run. The standalone receipt audit checks history only."""
    stage = "input"
    try:
        require(endpoint == ENDPOINT)
        pair = validate(receipts)
        stage = "node"
        check_chain(pair, start)
        stage = "parameters"
        with Path(srs).open("rb") as material:
            require(hashlib.file_digest(material, "sha256").hexdigest() == SRS)
        stage = "auditor"
        result = subprocess.run(
            [str(Path(auditor).resolve(strict=True)), endpoint, str(Path(srs).resolve(strict=True))],
            input=json.dumps(pair, separators=(",", ":")).encode(), stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL, check=True, timeout=180, env={},
        )
        require(parse(result.stdout) == pair)
        return pair
    except (OSError, ValueError, KeyError, TypeError, RecursionError, http.client.HTTPException,
            subprocess.SubprocessError):
        raise RuntimeError(f"ScalarWitness finality {stage} check failed") from None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--auditor", required=True, type=Path)
    parser.add_argument("--srs", required=True, type=Path)
    args = parser.parse_args()
    try:
        report = parse(sys.stdin.buffer.read(MAX_REPORT + 1))
        print(json.dumps(verify(ENDPOINT, report, args.auditor, args.srs), sort_keys=True))
    except (ValueError, TypeError, RecursionError, RuntimeError):
        sys.exit("ScalarWitness public finality check failed")
