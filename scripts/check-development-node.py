#!/usr/bin/env python3
"""Start the pinned development node and compare it with the identity that we measured."""
import argparse
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import time
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
CHAIN = runpy.run_path(str(ROOT / "scripts/development_chain.py"))
CODE_STORAGE_KEY = "0x" + b":code".hex()
METADATA_VERSION = 16
REQUEST_SECONDS = 60
FINALITY_SECONDS = 180
LOG_LINES = 200
NODE_STATE = ("Development node {{.State.Status}}, exit code {{.State.ExitCode}}, "
              "out of memory {{.State.OOMKilled}}. The end of its log follows.")


class Refused(Exception):
    def __init__(self, stage, reason):
        super().__init__(f"{stage}: {reason}")


@contextmanager
def stage(name):
    try:
        yield
    except (AttributeError, OSError, KeyError, TypeError, ValueError) as error:
        raise Refused(name, f"the node gave no usable answer ({error!r})") from error


def compare(name, expected, found):
    if found != expected:
        raise Refused(name, f"expected {expected}, found {found}")


def caller(endpoint):
    def call(method, *params):
        body = {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}
        request = urllib.request.Request(
            endpoint, json.dumps(body).encode(), {"Content-Type": "application/json"})
        with urllib.request.urlopen(request, timeout=REQUEST_SECONDS) as response:
            return json.load(response)["result"]
    return call


def metadata_fingerprint(answer):
    _, _, versioned = bytes.fromhex(answer.removeprefix("0x")).partition(b"meta")
    if versioned[:1] != bytes([METADATA_VERSION]):
        raise ValueError(f"no version {METADATA_VERSION} metadata")
    return hashlib.sha256(versioned[1:]).hexdigest()


def finalized_height(call):
    return int(call("chain_getHeader", call("chain_getFinalizedHead"))["number"], 16)


def wait_for_finalized_block(call):
    deadline = time.monotonic() + FINALITY_SECONDS
    while (height := finalized_height(call)) < 1:
        if time.monotonic() >= deadline:
            raise Refused("finalized block", f"none after {FINALITY_SECONDS} seconds")
        time.sleep(2)
    return height


def check(call):
    with stage("genesis"):
        compare("genesis", "0x" + CHAIN["GENESIS"], call("chain_getBlockHash", 0))
    with stage("runtime code"):
        head = call("chain_getFinalizedHead")
        compare("runtime code", "0x" + CHAIN["RUNTIME"]["code"],
                call("state_getStorageHash", CODE_STORAGE_KEY, head))
    with stage("metadata"):
        version = "0x" + METADATA_VERSION.to_bytes(4, "little").hex()
        answer = call("state_call", "Metadata_metadata_at_version", version, head)
        compare("metadata", CHAIN["RUNTIME"]["metadata"], metadata_fingerprint(answer))
    with stage("finalized block"):
        return wait_for_finalized_block(call)


def show_node(container):
    for command in (("inspect", "--format", NODE_STATE), ("logs", "--tail", str(LOG_LINES))):
        subprocess.run(["docker", *command, container], stdout=sys.stderr, timeout=40, check=False)


@contextmanager
def disposable_node():
    node = runpy.run_path(str(ROOT / "scripts/proofs/replay-bounded-scalars-finality.py"))
    with node["disposable_node"]("noctium-node-check-", on_failure=show_node,
                                 separate_relay_bridge=True) as endpoint:
        yield endpoint


def main():
    argparse.ArgumentParser(description=__doc__).parse_args()
    try:
        with disposable_node() as endpoint:
            height = check(caller(endpoint))
    except (Refused, RuntimeError, subprocess.SubprocessError) as error:
        raise SystemExit(f"Development node refused before compiling. {error}") from error
    print(f"Development node: genesis, runtime code and metadata match; block {height} finalized")


if __name__ == "__main__":
    main()
