"""Compare retained public state and circuit identities, preserving each host's original scope."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import sys

from replay_corpus import EDITION, FINALITY, ROOT

HISTORY = runpy.run_path(str(ROOT / "scripts/proofs/check-k7-retained-sdk-evidence.py"))
SDK = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
REQUIRE = HISTORY["require"]


def join(history, data, operation, edition, current):
    pins = edition["artifacts"]["sha256"]
    native = data["rust"]
    state = history["state"]
    hosts = history["hosts"]
    entry = HISTORY["ENTRYPOINT"]
    REQUIRE(history["status"] == "passed" and all(v is False for v in history["scopeLimits"].values()),
            "unsupported historical assurance")
    REQUIRE(current["releaseApproved"] is False and edition["releaseApproved"] is False and
            edition["operation"] == operation["operation"] == entry and
            edition["registrySha256"] == operation["registrySha256"] and
            edition["profileSha256"] == current["proofProfileSha256"] and
            edition["target"]["sha256"] == operation["targetSha256"], "wrong edition")
    REQUIRE(native["manifestSha256"] == operation["manifestSha256"] ==
            hosts["Chrome"]["sharedBundleRun"]["manifestSha256"] == data["cpp"]["manifestSha256"],
            "unrelated shared K7 bundle")
    REQUIRE(native["impactSha256"] == operation["planSha256"] == pins[entry + ".impact.json"] and
            native["witnessControlSha256"] == pins[entry + ".witness.control.json"] and
            native["parametersSha256"] == current["buildSha256"]["proofParameters"] == FINALITY["SRS"],
            "unrelated witness, plan or parameters")
    circuit = pins[entry + ".zkir"]
    for name, host in hosts.items():
        # The older Chrome record lacks the circuit hash. Only the separate shared run supplies it.
        association = host["sharedBundleRun"] if name == "Chrome" else host
        REQUIRE(association["circuitSha256"] == circuit and host["profile"] == HISTORY["PROFILE"],
                "crossed host circuit or profile")
    REQUIRE(set(current["publicReceipts"]) == {"normal", "dropped"}, "missing SDK scenario")
    for pair in current["publicReceipts"].values():
        REQUIRE(set(pair) == {"node", "browser"}, "missing SDK host")
        for receipts in pair.values():
            REQUIRE(set(receipts) == {"deployment", "call"}, "missing SDK receipt")
            REQUIRE(receipts["deployment"]["contractStateSha256"] == state["deploymentSha256"] and
                    receipts["call"]["contractStateSha256"] == state["finalSha256"], "changed public state")
    return {"operation": entry, "profile": HISTORY["PROFILE"], "circuitSha256": circuit,
            "state": state, "historicalHosts": sorted(hosts), "typescriptHosts": ["Node", "Chrome"],
            "historicalReceiptsAuthenticated": False, "releaseApproved": False,
            "scope": "retained K7 circuit and public state comparison"}


def main(directory):
    data, history = HISTORY["review"]()
    edition = json.loads(EDITION["checked"](EDITION["RECORD"], EDITION["RECORD_PIN"]))
    coverage = EDITION["COVERAGE"]["review"](directory)
    REQUIRE(coverage["registrySha256"] == edition["registrySha256"] and
            coverage["reports"][HISTORY["ENTRYPOINT"]]["sha256"] == edition["profileSha256"],
            "SDK registry or profile mismatch")
    raw = SDK["head_report"]("audit")
    SDK["check_qualification"](directory, raw, "audit")
    current = json.loads(raw)
    operation = SDK["replay_rows"](current["finalizedHeads"])[0]["operationProfile"]
    args = (history, data, operation, edition, current)
    result = join(*args)
    changes = [(0, "hosts", name, *(["sharedBundleRun"] if name == "Chrome" else []), "circuitSha256")
               for name in history["hosts"]]
    changes += [(1, "rust", key) for key in ("impactSha256", "parametersSha256", "witnessControlSha256")]
    changes += [(2, "registrySha256"), (2, "manifestSha256"), (3, "releaseApproved"),
                (4, "releaseApproved"), (0, "scopeLimits", "receiptsAuthenticated")]
    changes += [(4, "publicReceipts", mode, host, role, "contractStateSha256")
                for mode in ("normal", "dropped") for host in ("node", "browser")
                for role in ("deployment", "call")]
    removed = [("normal",), ("dropped", "browser"), ("normal", "node", "deployment"),
               ("dropped", "node", "call")]
    for path in removed:
        changed = deepcopy(current)
        node = changed["publicReceipts"]
        for key in path[:-1]:
            node = node[key]
        del node[path[-1]]
        try:
            join(*args[:-1], changed)
        except HISTORY["EvidenceError"]:
            continue
        raise AssertionError(f"accepted omission at {path}")
    for path in changes:
        changed = deepcopy(args)
        obj = changed
        for key in path[:-1]:
            obj = obj[key]
        obj[path[-1]] = True if obj[path[-1]] is False else "0" * 64
        try:
            join(*changed)
        except HISTORY["EvidenceError"]:
            continue
        raise AssertionError(f"accepted change at {path}")
    print(json.dumps(dict(result, rejectedChanges=len(changes) + len(removed)), sort_keys=True))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
