"""Compare retained public state and circuit identities, preserving each host's original scope."""
from copy import deepcopy
import hashlib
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


NATIVE_PIN = "82543efd477ff67da8665c41b74cf47c0962deb7d8324edc49e601f296d67e97"
ALL_NATIVE_PIN = "b7c54f4a826c391dddfc2c1d164a63205953bc6d4bd8c833977095d01ff74316"


LOSS_PIN = "08c00bbd20dd23d3c882d09a4bea9339faf11475f69ac85056a14646b04e3773"


def native_controls(sdk_raw, sdk_pin, *, base_only, drop_package_submit=False):
    review = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))["review"]
    name, pin, sdk_name = ("audit", NATIVE_PIN, "audit") if base_only else ("all", ALL_NATIVE_PIN, "delayed")
    if drop_package_submit:
        REQUIRE(not base_only, "package loss requires four hosts")
        name, pin, sdk_name = "loss", LOSS_PIN, "progress"
    REQUIRE(sdk_pin == SDK["HEAD_REPORTS"][sdk_name], "unreviewed K7 report pairing")
    raw = (ROOT / f"docs/development/native-k7-{name}-2026-12-18.json").read_bytes()
    result = review(raw, pin, sdk_raw=sdk_raw, sdk_pin=sdk_pin, base_only=base_only,
                    drop_package_submit=drop_package_submit)
    native, current = json.loads(raw), json.loads(sdk_raw)
    recovered = "recoveredSameTransactionAfterLostAcknowledgement" if base_only else "recoveredSameTransaction"
    cases = [(("preflightOnly",), True), (("privateValueMatchedAfterFinality",), 1),
             ((recovered,), False),
             (("binaries", "auditor"), "0" * 64), (("circuitSha256",), "0" * 64),
             (("binaries", "runtime"), "0" * 63)]
    if not base_only:
        for host in ("rust", "cpp"):
            cases.append((("recovery", host, "boundary"), "acknowledgedSubmit"))
        for host in ("android", "swift"):
            other = "acknowledgedSubmit" if drop_package_submit else "lostSubmitAcknowledgement"
            if drop_package_submit:
                cases.extend([(("recovery", host, "callSubmitDispatches"), count) for count in (0, 2, True)])
            cases.extend([(("recovery", host, "boundary"), other),
                          (("recovery", host, "platform"), "physical device"),
                          (("recovery", host, "seedless"), 1)])
    for host in native["receipts"]:
        cases.append((("starts", host, "height"), native["receipts"][host]["deployment"]["height"]))
        for role in ("deployment", "call"):
            cases.append((("receipts", host, role, "contractStateSha256"), "0" * 64))
            for key in ("transactionId", "extrinsicHash"):
                cases.append((("receipts", host, role, key), current["publicReceipts"]["normal"]["node"][role][key]))
    for path, replacement in cases:
        altered = deepcopy(native)
        obj = altered
        for key in path[:-1]:
            obj = obj[key]
        obj[path[-1]] = replacement
        try:
            # Recompute the test pin to exercise the semantic checks behind it.
            changed = json.dumps(altered).encode()
            review(changed, hashlib.sha256(changed).hexdigest(),
                   sdk_raw=sdk_raw, sdk_pin=sdk_pin, base_only=base_only,
                    drop_package_submit=drop_package_submit)
        except ValueError:
            continue
        raise AssertionError(f"accepted native change at {path}")
    return dict(result, nativeRefusals=len(cases))


def distinct_receipts(pairs):
    addresses, transactions, extrinsics = set(), set(), set()
    for pair in pairs:
        address = pair["deployment"]["contractAddress"]
        REQUIRE(address == pair["call"]["contractAddress"] and address not in addresses,
                "unmatched or reused contract address")
        addresses.add(address)
        for role in ("deployment", "call"):
            receipt = pair[role]
            for key, seen in (("transactionId", transactions), ("extrinsicHash", extrinsics)):
                REQUIRE(receipt[key] not in seen, f"reused {key} across runs")
                seen.add(receipt[key])
    return {"deployments": len(addresses), "receipts": len(transactions)}


def main(directory):
    data, history = HISTORY["review"]()
    edition = json.loads(EDITION["checked"](EDITION["RECORD"], EDITION["RECORD_PIN"]))
    coverage = EDITION["COVERAGE"]["review"](directory)
    REQUIRE(coverage["registrySha256"] == edition["registrySha256"] and
            coverage["reports"][HISTORY["ENTRYPOINT"]]["sha256"] == edition["profileSha256"],
            "SDK registry or profile mismatch")
    raw = SDK["head_report"]("audit")
    sdk_pin = SDK["check_qualification"](directory, raw, "audit")
    current = json.loads(raw)
    operation = SDK["replay_rows"](current["finalizedHeads"])[0]["operationProfile"]
    args = (history, data, operation, edition, current)
    result = join(*args)
    delayed_raw = SDK["head_report"]("delayed")
    delayed_pin = SDK["check_qualification"](directory, delayed_raw, "delayed")
    delayed = json.loads(delayed_raw)
    delayed_operation = SDK["replay_rows"](delayed["finalizedHeads"])[0]["operationProfile"]
    REQUIRE(delayed_operation == operation and join(history, data, delayed_operation, edition, delayed) == result,
            "different SDK operation, target or public state")
    progress_raw = SDK["head_report"]("progress")
    progress_pin = SDK["check_qualification"](directory, progress_raw, "progress")
    progress = json.loads(progress_raw)
    progress_operation = SDK["replay_rows"](progress["finalizedHeads"])[0]["operationProfile"]
    REQUIRE(progress_operation == operation and join(history, data, progress_operation, edition, progress) == result,
            "different progress operation, target or public state")
    bootstrap_raw = SDK["head_report"]("bootstrap")
    SDK["check_qualification"](directory, bootstrap_raw, "bootstrap")
    bootstrap = json.loads(bootstrap_raw)
    bootstrap_operation = SDK["replay_rows"](bootstrap["finalizedHeads"])[0]["operationProfile"]
    REQUIRE(bootstrap_operation == operation and join(history, data, bootstrap_operation, edition, bootstrap) == result,
            "different bootstrap operation, target or public state")
    read_guard_raw = SDK["head_report"]("read-guard")
    SDK["check_qualification"](directory, read_guard_raw, "read-guard")
    read_guard = json.loads(read_guard_raw)
    read_guard_operation = SDK["replay_rows"](read_guard["finalizedHeads"])[0]["operationProfile"]
    REQUIRE(read_guard_operation == operation and
            join(history, data, read_guard_operation, edition, read_guard) == result,
            "different read-guard operation, target or public state")
    result.update(native_controls(raw, sdk_pin, base_only=True))
    result["lostSubmit"] = native_controls(progress_raw, progress_pin, base_only=False, drop_package_submit=True)
    result["allNative"] = native_controls(delayed_raw, delayed_pin, base_only=False)
    pairs = [pair for record in (current, delayed, progress, bootstrap, read_guard)
             for hosts in record["publicReceipts"].values() for pair in hosts.values()]
    for name, pin in (("audit", NATIVE_PIN), ("all", ALL_NATIVE_PIN), ("loss", LOSS_PIN)):
        report = (ROOT / f"docs/development/native-k7-{name}-2026-12-18.json").read_bytes()
        REQUIRE(hashlib.sha256(report).hexdigest() == pin, "changed native evidence")
        pairs.extend(json.loads(report)["receipts"].values())
    result["distinctAcrossRuns"] = distinct_receipts(pairs)
    REQUIRE(result["distinctAcrossRuns"] == {"deployments": 30, "receipts": 60}, "missing K7 runs")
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
