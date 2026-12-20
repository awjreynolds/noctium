"""Compare retained public state and circuit identities, preserving each host's original scope."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import sys

from replay_corpus import (
    CALL_HOST_NAME, CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME, EDITION, FINALITY, FOLLOWUP_NAME,
    INTERRUPTED_NAME, PROCESS_NAME, RETAINED_SCENARIO_NAMES, ROOT, receipt_chains,
)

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
    if "followupReceipts" in current:
        for chain in receipt_chains(current):
            REQUIRE(chain["secondCall"]["contractStateSha256"] == FINALITY["SECOND_CALL_STATE"],
                    "changed follow-up public state")
    return {"operation": entry, "profile": HISTORY["PROFILE"], "circuitSha256": circuit,
            "state": state, "historicalHosts": sorted(hosts), "typescriptHosts": ["Node", "Chrome"],
            "historicalReceiptsAuthenticated": False, "releaseApproved": False,
            "scope": "retained K7 circuit and public state comparison"}


NATIVE_PIN = "82543efd477ff67da8665c41b74cf47c0962deb7d8324edc49e601f296d67e97"
ALL_NATIVE_PIN = "b7c54f4a826c391dddfc2c1d164a63205953bc6d4bd8c833977095d01ff74316"


LOSS_PIN = "08c00bbd20dd23d3c882d09a4bea9339faf11475f69ac85056a14646b04e3773"


# Each SDK report must use the receipt auditor from its paired native run.
NATIVE_RUNS = {
    NAMED_CRASH_NAME: ("native-k7-named-crash-2026-12-20.json",
                       "92b0cfbebb77553942a2b5be63fc8d2be5604992972a0974e1b7290d1cc35e26", True, False),
    PROCESSOR_CRASH_NAME: ("native-k7-processor-crash-2026-12-20.json",
                           "41ed00882d580fd1d4b0af68ec46def5eb51a2d76901498f5fb161a6e61fb9a2", True, False),
    "audit": ("native-k7-audit-2026-12-18.json", NATIVE_PIN, True, False),
    "delayed": ("native-k7-all-2026-12-18.json", ALL_NATIVE_PIN, False, False),
    "progress": ("native-k7-loss-2026-12-18.json", LOSS_PIN, False, True),
    MAP_CRASH_NAME: ("native-k7-map-crash-2026-12-20.json",
                     "dad023ed1c619ac93e8fa14a2b2d41bbbe3d3e241542db4170b90b515d2b873e", True, False),
    CRASH_NAME: ("native-k7-crash-2026-12-20.json",
                 "9c2602df0f11f6bd0ae7203a9d774260a6cbf656aa0bbcfd5a01af8afc1c5b1e", True, False),
}


def sdk_receipt_reports(directory):
    reports = {}
    for name in SDK["HEAD_REPORTS"]:
        raw = SDK["head_report"](name)
        pin = SDK["check_qualification"](directory, raw, name)
        record = json.loads(raw)
        if "publicReceipts" in record:
            reports[name] = (raw, pin, record)
    return reports


def native_controls(sdk_raw, sdk_pin, *, sdk_name):
    review = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))["review"]
    filename, pin, base_only, drop_package_submit = NATIVE_RUNS[sdk_name]
    REQUIRE(sdk_pin == SDK["HEAD_REPORTS"][sdk_name], "unreviewed K7 report pairing")
    raw = (ROOT / "docs/development" / filename).read_bytes()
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
        REQUIRE(address not in addresses and all(row["contractAddress"] == address for row in pair.values()),
                "unmatched or reused contract address")
        addresses.add(address)
        for receipt in pair.values():
            for key, seen in (("transactionId", transactions), ("extrinsicHash", extrinsics)):
                REQUIRE(receipt[key] not in seen, f"reused {key} across runs")
                seen.add(receipt[key])
    return {"deployments": len(addresses), "receipts": len(transactions)}


NATIVE_LABELS = {
    NAMED_CRASH_NAME: "namedResultNodeTermination",
    "progress": "lostSubmit", "delayed": "allNative", CRASH_NAME: "nodeTermination",
    MAP_CRASH_NAME: "mapNodeTermination", PROCESSOR_CRASH_NAME: "processorNodeTermination",
}
SECOND_CALL_REPORTS = {
    FOLLOWUP_NAME, CALL_HOST_NAME, INTERRUPTED_NAME, PROCESS_NAME,
    CRASH_NAME, MAP_CRASH_NAME, PROCESSOR_CRASH_NAME, NAMED_CRASH_NAME,
}


def expected_inventory(sdk_reports):
    # Two independent recovery runs share a build selector. Require both ledger records.
    required = RETAINED_SCENARIO_NAMES | {"recovery-repeat"}
    REQUIRE(sdk_reports.keys() == required, "incomplete SDK receipt inventory")
    REQUIRE(NATIVE_RUNS.keys() == {"audit", *NATIVE_LABELS}, "incomplete native receipt inventory")
    REQUIRE(SECOND_CALL_REPORTS <= required, "missing second-call report")
    deployments = 4 * len(required)
    for name, (_, _, base_only, dropped) in NATIVE_RUNS.items():
        mobile = name in {"progress", "delayed"}
        REQUIRE(base_only is (not mobile) and dropped is (name == "progress"), "wrong native replay mode")
        deployments += 4 if mobile else 2
    return {"deployments": deployments, "receipts": 2 * deployments + 4 * len(SECOND_CALL_REPORTS)}


def main(directory):
    data, history = HISTORY["review"]()
    edition = json.loads(EDITION["checked"](
        EDITION["TRANSACTION_HOST_RECORD"], EDITION["TRANSACTION_HOST_RECORD_PIN"],
    ))
    coverage = EDITION["COVERAGE"]["review"](directory)
    REQUIRE(coverage["registrySha256"] == edition["registrySha256"] and
            coverage["reports"][HISTORY["ENTRYPOINT"]]["sha256"] == edition["profileSha256"],
            "SDK registry or profile mismatch")
    sdk_reports = sdk_receipt_reports(directory)
    expected = expected_inventory(sdk_reports)

    _, _, current = sdk_reports["audit"]
    operation = SDK["replay_rows"](current["finalizedHeads"])[0]["operationProfile"]
    args = (history, data, operation, edition, current)
    result = join(*args)
    for name, (_, _, report) in sdk_reports.items():
        if name == "audit":
            continue
        reviewed_operation = SDK["replay_rows"](report["finalizedHeads"])[0]["operationProfile"]
        REQUIRE(reviewed_operation == operation and join(history, data, reviewed_operation, edition, report) == result,
                f"different {name} operation, target or public state")

    pairs = [chain for _, _, record in sdk_reports.values() for chain in receipt_chains(record)]
    for name, (filename, pin, _, _) in NATIVE_RUNS.items():
        sdk_raw, sdk_pin, _ = sdk_reports[name]
        controls = native_controls(sdk_raw, sdk_pin, sdk_name=name)
        if name == "audit":
            result.update(controls)
        else:
            label = NATIVE_LABELS[name]
            REQUIRE(label not in result, "duplicate native comparison label")
            result[label] = controls
        report = (ROOT / "docs/development" / filename).read_bytes()
        REQUIRE(hashlib.sha256(report).hexdigest() == pin, "changed native evidence")
        pairs.extend(json.loads(report)["receipts"].values())
    result["distinctAcrossRuns"] = distinct_receipts(pairs)
    REQUIRE(result["distinctAcrossRuns"] == expected, "missing K7 runs")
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
