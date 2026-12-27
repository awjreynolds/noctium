#!/usr/bin/env python3
"""Compare physical-device reports with the SDK host reports.

qualify-device.py writes one report per phone. This command compares the host
reports exactly as sdk_host_conformance.py does, then compares each device report
with them. A device without a report is listed as pending and does not fail the
command. The evidence kind comes from facts that the device reported, so a
simulator or emulator report cannot use a device name.
"""

import argparse
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = runpy.run_path(str(HERE / "sdk_host_conformance.py"))
ConformanceError = BASE["ConformanceError"]
require, keys, equal, sha = (BASE[name] for name in ("require", "keys", "equal", "sha"))
FORMAT = "noctium-sdk-device-conformance"
REPORTS = ROOT / "docs/development/device-conformance"
DEVICE_SOURCE = (
    "scripts/cargo-target.sh",
    "scripts/noctium-dev-env.sh",
    "scripts/proofs/qualify-device.py",
    "scripts/proofs/qualify-device.sh",
    "scripts/proofs/replay-sdk-hosts.py",
    "scripts/proofs/sdk_device_conformance.py",
)
# Only this private copy of the module learns the device hosts. The six host
# reports bind to the text of sdk_host_conformance.py, which stays unchanged.
BASE["HOST_SOURCE"].update(
    {
        "swift-ios-device": (
            *BASE["HOST_SOURCE"]["swift-ios-simulator"],
            *DEVICE_SOURCE,
            "tests/device/ios",
        ),
        "android-device": (*BASE["HOST_SOURCE"]["android-emulator"], *DEVICE_SOURCE),
    }
)
IOS_FACTS = {"reality", "platform", "deviceType", "transportType"}
ANDROID_FACTS = {"ro.kernel.qemu", "ro.boot.qemu", "ro.hardware", "ro.build.fingerprint"}
EMULATED_HARDWARE = re.compile("goldfish|ranchu|vbox|vsoc|cutf|gce")
EMULATED_BUILD = re.compile(
    "generic|emulator|emu64|sdk_phone|sdk_gphone|google_sdk|vbox|genymotion|cuttlefish|aosp_cf"
)
PUBLIC_TEXT = re.compile(r"[A-Za-z0-9][A-Za-z0-9 ,._()+-]{0,63}")
VERSION = re.compile(r"[0-9]+(\.[0-9]+){0,3}")
# UUID, Apple UDID, long serial or MAC address shapes. Digests have their own fields.
IDENTIFIER = re.compile(
    r"[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-|[0-9A-Fa-f]{8}-[0-9A-Fa-f]{16}|[0-9A-Fa-f]{16,}"
    r"|([0-9A-Fa-f]{2}:){5}|@"
)
SCOPE = {
    "swift-ios-device": {
        "device": ["witness", "refusals", "proof"],
        "mac": ["publicIntentVerification"],
        "notRun": ["deployment", "submission", "recovery", "finalizedState"],
    },
    "android-device": {
        "device": ["witness", "refusals", "proof", "deployment", "submission", "recovery"],
        "mac": ["publicIntentVerification", "ledger", "receiptAudit"],
        "notRun": [],
    },
}
MEMORY = {
    "swift-ios-device": "task_vm_info ledger_phys_footprint_peak",
    "android-device": "highest VmHWM sampled every 0.2 seconds",
}
MEASUREMENTS = {
    "proofCaseSeconds",
    "proveLocallySeconds",
    "peakMemoryBytes",
    "peakMemoryMethod",
    "appBytes",
    "nativeBytes",
}
ARTIFACTS = {
    "swift-ios-device": {"runtime", "tests", "verifier"},
    "android-device": BASE["ARTIFACTS"]["android-emulator"],
}
REPORT = (BASE["REPORT"] - {"platform"}) | {"device", "scope", "measurements"}


def ios_kind(facts):
    """Classify the hardware facts that devicectl reports for one device."""
    keys(facts, IOS_FACTS, "iOS device facts")
    equal(facts["platform"], "iOS", "iOS device platform")
    equal(facts["deviceType"], "iPhone", "iOS device type")
    require(facts["reality"] in ("physical", "simulated"), "unknown iOS device reality")
    return "device" if facts["reality"] == "physical" else "simulator"


def android_kind(facts):
    """Classify the properties that the connected Android system reports."""
    keys(facts, ANDROID_FACTS, "Android device facts")
    for name, value in facts.items():
        require(type(value) is str, f"Android device {name}")
    hardware, build = facts["ro.hardware"].lower(), facts["ro.build.fingerprint"].lower()
    require(hardware and build, "the Android device reports no hardware or build fingerprint")
    emulated = (
        {facts["ro.kernel.qemu"], facts["ro.boot.qemu"]} - {"", "0"}
        or EMULATED_HARDWARE.search(hardware)
        or EMULATED_BUILD.search(build)
    )
    return "emulator" if emulated else "device"


KIND = {"swift-ios-device": ios_kind, "android-device": android_kind}


def check_device(report, host):
    device = report["device"]
    keys(device, {"model", "osVersion", "facts"}, f"{host} device")
    equal(KIND[host](device["facts"]), "device", f"{host} evidence kind")
    if host == "swift-ios-device":
        equal(device["facts"]["transportType"], "wired", f"{host} transport")
    for name, pattern in (("model", PUBLIC_TEXT), ("osVersion", VERSION)):
        value = device[name]
        require(type(value) is str and pattern.fullmatch(value) is not None, f"{host} {name}")
        require(IDENTIFIER.search(value) is None, f"{host} {name} looks like an identifier")
    for name, value in device["facts"].items():
        require(IDENTIFIER.search(value) is None, f"{host} {name} looks like an identifier")
    measured = report["measurements"]
    keys(measured, MEASUREMENTS, f"{host} measurements")
    equal(measured["peakMemoryMethod"], MEMORY[host], f"{host} memory method")
    limit = 3600
    # The proof runs inside the case, so it cannot take longer.
    for name in ("proofCaseSeconds", "proveLocallySeconds"):
        seconds = measured[name]
        require(type(seconds) in (int, float) and 0 < seconds <= limit, f"{host} {name}")
        limit = seconds
    for name in ("peakMemoryBytes", "appBytes", "nativeBytes"):
        require(type(measured[name]) is int and measured[name] > 0, f"{host} {name}")


def check_refusals(report, host):
    refusals = report["refusals"]
    keys(refusals, set(BASE["REFUSALS"]), f"{host} refusals")
    for name, row in refusals.items():
        keys(row, {"refused", "check"}, f"{host} {name}")
        equal(row["refused"], True, f"{host} {name} refused")
        require(type(row["check"]) is str and row["check"], f"{host} {name}: unnamed check")


def check_report(report, *, root=ROOT):
    """Validate one device report and require that its source is unchanged."""
    keys(report, REPORT, "device report")
    host = report["host"]
    require(type(host) is str and host in KIND, f"unknown device host {host!r}")
    equal(report["format"], FORMAT, f"{host} format")
    equal(report["schemaVersion"], 1, f"{host} schemaVersion")
    equal(report["evidence"], "device", f"{host} evidence")
    sha(report["compilerDigest"], f"{host} compilerDigest")
    equal(report["operation"], BASE["OPERATION"], f"{host} operation")
    equal(report["scope"], SCOPE[host], f"{host} scope")
    check_device(report, host)
    keys(report["artifacts"], ARTIFACTS[host], f"{host} artifacts")
    for name, value in report["artifacts"].items():
        sha(value, f"{host} artifact {name}")
    BASE["check_statement"](report, host)
    if "submission" in SCOPE[host]["device"]:
        BASE["check_state"](report, host)
        BASE["check_refusals"](report, host)
    else:
        check_refusals(report, host)
        equal(report["finalizedState"], None, f"{host} finalizedState")
        equal(report["submission"], None, f"{host} submission")
    equal(report["source"], BASE["source_digest"](host, root), f"{host} source has changed")
    return host


def evidence_ids(report):
    """The values that only one run can produce."""
    found = {report["encoding"]["publicIntentSha256"]}
    if report["finalizedState"] is not None:
        for role in ("deployment", "call"):
            row = report["finalizedState"][role]
            found |= {row["transactionId"], row["extrinsicHash"], row["contractAddress"]}
    return found


def is_device(report):
    return type(report) is dict and report.get("host") in list(KIND)


def compare(reports, pending=(), *, root=ROOT):
    """Compare the hosts first, then every device report that exists."""
    hosts = [report for report in reports if not is_device(report)]
    result = BASE["compare"](hosts, pending, root=root)
    reference = BASE["shared"](hosts[0])
    seen = set().union(*map(evidence_ids, hosts))
    devices = {}
    for report in filter(is_device, reports):
        host = check_report(report, root=root)
        require(host not in devices, f"{host}: more than one report")
        BASE["same_compiler"](report, hosts[0])
        for name, value in BASE["shared"](report).items():
            require(value == reference[name], f"{host}: {name} differ from the other hosts")
        require(not evidence_ids(report) & seen, f"{host}: reuses evidence from another run")
        seen |= evidence_ids(report)
        devices[host] = {
            "host": host,
            "model": report["device"]["model"],
            "osVersion": report["device"]["osVersion"],
            "scope": report["scope"],
        }
    waiting = [host for host in KIND if host not in devices]
    return result | {
        "complete": result["complete"] and not waiting,
        "physicalDevices": [devices[host] for host in KIND if host in devices],
        "pendingDevices": waiting,
    }


def table(result, reports):
    """Append one row per device to the host table."""
    text = BASE["table"](result, [report for report in reports if not is_device(report)])
    rows = {report["host"]: report for report in reports if is_device(report)}
    for host in KIND:
        if host in result["pendingDevices"]:
            cells = ["device, pending", *["Pending"] * 4]
        else:
            report = rows[host]
            system = "iOS" if host == "swift-ios-device" else "Android"
            kind = f"device, {report['device']['model']}, {system} {report['device']['osVersion']}"
            if report["finalizedState"] is None:
                cells = [kind, "Equal", "Not run", "Refused", "Not run"]
            else:
                height = report["finalizedState"]["call"]["height"]
                state = f"Equal, block {height}"
                cells = [kind, "Equal", state, "Refused", "Uncertain, then recovered"]
        text += f"| {' | '.join([host, *cells])} |\n"
    return text


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("reports", nargs="+", type=Path, help="host and device reports")
    parser.add_argument("--pending", action="append", default=[], choices=BASE["HOSTS"])
    parser.add_argument("--table", action="store_true", help="print a Markdown table")
    args = parser.parse_args(argv)
    try:
        reports = [
            json.loads(path.read_bytes(), object_pairs_hook=BASE["unique"]) for path in args.reports
        ]
        result = compare(reports, args.pending)
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print(f"SDK device conformance failed: {error}", file=sys.stderr)
        return 1
    sys.stdout.write(table(result, reports) if args.table else json.dumps(result, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
