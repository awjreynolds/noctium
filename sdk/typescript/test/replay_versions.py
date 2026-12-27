"""Capture public replay tool versions. Use the qualification digest to pin one run.

These probes describe the replay environment. An installed archive can have
been compiled elsewhere. Its provenance and ABI are separate evidence.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
BIN = ROOT / "sdk/typescript/node_modules/.bin"
# Match lean-toolchain, runtime/{rust-toolchain.toml,web/Cargo.toml} and
# sdk/typescript/package-lock.json. Historical checks need no installed tools.
PINNED = {"lean": "4.35.0", "rustc": "1.100.0", "cargo": "1.100.0",
          "wasmBindgen": "0.2.130", "typescript": "5.9.3", "esbuild": "0.28.2"}
PART = r"(?:0|[1-9][0-9]{0,7})"
VERSION = rf"{PART}\.{PART}\.{PART}"
CHROME = rf"{VERSION}\.{PART}"


def validate_versions(value):
    """Validate the closed public schema offline. The outer SHA pins unpinned tool patches."""
    fields = {"scope", "node", "platform", "arch", "npm", "chrome", "python", *PINNED}
    def require(condition, reason):
        if not condition:
            raise ValueError(f"invalid SDK replay tool versions: {reason}")

    require(type(value) is dict and value.keys() == fields, "fields")
    for name in sorted(fields):
        require(type(value[name]) is str, f"{name} type")
    require(value["scope"] == "replay-environment", "scope")
    require(value["platform"] in ("darwin", "linux"), "platform")
    require(value["arch"] in ("arm64", "x64"), "arch")
    for name, version in PINNED.items():
        require(value[name] == version, name)
    require(re.fullmatch(rf"24\.{PART}\.{PART}", value["node"]), "node")
    require(re.fullmatch(VERSION, value["npm"]), "npm")
    require(re.fullmatch(CHROME, value["chrome"]), "chrome")
    require(re.fullmatch(rf"3\.{PART}\.{PART}", value["python"]), "python")
    require(int(value["python"].split(".")[1]) >= 11, "python minimum")
    return value


def _probe(tool, command, pattern):
    # Never forward paths, arbitrary command output or the process environment.
    try:
        raw = subprocess.run(command, cwd=ROOT, capture_output=True, check=True, timeout=20).stdout
        match = re.fullmatch(pattern, raw.decode("ascii").strip())
    except (OSError, ValueError, subprocess.SubprocessError):
        match = None
    if not match:
        raise ValueError(f"unavailable or invalid SDK replay tool: {tool}")
    return match.groups()


def capture_versions():
    chrome = os.environ.get("CHROME", "")
    if not Path(chrome).is_absolute():
        raise ValueError("expected absolute CHROME path")
    versions = capture_non_browser_versions()
    versions["chrome"], = _probe("chrome", [chrome, "--version"], rf"Google Chrome(?: for Testing)? ({CHROME})")
    return validate_versions(versions)


def capture_non_browser_versions():
    """Collect tool identities without executing a browser."""
    node, platform, arch = _probe("node", ["node", "-p",
        "[process.versions.node, process.platform, process.arch].join(' ')"],
        rf"({VERSION}) (darwin|linux) (arm64|x64)")
    versions = {"scope": "replay-environment", "node": node, "platform": platform, "arch": arch,
                "python": ".".join(map(str, sys.version_info[:3]))}
    commands = {
        "npm": (["npm"], rf"({VERSION})"),
        "lean": (["lean"], rf"Lean \(version ({VERSION}), [^\r\n()]+\)"),
        "wasmBindgen": (["wasm-bindgen"], rf"wasm-bindgen ({VERSION})"),
        "typescript": ([BIN / "tsc"], rf"Version ({VERSION})"),
        "esbuild": ([BIN / "esbuild"], rf"({VERSION})"),
    }
    for name in ("cargo", "rustc"):
        commands[name] = ([name, "+" + PINNED[name]], rf"{name} ({VERSION}) \([a-f0-9]+ [0-9-]+\)")
    for name, (command, pattern) in commands.items():
        versions[name], = _probe(name, [*command, "--version"], pattern)
    return versions


if __name__ == "__main__":
    print(json.dumps(capture_versions(), sort_keys=True))
