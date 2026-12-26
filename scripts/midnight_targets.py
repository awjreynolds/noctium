"""Name the target of midnight-releases.json and the target of the records from before it."""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any, NamedTuple

ROOT = Path(__file__).resolve().parents[1]
RELEASES_PATH = ROOT / "midnight-releases.json"


class Target(NamedTuple):
    """A published pair of ledger and ZKIR releases, with the commit of the ZKIR release."""

    ledger: str
    zkir: str
    zkir_commit: str

    @property
    def name(self) -> str:
        return f"midnight-ledger-{self.ledger.split('.')[0]}-zkir-{self.zkir}"

    @property
    def profile_path(self) -> str:
        return f"profiles/{self.name}-target.json"

    @property
    def ir_version(self) -> dict[str, int]:
        major, minor = self.zkir.split(".")[:2]
        return {"major": int(major), "minor": int(minor)}

    def names_profile(self, profile: dict[str, Any]) -> bool:
        """Tell whether a target profile has exactly this name, these releases and this commit."""
        source = profile.get("nativeSource")
        return (isinstance(source, dict)
                and profile.get("name") == self.name
                and profile.get("ledger") == self.ledger
                and profile.get("zkir") == self.zkir
                and source.get("revision") == self.zkir_commit)


def listed_target(data: dict[str, Any]) -> Target:
    """Return the ledger and ZKIR releases that a release list names."""
    releases = {release["name"]: release for release in data["releases"]}
    zkir = releases["zkir"]
    return Target(releases["ledger"]["version"], zkir["version"], zkir["commit"])


CURRENT = listed_target(json.loads(RELEASES_PATH.read_bytes()))
LEDGER_9_RUNS = Target("9.1.0.1", "3.2.1", "7a51b3385bbf4bce3604df87a7c70867c9ab43c0")
