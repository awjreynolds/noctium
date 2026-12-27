"""Select checkout-local Cargo output and enforce the runtime profile for evidence."""

import os
from pathlib import Path
import sys
import tomllib

DEFAULT = "NOCTIUM_DEFAULT_CARGO_TARGET"


def check_runtime_profile(env=os.environ):
    manifest = Path(__file__).resolve().parents[1] / "runtime/Cargo.toml"
    with manifest.open("rb") as stream:
        profiles = tomllib.load(stream)["profile"]
    dev = profiles["dev"]
    defaults = {"CARGO_INCREMENTAL": str(int(dev["incremental"])),
                "CARGO_PROFILE_DEV_DEBUG": str(dev["debug"]),
                "CARGO_PROFILE_TEST_DEBUG": str(profiles.get("test", {}).get("debug", dev["debug"]))}
    for name, value in env.items():
        profile = name.startswith("CARGO_PROFILE_") or name in ("CARGO_INCREMENTAL", "CARGO_BUILD_INCREMENTAL")
        flags = name == "RUSTFLAGS" or (name.startswith("CARGO_") and name.endswith("_RUSTFLAGS"))
        if (profile and value != defaults.get(name)) or (flags and value.strip()):
            raise ValueError(f"unset {name} for evidence builds using runtime/Cargo.toml")


def use_checkout_target(root, env=os.environ):
    """Set CARGO_TARGET_DIR to the target of this checkout unless the caller named one."""
    check_runtime_profile(env)
    if env.get("CARGO_TARGET_DIR", "") in ("", env.get(DEFAULT, "")):
        env[DEFAULT] = env["CARGO_TARGET_DIR"] = str(Path(root) / "runtime/target")
    return Path(env["CARGO_TARGET_DIR"])


if __name__ == "__main__":
    try:
        check_runtime_profile()
    except ValueError as error:
        sys.exit(str(error))
