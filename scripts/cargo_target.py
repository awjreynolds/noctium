"""Choose the Cargo target for one checkout, by the rule in scripts/cargo-target.sh."""

import os
from pathlib import Path

DEFAULT = "NOCTIUM_DEFAULT_CARGO_TARGET"


def use_checkout_target(root, env=os.environ):
    """Set CARGO_TARGET_DIR to the target of this checkout unless the caller named one."""
    if env.get("CARGO_TARGET_DIR", "") in ("", env.get(DEFAULT, "")):
        env[DEFAULT] = env["CARGO_TARGET_DIR"] = str(Path(root) / "runtime/target")
    return Path(env["CARGO_TARGET_DIR"])
