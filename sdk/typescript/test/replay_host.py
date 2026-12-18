"""Run a local qualification worker without forwarding native diagnostics."""
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[3]


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("ambiguous worker record")
    return result


def replay(args, **env):
    # Native providers may write arbitrary diagnostics outside the JS reporters.
    host = "node" if env else "browser"
    try:
        result = subprocess.run(
            args, cwd=root, env={**os.environ, **env}, check=True,
            capture_output=True, timeout=480,
        )
        return json.loads(result.stdout, object_pairs_hook=unique)
    except subprocess.CalledProcessError as error:
        stage = re.fullmatch(rb"(?:node|browser)_(setup|deployment|witness|signing|submission|finality|conflict|recovery|retry|worker)_failed",
                             error.stderr.strip())
        label = stage[1].decode() if stage else "worker"
        raise RuntimeError(f"{host} {label} failed") from None
    except (OSError, subprocess.TimeoutExpired, ValueError, RecursionError):
        raise RuntimeError(f"{host} replay unavailable or malformed") from None
