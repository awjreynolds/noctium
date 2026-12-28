import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import sys
import time

REPLAY = runpy.run_path(str(Path(__file__).with_name("replay-native-220.py")))
TIMEOUT = "R15 timed out waiting for native row review"


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError("expected regular native review input")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def request(work, revision):
    if REPLAY["committed_revision"]() != revision:
        raise ValueError("native replay revision changed")
    inventory = REPLAY["Inventory"]()
    outcomes, states = REPLAY["all_states"](inventory)
    if len(states) != 220 or not all(row["ok"] for row in outcomes.values()):
        raise ValueError("native matrix did not complete")
    rows = {key: digest(REPLAY["row_path"](key)) for key in states}
    return dict(step="R15", session=os.environ["NOCTIUM_REFRESH_SESSION"], run=work.name,
                revision=revision, register=digest(REPLAY["TABLE"]), rows=rows,
                eligible=sorted(key for key, state in states.items() if state.get("awaitsReader")))


def approved(path, expected, pin):
    if digest(path) != pin:
        raise ValueError("native review changed after completion")
    reviews = REPLAY["load_reviews"](path, REPLAY["Inventory"](), expected["revision"])
    if not reviews or reviews.keys() - set(expected["eligible"]) or digest(path) != pin:
        raise ValueError("expected reviewed open rows from the completed matrix")
    return pin


def completed(path, request_pin):
    marker = path.with_name(path.name + ".complete")
    if marker.is_symlink():
        raise ValueError("expected regular native review completion file")
    if not marker.is_file():
        return None
    raw = marker.read_bytes()
    match = re.fullmatch(rb"([0-9a-f]{64}) ([0-9a-f]{64})\n", raw)
    if not match or match[1].decode() != request_pin or not path.is_file():
        return None
    pin = digest(path)
    if match[2].decode() == pin:
        return pin


def wait_for(path, request_pin, deadline):
    while time.monotonic() < deadline:
        if pin := completed(path, request_pin):
            return pin
        time.sleep(2)
    return None


def main(work, revision):
    expected = request(work, revision)
    folder = work / "review-pins"
    folder.mkdir(exist_ok=True)
    snapshot = folder / "request.json"
    snapshot.write_text(json.dumps(expected, indent=2, sort_keys=True) + "\n")
    original = digest(snapshot)
    print("REVIEW native rows", work.name, flush=True)
    if not os.getenv("NATIVE_REVIEWS"):
        return 78
    path = Path(os.environ["NATIVE_REVIEWS"])
    if os.getenv("NOCTIUM_WAIT_FOR_NATIVE_REVIEW") == "1":
        pin = wait_for(path, original, time.monotonic() + 4 * 3600)
        if not pin:
            print(TIMEOUT, flush=True)
            return 78
    elif not (pin := completed(path, original)):
        return 78
    if request(work, revision) != expected or digest(snapshot) != original:
        raise ValueError("changed native replay during review")
    approved(path, expected, pin)
    (work / "reviews.sha256").write_text(pin + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]), sys.argv[2]))
