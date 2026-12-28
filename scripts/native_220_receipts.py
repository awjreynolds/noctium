"""Compare artifact digests in cited receipts with output of the current compiler."""
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

from midnight_targets import CURRENT
from compiler_identity import compiler_digest
import live_execution

REPLAYED = "replayed on current source"
IDENTICAL = "receipts match identical artifacts"
STALE = "stale, needs a new receipt"
FAILED = "failed on current source"
LIVE_RECIPES = json.loads((Path(__file__).resolve().parents[1] /
                           "docs/compatibility/native-live-recipes.json").read_bytes())
COIN_RECORD = "docs/development/coin-claims-localnet-receipt-v2.json"
LIVE_NAME = re.compile(r"localnet|funded")
LIVE_KEY = re.compile(r"block_?hash|extrinsic|finali[sz]ed|deployment", re.I)
ARTIFACT_KEY = re.compile(r"zkir|impact|plan|circuit", re.I)
OTHER_KEY = re.compile(
    r"(?<![a-z])(?:compact|binary|executable|profile|param(?:eters?|s)?|bzkir|prover|verifier|"
    r"transcript|script|cli|tools?)(?![a-z])",
    re.I)
BUNDLE_KEY = re.compile(r"manifest", re.I)
DIGEST = re.compile(r"[0-9a-f]{64}")


def digest_content(path):
    """Digest a file or the names in a directory. Return None when there is neither."""
    if path.is_dir():
        content = json.dumps(sorted(p.name for p in path.iterdir())).encode()
    elif path.exists():
        content = path.read_bytes()
    else:
        return None
    return hashlib.sha256(content).hexdigest()


def walk(value, path=()):
    """Yield every (key path, leaf) below a JSON value. An artifact entry adds its role."""
    if isinstance(value, dict):
        role = value.get("role")
        for key, item in value.items():
            yield from walk(item, (*path, role, key) if isinstance(role, str) else (*path, key))
    elif isinstance(value, list):
        for index, item in enumerate(value):
            yield from walk(item, (*path, str(index)))
    else:
        yield ".".join(path), value


def is_live(name, receipt):
    """A live receipt describes transactions on a network, which a local replay cannot repeat."""
    return name in LIVE_RECIPES or "transactions" in receipt or bool(LIVE_NAME.search(name)) or any(
        LIVE_KEY.search(path) for path, _ in walk(receipt))


def invalid_run(name, receipt, live):
    if live and receipt.get("target") != CURRENT.name:
        return "missing or different live target"
    for key in ("target", "profile"):
        if key in receipt and receipt[key] != CURRENT.name:
            return "different target"
    for path, value in walk(receipt):
        key = path.split(".")[-1]
        if (key in ("status", "outcome") and value in ("failed", "needs evidence")
                or key == "exactPredictedStateAccepted" and value is not True
                or key == "state" and value == "mismatch"):
            return f"unsuccessful {path}"
    if not live:
        return None
    rows = receipt.get("transactions")
    if not isinstance(rows, list) or not rows:
        return "missing finalized transactions"
    for row in rows:
        if not (isinstance(row, dict) and row.get("outcome") in ("TxApplied", "TxPartialSuccess")
                and DIGEST.fullmatch(str(row.get("transactionId")))
                and DIGEST.fullmatch(str(row.get("blockHash")))
                and type(row.get("height")) is int and row["height"] > 0):
            return "invalid finalized transaction"
    partial = sum(row["outcome"] == "TxPartialSuccess" for row in rows)
    if partial != LIVE_RECIPES.get(name, {}).get("partial", 0):
        return "unexpected partial transaction count"
    return None


def check_execution(root, name, match, proof=None, runner=None):
    if name == COIN_RECORD and match["state"] == "identical":
        from localnet10.coin_citations import INPUTS, SOURCE, verified
        try:
            if runner is not None:
                from localnet10.coin_readiness import checkout_inputs
                proof = json.loads((root / INPUTS).read_bytes(), object_pairs_hook=live_execution.unique)
                parameters = Path(os.environ.get("NOCTIUM_L10_PROOF_CACHE", Path(os.environ.get("NOCTIUM_CHECKOUT", root)) / "build/verified-params"))
                if any(proof[key] != value for key, value in checkout_inputs(root, parameters).items()):
                    raise ValueError("coin checkout inputs changed")
            verified(load(root, name), proof, compiler_digest(root, "HEAD", SOURCE))
        except (AttributeError, KeyError, OSError, TypeError, ValueError, subprocess.SubprocessError):
            return match | {"state": "missing or stale coin execution inputs"}
        return match | {"execution": proof}
    if name not in LIVE_RECIPES or match["state"] != "identical":
        return match
    recipe = LIVE_RECIPES[name]
    compiler = compiler_digest(root, "HEAD", *live_execution.contract_sources(recipe))
    if runner is not None:
        proof = live_execution.current_authorization(root, name, recipe, compiler, runner)
    else:
        proof = live_execution.authorization(root, name, recipe, compiler, proof)
    if proof is None:
        return match | {"state": "missing or stale execution inputs"}
    return match | {"execution": proof}


def compare(name, receipt, emitted, check=None):
    """Match a receipt's artifact digests against current output.

    `emitted` maps each digest to the source and file that produce it now. A receipt is
    identical only when it records at least one artifact and current output has them all. A
    live receipt must also name a circuit and a plan for every bundle that it lists.
    `check` names the row check that reproduces a local receipt's artifacts itself.
    """
    matched, unmatched = {}, []
    for path, leaf in walk(receipt):
        if not isinstance(leaf, str) or not DIGEST.fullmatch(leaf):
            continue
        if leaf in emitted:
            matched[leaf] = emitted[leaf]
        elif ARTIFACT_KEY.search(path) and not OTHER_KEY.search(re.sub(r"([a-z0-9])([A-Z])", r"\1.\2", path)):
            unmatched.append(path)
    live = is_live(name, receipt)
    state = "different" if unmatched else "identical" if matched else "no artifact digest"
    if live and state == "identical" and not covers_bundles(receipt, matched):
        state = "incomplete artifact digests"
    if reason := invalid_run(name, receipt, live):
        if state == "identical" or check:
            state = reason
        check = None
    found = {"live": live, "state": state,
             "matched": dict(sorted(matched.items())), "unmatched": unmatched}
    return {**found, "reproducedBy": check} if check else found


def covers_bundles(receipt, matched):
    """Check that matched circuits and plans account for each bundle a receipt lists."""
    bundles = {leaf for path, leaf in walk(receipt) if BUNDLE_KEY.search(path)
               and isinstance(leaf, str) and DIGEST.fullmatch(leaf)}
    files = [file for _, file in matched.values()]
    found = min(sum(f.endswith(end) for f in files) for end in (".zkir", ".impact.json"))
    return found >= max(1, len(bundles))


def holds(match):
    """A receipt still counts when its artifacts are unchanged or a local check remade them."""
    return match["state"] == "identical" or (not match["live"] and "reproducedBy" in match)


def is_receipt(name):
    return name.endswith(".json") and bool(re.search(r"receipt|evidence", name))


def load(root, name):
    return json.loads((root / name).read_bytes())
