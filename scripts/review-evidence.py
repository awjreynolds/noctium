import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

import pending_evidence

ROOT = Path(__file__).resolve().parents[1]
KEEP = ROOT / "scripts/evidence-keep.json"
GRAPH = ROOT / "scripts/evidence-graph.json"
PAUSED = runpy.run_path(str(ROOT / "scripts/paused_hosts.py"))["GROUP"]
REFRESH = runpy.run_path(str(ROOT / "scripts/refresh-evidence.py"))


def assignments(groups, graph):
    paths = [path for names in groups.values() for path in names]
    if len(paths) != 1425 or len(set(paths)) != len(paths):
        raise ValueError("expected 1425 distinct KEEP entries")
    owners = {path: name for name, step in graph.items() for path in step["outputs"] if name != "R16-pending"}
    owners.update(dict.fromkeys(graph.get("R12", {}).get("prepare", []), "R12"))
    for path in groups["port"]:
        if path not in owners:
            raise ValueError(f"missing refresh owner for {path}")
    if groups["local only"] != ["docs/development/raw-claims-localnet-receipt.json"] or (
            Path(groups["local only"][0]).name not in graph["R9c-local"]["products"]):
        raise ValueError("missing local raw claims producer")
    return {path: owners.get(path, "R16-review") for path in paths}


def inventory(root, groups, graph, revision):
    owners = assignments(groups, graph)
    records = {}
    for kind, names in groups.items():
        for name in names:
            path = root / name
            owner = owners[name]
            if kind == "local only":
                owner = "R9c-local"
                path = root / "build/experiments/evidence-refresh/R9c-local.current" / path.name
            if not path.resolve().is_relative_to(root) or not path.is_file():
                raise ValueError(f"missing or external KEEP record {name}")
            records[name] = [kind, owner, hashlib.sha256(path.read_bytes()).hexdigest()]
    return {"revision": revision, "records": records, "open": open_evidence(owners, graph)}


def open_evidence(owners, graph):
    not_run = {name: step["not_run"] for name, step in graph.items() if "not_run" in step}
    waiting = REFRESH["open_checks"](graph, REFRESH["dependency_order"](graph))
    retained = {path: "not renewed" for path in PAUSED["paths"]
                if path.endswith(".json") and (ROOT / path).is_file()}
    return {"notRun": not_run, "pausedHosts": retained,
            "records": {path: owner for path, owner in owners.items() if owner in not_run},
            "steps": {name: steps for name, steps in waiting.items() if steps}}


def verify(expected, review):
    if (not isinstance(review, dict) or not isinstance(review.get("reviewer"), str)
            or not review["reviewer"].strip() or review != {
                **expected, "reviewer": review["reviewer"], "decision": "approved"}):
        raise ValueError("review must approve this revision and every KEEP path, owner, digest and open check")


def credited(expected):
    return expected["records"].keys() - expected["open"]["records"].keys() - expected["pending"].keys()


def main(work, answer):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    expected = inventory(ROOT, json.loads(KEEP.read_bytes()), json.loads(GRAPH.read_bytes()), revision)
    expected["pending"] = pending_evidence.check(ROOT)
    candidate = work / "keep.json"
    candidate.write_text(json.dumps(expected, indent=2, sort_keys=True) + "\n")
    if not answer:
        print(f"Independent review required for {candidate}")
        return 78
    verify(expected, json.loads(Path(answer).read_bytes()))
    still_open = expected["open"]
    accepted = credited(expected)
    for path, item in sorted(expected["pending"].items()):
        print(f"open: {path} needs evidence from {item['step']}")
    print(f"Reviewed {len(accepted)} KEEP records at {revision}")
    for path, owner in sorted(still_open["records"].items()):
        print(f"open: {path} needs {owner}, {still_open['notRun'][owner]}")
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]), sys.argv[2]))
