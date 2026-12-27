import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
KEEP = ROOT / "scripts/evidence-keep.json"
GRAPH = ROOT / "scripts/evidence-graph.json"


def assignments(groups, graph):
    paths = [path for names in groups.values() for path in names]
    if len(paths) != 1335 or len(set(paths)) != len(paths):
        raise ValueError("expected 1335 distinct KEEP entries")
    owners = {path: name for name, step in graph.items() for path in step["outputs"]}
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
    return {"revision": revision, "records": records}


def verify(expected, review):
    if (not isinstance(review, dict) or not isinstance(review.get("reviewer"), str)
            or not review["reviewer"].strip() or review != {
                **expected, "reviewer": review["reviewer"], "decision": "approved"}):
        raise ValueError("review must approve this revision and every KEEP path, owner and digest")


def main(work, answer):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    expected = inventory(ROOT, json.loads(KEEP.read_bytes()), json.loads(GRAPH.read_bytes()), revision)
    candidate = work / "keep.json"
    candidate.write_text(json.dumps(expected, indent=2, sort_keys=True) + "\n")
    if not answer:
        print(f"Independent review required for {candidate}")
        return 78
    verify(expected, json.loads(Path(answer).read_bytes()))
    print(f"Reviewed {len(expected['records'])} KEEP records at {revision}")
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]), sys.argv[2]))
