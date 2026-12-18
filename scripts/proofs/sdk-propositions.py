"""Display exact SDK theorem statements from pinned development reports offline."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REPORTS = ROOT / "docs/development"
GROUPS = ("boundaries", "supplement")


def inventory(directory=REPORTS):
    rows = {}
    for group in GROUPS:
        pins = runpy.run_path(str(HERE / f"check-sdk-{group}.py"))
        path = directory / f"sdk-{group}.json"
        raw = path.read_bytes()
        if hashlib.sha256(raw).hexdigest() != pins["REPORT"]:
            raise ValueError(f"{path.name} differs from the kernel replay pin")
        for row in json.loads(raw)["evidence"]:
            name = row["declaration"]
            if name in rows:
                raise ValueError(f"duplicate SDK theorem {name}")
            source = "proofs/" + name.split(".")[1] + ".lean"
            if not (ROOT / source).is_file():
                raise ValueError(f"missing source {source}")
            rows[name] = dict(row, source=source, group=group, reportSha256=pins["REPORT"],
                              modelSha256=pins["MODEL"], proofExportSha256=pins["PROOFS"])
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--declaration")
    choice.add_argument("--channel")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    rows = [row for name, row in inventory().items()
            if (args.declaration is None or name == args.declaration)
            and (args.channel is None or row["channel"] == args.channel)]
    if not rows:
        parser.error("no exact match in the pinned SDK reports")
    if args.json:
        print(json.dumps({"schemaVersion": 1, "scope": "sdk-development", "evidence": rows},
                         ensure_ascii=False, sort_keys=True))
        return
    print("SDK development evidence. Offline digest check only.")
    for row in rows:
        print(f'\n{row["declaration"]} ({row["channel"]}, {row["group"]})')
        print(row["source"])
        print(row["proposition"])
        print("Kernel axioms", ", ".join(row["axioms"]) or "none")


if __name__ == "__main__":
    main()
