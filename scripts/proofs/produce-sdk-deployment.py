import json
from pathlib import Path
import runpy
import sys

CORPUS = runpy.run_path(str(Path(__file__).with_name("check-sdk-deployment-corpus.py")))


def produce(registry, artifacts, frames, actions, corpus, work):
    sample = CORPUS["SAMPLE"]["report"](registry, artifacts, frames, actions)
    path = work / "report.json"
    raw = (json.dumps(sample, indent=2, sort_keys=True) + "\n").encode()
    with path.open("xb") as stream:
        stream.write(raw)
    checked = CORPUS["report"](corpus, frames, actions, path)
    if checked["sampleReportSha256"] != CORPUS["digest"](raw) or path.read_bytes() != raw:
        raise ValueError("SDK deployment sample changed during corpus replay")
    with (work / "corpus.json").open("xb") as stream:
        stream.write(CORPUS["RUN"]["render"](checked))


if __name__ == "__main__":
    produce(*map(Path, sys.argv[1:]))
