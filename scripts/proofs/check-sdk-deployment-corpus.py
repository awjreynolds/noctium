#!/usr/bin/env python3
"""Check the exhaustive public SDK initializer deployment corpus."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import struct

HERE = Path(__file__).resolve().parent
SAMPLE = runpy.run_path(str(HERE / "check-sdk-initializer-deployment.py"))
RUN = runpy.run_path(str(HERE.parent / "run_identity.py"))
SAMPLE_REPORT = HERE.parents[1] / "docs/development/sdk-initializer-deployment.json"
SAMPLE_REPORT_SHA256 = runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-deployment")["sdk-initializer-deployment"]
require, digest = SAMPLE["require"], SAMPLE["digest"]
safe_artifact = SAMPLE["ART"]["safe_artifact"]
strict_json = SAMPLE["ART"]["strict_json"]

ORACLE = runpy.run_path(str(HERE / "sdk-deployment-oracle.py"))
expected_deploy, fixture_verifier = ORACLE["expected_deploy"], ORACLE["fixture_verifier"]
COUNT = 1 << 16
RECORD_HEADER = struct.Struct("<HI")
MIN_DEPLOY_BYTES = 1500
MAX_DEPLOY_BYTES = 1600


def check_samples(actions: Path, pinned: dict) -> dict[int, bytes]:
    cases = pinned["taggedDeployActions"]["cases"]
    names = {f"{seed}.deploy.bin" for seed in SAMPLE["SEEDS"]}
    require({path.name for path in actions.iterdir()} == names,
            "SDK constructor deployment file inventory mismatch")
    samples = {}
    for seed, case in zip(SAMPLE["SEEDS"], cases, strict=True):
        _, tagged = safe_artifact(actions, f"{seed}.deploy.bin", "deployment")
        require(case["seedValue"] == str(seed)
                and len(tagged) == case["taggedDeployBytes"]
                and digest(tagged) == case["taggedDeploySha256"] == case["contractAddress"],
                f"Pinned SDK sample deployment mismatch for seed {seed}")
        samples[seed] = tagged
    return samples


def check_corpus(corpus: Path, samples: dict[int, bytes]) -> dict:
    verifier = fixture_verifier(samples[0], SAMPLE["INSPECT_VERIFIER"])
    corpus_hash = hashlib.sha256()
    address_hash = hashlib.sha256()
    addresses = set()
    with corpus.open("rb") as stream:
        for seed in range(COUNT):
            header = stream.read(RECORD_HEADER.size)
            require(len(header) == RECORD_HEADER.size,
                    f"Truncated deployment record header for seed {seed}")
            record_seed, length = RECORD_HEADER.unpack(header)
            require(record_seed == seed, f"Unexpected deployment seed {record_seed}, expected {seed}")
            require(MIN_DEPLOY_BYTES <= length <= MAX_DEPLOY_BYTES,
                    f"Deployment length out of bounds for seed {seed}: {length}")
            tagged = stream.read(length)
            require(len(tagged) == length, f"Truncated tagged deployment for seed {seed}")
            if seed in samples:
                require(tagged == samples[seed], f"Sample deployment bytes differ for seed {seed}")

            address = hashlib.sha256(tagged).digest()
            require(address not in addresses, f"Duplicate deployment address for seed {seed}")
            require(tagged == expected_deploy(seed, verifier),
                    f"Independent deployment bytes differ for seed {seed}")
            addresses.add(address)
            corpus_hash.update(header)
            corpus_hash.update(tagged)
            address_hash.update(address)
        require(not stream.read(1), "Unexpected data after the final SDK deployment record")
    return {
        "count": COUNT,
        "corpusSha256": corpus_hash.hexdigest(),
        "addressCorpusSha256": address_hash.hexdigest(),
    }


def report(corpus: Path, frames: Path, actions: Path, sample_report: Path) -> dict:
    commit = RUN["committed_head"](HERE.parents[1])
    raw_report = sample_report.read_bytes()
    pinned = strict_json(raw_report, "SDK sample deployment report")
    frame_report = SAMPLE["check_frames"](frames)
    require(frame_report == pinned["typescriptFrames"], "Pinned SDK constructor frames differ")
    samples = check_samples(actions, pinned)
    checked = check_corpus(corpus, samples)
    require(RUN["committed_head"](HERE.parents[1]) == commit, "the checkout changed during the corpus check")
    return {
        "schemaVersion": 2,
        "commit": commit,
        "operation": pinned["operation"],
        **checked,
        "sampleReportSha256": digest(raw_report),
        "framesSha256": frame_report["sha256"],
        "releaseCredit": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("corpus", "frames", "actions"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path, help="compare fresh results to a retained evidence file")
    parser.add_argument("--sample-report", type=Path, default=SAMPLE_REPORT,
                        help="new deployment report of the same run, which must equal the retained one")
    args = parser.parse_args()
    try:
        result = report(args.corpus, args.frames, args.actions, args.sample_report)
        data = RUN["render"](result)
        if args.output:
            with args.output.open("xb") as output:
                output.write(data)
        else:
            print(data.decode(), end="")
        require(result["sampleReportSha256"] == SAMPLE_REPORT_SHA256,
                "Pinned SDK sample deployment report differs")
        if args.verify:
            RUN["same_values"]("the new deployment corpus report", result, json.loads(RUN["read"](args.verify)))
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
