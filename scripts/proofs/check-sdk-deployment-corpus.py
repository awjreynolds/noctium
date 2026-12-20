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
SAMPLE_REPORT = HERE.parents[1] / "docs/development/sdk-initializer-deployment.json"
SAMPLE_REPORT_SHA256 = "ffc55858ec8e59f4fa09769cf59b9414cc3936a422d0d3e041dda25ebcb9c7bc"
require, digest = SAMPLE["require"], SAMPLE["digest"]
safe_artifact = SAMPLE["ART"]["safe_artifact"]
strict_json = SAMPLE["ART"]["strict_json"]

expected_deploy = runpy.run_path(str(HERE / "sdk-deployment-oracle.py"))["expected_deploy"]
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
            require(tagged == expected_deploy(seed, samples[0]),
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


def report(corpus: Path, frames: Path, actions: Path) -> dict:
    raw_report = SAMPLE_REPORT.read_bytes()
    sample_report_hash = digest(raw_report)
    require(sample_report_hash == SAMPLE_REPORT_SHA256,
            "Pinned SDK sample deployment report differs")
    pinned = strict_json(raw_report, "SDK sample deployment report")
    frame_report = SAMPLE["check_frames"](frames)
    require(frame_report == pinned["typescriptFrames"], "Pinned SDK constructor frames differ")
    samples = check_samples(actions, pinned)
    return {
        "schemaVersion": 1,
        "operation": pinned["operation"],
        **check_corpus(corpus, samples),
        "sampleReportSha256": sample_report_hash,
        "framesSha256": frame_report["sha256"],
        "releaseCredit": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("corpus", "frames", "actions"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path, help="compare fresh results to a retained evidence file")
    args = parser.parse_args()
    try:
        result = report(args.corpus, args.frames, args.actions)
        data = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
        if args.verify:
            require(args.verify.read_bytes() == data, "Retained SDK deployment corpus evidence differs")
        if args.output:
            with args.output.open("xb") as output:
                output.write(data)
        else:
            print(data.decode(), end="")
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
