"""Check every kept ScalarWitness run that counts as evidence.

Each run must be signed by the run part of the review. An unsigned or missing run is an error.
--candidate reads the same files before they are signed, then fails: they are no evidence yet.
"""
import argparse
import json
from pathlib import Path
import runpy
import sys

import scalar_review

PROOFS = scalar_review.ROOT / "scripts/proofs"
NATIVE = runpy.run_path(str(PROOFS / "check-native-k7-audit.py"))
PUBLICATION = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))
SHARED = {"manifestSha256": "manifestSha256", "impactSha256": "planSha256"}
require = PUBLICATION["require"]


def candidate(run):
    """Return the file of a run that nobody has signed yet."""
    path = scalar_review.ROOT / scalar_review.RUNS[run]
    if not path.is_file():
        raise ValueError(f"no run yet: {scalar_review.RUNS[run]} is missing")
    return path.read_bytes()


def host_chains(summary):
    """Join each deployment to both calls on its contract."""
    return [{**pair, "secondCall": summary["followupReceipts"][scenario][host]}
            for scenario, hosts in summary["publicReceipts"].items() for host, pair in hosts.items()]


def compare(directory, identity, read, packages):
    """Check all runs against one program, then against each other."""
    hosts = json.loads(read("hosts"), object_pairs_hook=NATIVE["FINALITY"]["unique"])
    PUBLICATION["check_publication"](directory, hosts)
    require(all(identity[name] == hosts["operationProfile"][field] for name, field in SHARED.items()),
            "the SDK and native runs used different programs")
    chains = host_chains(hosts)
    for run in packages:
        chains += NATIVE["review"](read(run), run, identity).values()
    return NATIVE["distinct"](chains)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path, help="proof report directory")
    parser.add_argument("--candidate", action="store_true", help="check runs before they are signed, then fail")
    args = parser.parse_args()
    try:
        counts = compare(args.directory, NATIVE["current_subject"](),
                         candidate if args.candidate else scalar_review.signed_run,
                         NATIVE["PACKAGES"].keys() - scalar_review.PAUSED_RUNS)
    except (OSError, ValueError, KeyError, TypeError) as error:
        sys.exit(f"ScalarWitness runs refused: {error}")
    print(json.dumps(dict(counts, runs=scalar_review.run_states(), releaseApproved=False), sort_keys=True))
    if args.candidate:
        sys.exit("run part not signed: these runs are no evidence")


if __name__ == "__main__":
    main()
