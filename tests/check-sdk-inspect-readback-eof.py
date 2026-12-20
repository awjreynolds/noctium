"""Require the generated inspection readback CLI to reject extra canonical rows."""
import argparse
from pathlib import Path
from shutil import copyfileobj
import subprocess
from tempfile import TemporaryDirectory


DRIVER = Path(__file__).resolve().parents[1] / "scripts/proofs/sdk-inspect-readback.mjs"


def append_first_row(source, destination):
    with source.open("rb") as original, destination.open("wb") as extra:
        first = original.readline(256)
        if not first.endswith(b"\n"):
            raise SystemExit(f"Missing canonical first row in {source}")
        extra.write(first)
        copyfileobj(original, extra)
        extra.write(first)


def check_rejected(binding, frames, results, diagnostic):
    run = subprocess.run(["node", DRIVER, binding, frames, results],
                         capture_output=True, text=True, timeout=180)
    if run.returncode == 0:
        raise SystemExit(f"Expected rejection with '{diagnostic}', but the CLI succeeded")
    if f"AssertionError [ERR_ASSERTION]: {diagnostic}" not in run.stderr.splitlines():
        raise SystemExit(f"Expected '{diagnostic}', got Node exit {run.returncode}\n{run.stderr[:1000]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("binding", type=Path, metavar="BINDING_PATH")
    parser.add_argument("frames", type=Path, metavar="INSPECTION_FRAMES")
    parser.add_argument("results", type=Path, metavar="RESULTS")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="nightlean-inspect-eof-") as directory:
        extra_frames = Path(directory) / "inspection.ndjson"
        append_first_row(args.frames, extra_frames)
        check_rejected(args.binding, extra_frames, args.results, "Unexpected extra inspection frame")

        extra_results = Path(directory) / "results.ndjson"
        append_first_row(args.results, extra_results)
        check_rejected(args.binding, args.frames, extra_results, "Unexpected extra native result")


if __name__ == "__main__":
    main()
