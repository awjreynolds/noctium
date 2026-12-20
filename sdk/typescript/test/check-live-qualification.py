"""Exercise the live policy gate against copies of the prepared public proof inputs."""
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
from unittest.mock import patch

from replay_qualification import COVERAGE, verify_qualification


def expect_refusal(work, label):
    try:
        verify_qualification(work)
    except ValueError:
        return
    raise AssertionError(f"accepted changed qualification input {label}")


def check(source):
    operation = verify_qualification(source)
    files = [
        "sdk-policy", "sdk-coverage.json", "sdk-boundaries.json", "sdk-registry.json",
        "lean-registry.json", "operation.json", COVERAGE["OP"] + ".ts",
    ]
    with tempfile.TemporaryDirectory(dir=source, prefix="policy-check-") as temp:
        work = Path(temp)
        for name in files:
            shutil.copyfile(source / name, work / name)
        for directory in ("compiled", "ctor", "scalar-profile"):
            shutil.copytree(source / directory, work / directory)
        if verify_qualification(work) != operation:
            raise AssertionError("qualification copy changed operation")

        # Alter only the copy. Never write to the prepared ledger inputs.
        paths = files + ["compiled/TypedWitness.PairWitness.claim.impact.json",
                         "ctor/ConstructorPreflight.inspect.impact.json",
                         "scalar-profile/sdk-registry.json", "scalar-profile/sdk-scalar-matrix.tsv"]
        for directory in COVERAGE["REPORT_DIRS"].values():
            paths.extend(str(Path("scalar-profile") / directory / ("proof-profile." + ext))
                         for ext in ("json", "md"))
        for name in paths:
            path = work / name
            data = path.read_bytes()
            if name == "sdk-policy":
                other = "sdk-strict-v1" if data == b"sdk-development-v1\n" else "sdk-development-v1"
                path.write_text(other + "\n")
            elif name == "lean-registry.json":
                # This is decoded source inventory, so change a declaration, not whitespace.
                registry = json.loads(data)
                registry["ConstructorPreflight"][0]["constructor"] = False
                path.write_text(json.dumps(registry))
            else:
                path.write_bytes(data + b" ")
            expect_refusal(work, name)
            path.write_bytes(data)
        # A complete archived set still passes offline review. Exercise the live-only gate.
        readbacks = [(work / "scalar-profile" / Path(spec["RUNTIME"]).name,
                      COVERAGE["SDK"]["ROOT"] / spec["RUNTIME"]) for spec in COVERAGE["READBACKS"]]
        extra = work / "scalar-profile/sdk-spare-readback.json"
        with extra.open("xb") as stream:
            stream.write(readbacks[0][0].read_bytes())
        expect_refusal(work, "unexpected native readback")
        extra.unlink()
        originals = {path: path.read_bytes() for path, _ in readbacks}
        try:
            for path, retained in readbacks:
                path.write_bytes(retained.read_bytes())
            COVERAGE["review"](work / "scalar-profile")
            expect_refusal(work, "historical readbacks in a current build")
            for path, _ in readbacks:
                path.unlink()
            expect_refusal(work, "missing native readbacks")
        finally:
            for path, raw in originals.items():
                path.write_bytes(raw)
        if verify_qualification(work) != operation:
            raise AssertionError("restored qualification changed operation")
        with patch.dict(os.environ, NOCTIUM_SDK_POLICY="sdk-strict-v1"):
            (work / "sdk-policy").write_text("sdk-strict-v1\n")
            if any(COVERAGE["gaps"](COVERAGE["review"](work / "scalar-profile"))):
                expect_refusal(work, "strict policy with missing evidence")
    if verify_qualification(source) != operation:
        raise AssertionError("prepared operation changed during controls")
    print(f"Checked the prepared SDK policy and refused {len(paths)} altered inputs and three invalid readback sets.")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve(strict=True))
