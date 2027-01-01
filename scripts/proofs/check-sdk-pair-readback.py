"""Replay two distinct pair entrypoints against one ordered SDK input corpus."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAMED = runpy.run_path(str(HERE / "sdk_named_readback.py"))
ABI = runpy.run_path(str(HERE / "check-sdk-pair-abi.py"))
PROVIDER = runpy.run_path(str(HERE / "check-sdk-pair-provider.py"))
ARGUMENTS = runpy.run_path(str(HERE / "check-sdk-pair-arguments.py"))
SDK = ARGUMENTS["SDK"]
VERIFY = ABI["VERIFIER"]
FRAMES = "b5aa787d8b3c77fe398858c63184d9f634fcaeb5db5542401a1830c3722eaf23"
COUNT = 131072
OPERATIONS = {"witness": "TypedWitness.PairWitness.claim", "arguments": ARGUMENTS["OP"]}
SUPPORT = {
    "runtime/tests/sdk_pair_readback.rs": "cfb2740b3169ec8f9a0056d0ade37186a30b200682fcc3a3bac9510271385d34",
    "runtime/tests/sdk_pair_cell.rs": "d7b703084793cb9254ce85c8ce80c0488ce7512de45b561b5fbc7cf424308f02",
    "runtime/tests/common/cell_snapshot.rs": "56e6df9fc6c00465ed0094c7a9af806fb573ca947201dc3a9e0fb736ab86b440",
    "runtime/src/collection_ffi.rs": "5830dbfeea4a67f61e97bde03b2ce1583fef03a5ee7b042ff0b2e141325a6430",
    "runtime/src/collection_ffi/opaque_marker_tests.rs": "d3c103fd8c17d0834a8b1cb05096826a670ebfad5a5788cc1e18a2a3b32d82fb",
    "runtime/src/ledger_schema/record_values.rs": "6f07070d9b353c41e145a41292f42366c97d06f6a4e68a5c43850fd0e35f4a1a",
    "sdk/typescript/src/index.ts": "799bf9d01030330e8a9fc29b6c921d2d2d79eaf9dce7fba759072d8046271998",
    "scripts/proofs/build-sdk-pair-client.sh": "3b4e406a8af54824ed659ad5036afa63d69b7f0e1bfc2c5f1b9efa7b6f3cef65",
    "scripts/proofs/sdk-pair-readback.mjs": "0e32425d9a33c9714f100813285538588c5e09b86ac30d9790c6f796ee1b3776",
    **ABI["SUPPORT"], **PROVIDER["SUPPORT"],
    ABI["SOURCE"]: ABI["SOURCE_SHA256"],
    ABI["FRAME"]: ABI["FRAME_SHA256"],
    ABI["RETAINED"]: ABI["REPORT"],
    PROVIDER["SOURCE"]: PROVIDER["SOURCE_SHA256"],
    PROVIDER["RETAINED"]: PROVIDER["REPORT"],
    "scripts/proofs/SDKPairFrames.lean": "1ff6e554f652f871239a8fd15b58135291eef4a03fa8cd6aa995fdd1fdfa8e2b",
}


def profile(tag, source_pin, report_pin, proofs_pin, readback_pin):
    module = f"SDKPair{tag.title()}Conformance"
    return dict(OPERATION=OPERATIONS[tag], MODULE="proofs." + module, MODEL=VERIFY["MODEL"],
                SOURCE=f"proofs/{module}.lean", SOURCE_SHA256=source_pin,
                FRAME="contracts/WitnessSource.lean",
                FRAME_SHA256="dee7474ddda1ed747fcade43f0182bdbbaa3b28945984c487b6dd8560b1ce420",
                RETAINED=f"docs/development/sdk-pair-{tag}-conformance.json",
                REPORT=report_pin, PROOFS=proofs_pin, SUPPORT=SUPPORT,
                RUNTIME=f"docs/development/sdk-pair-{tag}-readback.json", READBACK=readback_pin,
                COUNT=COUNT)


PROFILES = {
    "witness": profile("witness",
        "b43e12b226efc5dbeb996d56af7fced246ef7fab407bda34a69171552b31a110",
        "5342f82cb6f7be4d6de1007902ab6492dd722b460961e1c3a2c67a171e26db1b",
        "b490acae7754176fa626ed059d936105fdfc6eef1debadf6872c72e2c2b65580",
        runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-readbacks")["sdk-pair-witness-readback"]),
    "arguments": profile("arguments",
        "6e20b0871fac4611d86626fab66f9c89541ede65ba068e0f36620973be788be2",
        "ca3df6b70cb687710340d98554ae4cab3e46ba0e989d78f338f67a2f9072e4d4",
        "ee608824985740c06b17005a6d6125c49db438360090091a710b868428e5fe8a",
        runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-readbacks")["sdk-pair-arguments-readback"]),
}


def check_results(path, tag):
    if tag not in OPERATIONS:
        raise ValueError("unknown pair operation")
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for expected in range(256):
            for amount in range(256):
                for flag in (0, 1):
                    result, args = b'null', b'[]'
                    if tag == "arguments":
                        result = b'{"amount":"%d"}' % expected
                        args = b'["%d","%d"]' % (amount, flag)
                    row = (b'{"expected":%d,"amount":%d,"okay":%s,"result":%s,'
                           b'"state":{"total":"%d"},"callArguments":%s}\n'
                           % (expected, amount, b'true' if flag else b'false', result, expected, args))
                    actual = stream.read(len(row))
                    if actual != row:
                        raise NAMED["row_error"](
                            actual, row, f"wrong {tag} readback at {expected}, {amount}, {flag}")
                    digest.update(actual)
        if stream.read(1):
            raise ValueError(f"extra {tag} records")
    return {"count": COUNT, "resultsSha256": digest.hexdigest()}


def check_inputs(scratch):
    raw = (scratch / "sdk-registry.json").read_bytes()
    SDK["require"](SDK["digest"](raw) == SDK["registry_pin"], "wrong pair registry")
    inventory = json.loads(raw)
    VERIFY["check"](scratch / "pair-conformance/lean.jsonl", FRAMES)
    for path, pin in SUPPORT.items():
        VERIFY["check"](ROOT / path, pin)
    artifacts = {}
    for tag, spec in PROFILES.items():
        for key, digest in (("FRAME", "FRAME_SHA256"), ("SOURCE", "SOURCE_SHA256"), ("RETAINED", "REPORT"),
                            ("RUNTIME", "READBACK")):
            VERIFY["check"](ROOT / spec[key], spec[digest])
        pins = ARGUMENTS["operation_artifacts"](inventory, spec["OPERATION"], {spec["FRAME"]: spec["FRAME_SHA256"]})
        for path, pin in pins.items():
            VERIFY["check"](scratch / "first" / path, pin)
        artifacts[tag] = pins
    return artifacts


def audit(directory, exporter):
    for tag, spec in PROFILES.items():
        VERIFY["audit_report"](directory / tag, exporter, module=spec["MODULE"],
                               stem=f"pair-{tag}-conformance", report_pin=spec["REPORT"],
                               model_pin=spec["MODEL"], proofs_pin=spec["PROOFS"])


CLIENT = {
    **NAMED["CLIENT"],
    "dist/TypedWitness.PairWitness.claim.js": "503882f84c6494a9222b3e27c51f7d0a7b7fb933a2b81a693cd89a19cc2a5820",
    "dist/TypedWitness.PairCallArguments.claim.js": "75a3d57ac0571a18fb4bb1ed166953b7b1bb0719022f73ccca918768fe0cd10c",
}
CASES = {
    "sdk_pair_readback": ["generated_pair_claims_abi_readback", "generated_pair_claims_reject_each_wrong_reply"],
    "sdk_pair_cell": ["reads_pair_claims_initial_and_written_uint8_bounds",
                      "rejects_out_of_range_uint8_and_digest_mismatches",
                      "rejects_malformed_pair_plan_bindings_and_schema_versions",
                      "collection_size_requires_schema_two_without_shared_bindings"],
}


def check_client(directory):
    for path, pin in CLIENT.items():
        VERIFY["check"](directory / "client" / path, pin)


def run_native(scratch, directory):
    bindings = [directory / "client/dist" / (op + ".js") for op in OPERATIONS.values()]
    outputs = {tag: directory / (tag + ".ndjson") for tag in OPERATIONS}
    frames = directory / "sdk.jsonl"
    check_client(directory)
    with frames.open("xb") as stream:
        subprocess.run(["node", HERE / "sdk-pair-readback.mjs", "frames", *bindings],
                       cwd=ROOT, check=True, stdout=stream, timeout=240)
    VERIFY["check"](frames, FRAMES)
    env = dict(os.environ, NOCTIUM_PAIR_ARTIFACT_DIR=str(scratch / "first"),
               NOCTIUM_PAIR_SDK_FRAMES=str(frames),
               NOCTIUM_PAIR_WITNESS_ABI_RESULTS=str(outputs["witness"]),
               NOCTIUM_PAIR_ARGUMENTS_ABI_RESULTS=str(outputs["arguments"]))
    for test, names in CASES.items():
        with (directory / f"{test}.log").open("x") as log:
            subprocess.run(["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                            "runtime/Cargo.toml",
                            "--test", test, "--", "--ignored", "--exact", "--color", "never",
                            "--format", "pretty", *names], env=env, cwd=ROOT, check=True,
                           stdout=log, timeout=1800)
    counts = {tag: check_results(path, tag) for tag, path in outputs.items()}
    subprocess.run(["node", HERE / "sdk-pair-readback.mjs", "readback", *bindings, *outputs.values()],
                   check=True, cwd=ROOT, timeout=300)
    for tag, path in outputs.items():
        VERIFY["check"](path, counts[tag]["resultsSha256"])
    for name, body in measure(scratch).items():
        NAMED["record"](scratch / "readbacks" / name, scratch / "first/noctium.json", ROOT, body)


def measure(scratch):
    """Read the kept rows, client and artifacts of a finished native run again."""
    directory = scratch / "pair-conformance"
    artifacts = check_inputs(scratch)
    check_client(directory)
    VERIFY["check"](directory / "sdk.jsonl", FRAMES)
    for test, names in CASES.items():
        NAMED["passed"](directory / f"{test}.log", names)
    return {Path(spec["RUNTIME"]).name: {
        "operation": spec["OPERATION"], "releaseCredit": False,
        "proofReportSha256": spec["REPORT"], "rustTests": CASES, "clientSha256": CLIENT,
        "artifactSha256": artifacts[tag], "framesSha256": FRAMES,
        **check_results(directory / f"{tag}.ndjson", tag)} for tag, spec in PROFILES.items()}


def replay(scratch, exporter, runtime):
    directory = scratch / "pair-conformance"
    check_inputs(scratch)
    audit(directory, exporter)
    if runtime:
        run_native(scratch, directory)
    check_inputs(scratch)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("exporter")
    parser.add_argument("--runtime", action="store_true")
    args = parser.parse_args()
    replay(args.scratch.resolve(), args.exporter, args.runtime)
