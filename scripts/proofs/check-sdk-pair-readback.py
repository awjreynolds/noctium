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
OPERATIONS = {"witness": "TypedWitness.PairWitness.claim", "arguments": ARGUMENTS["OP"]}
SUPPORT = {
    "runtime/tests/sdk_pair_readback.rs": "6a7cc939242a71435c14a3dd2573a2871f0f915d52d4f93df5d4e073aef53d73",
    "runtime/tests/sdk_pair_cell.rs": "7ba4489f4357f54272371b1d419a24f3d4aabd7eeb18d000f1f64f93e36381e2",
    "runtime/tests/common/cell_snapshot.rs": "56e6df9fc6c00465ed0094c7a9af806fb573ca947201dc3a9e0fb736ab86b440",
    "runtime/src/collection_ffi.rs": "f1c81491f6f02494a7f91770e62ffdeb33790a6ac2c64cbed40b9613fc925746",
    "sdk/typescript/src/index.ts": "65b2d9d7c5bd2114cdad2afcc6a35793d067a914acb7039138bf71754da071d9",
    "scripts/proofs/build-sdk-pair-client.sh": "3b4e406a8af54824ed659ad5036afa63d69b7f0e1bfc2c5f1b9efa7b6f3cef65",
    "scripts/proofs/sdk-pair-readback.mjs": "bd1cc4fb8adb3fc295b4933792efa5d9618bca76047f11b4c5f761865ff2bcc6",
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
                FRAME="tests/WitnessSource.lean",
                FRAME_SHA256="2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8",
                RETAINED=f"docs/development/sdk-pair-{tag}-conformance.json",
                REPORT=report_pin, PROOFS=proofs_pin, SUPPORT=SUPPORT,
                RUNTIME=f"docs/development/sdk-pair-{tag}-readback.json", READBACK=readback_pin)


PROFILES = {
    "witness": profile("witness",
        "0c9d697351edac40c9b26bceef22d9b590aa89f6ee7b036c93657bec3d91d5d5",
        "5342f82cb6f7be4d6de1007902ab6492dd722b460961e1c3a2c67a171e26db1b",
        "1daa7adddf6a5af1e91a8d53cc272f64933d1352bd7b6863fcb5a6ca74e4e0f0",
        "a41e3342f12ca869eb35b8d927a63497846b02eb434fa129c4c84180c4f22991"),
    "arguments": profile("arguments",
        "f8c8f307bfa6dab3a42329e889872ad6b290de83167218d0e94924b78b36f767",
        "ca3df6b70cb687710340d98554ae4cab3e46ba0e989d78f338f67a2f9072e4d4",
        "dac1d94fabf2edbe75f7915882e7b94392b34f855b80af15c66780a223ad4b29",
        "56eed163809a179a87fe03f6e27b158b3ba47b9a12d8608ea1351cd41cd36a3e"),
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
                        raise ValueError(f"wrong {tag} readback at {expected}, {amount}, {flag}")
                    digest.update(actual)
        if stream.read(1):
            raise ValueError(f"extra {tag} records")
    return {"count": 131072, "resultsSha256": digest.hexdigest()}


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
    "package.json": "1239d4d885dcad42201a27ed9324f8f0f760b78700d8db9ced39a511cffe7eae",
    "dist/TypedWitness.PairWitness.claim.js": "c5745021ecb4a9c8c81a92216c3a4b172d96a1d567aebc4a062af05de5fbb19f",
    "dist/TypedWitness.PairCallArguments.claim.js": "56b8e9143ad27ebddfd4596478c3a5e5466136961a20a03ec03ec33a673df128",
    "node_modules/@noctium/sdk/package.json": "d847535b5fe9250b0fcb1954f097d7a9c653e0570e16b9ded1b213038a09d4af",
    "node_modules/@noctium/sdk/dist/index.js": "c798b3b954984ad8ef297f0eda456b6bf1ee8827da8f0b612679452991dea90a",
    "node_modules/@noctium/sdk/dist/binding.js": "7ef8666750b5b08bc37a98654954edb1cd823c39180da2023f23f4ca54aa1d44"
}
CASES = {
    "sdk_pair_readback": ["generated_pair_claims_abi_readback", "generated_pair_claims_reject_each_wrong_reply"],
    "sdk_pair_cell": ["reads_pair_claims_initial_and_written_uint8_bounds",
                      "rejects_out_of_range_uint8_and_digest_mismatches",
                      "rejects_malformed_pair_plan_bindings_and_schema_versions",
                      "rejects_schema_two_collection_size"],
}


def check_client(directory):
    for path, pin in NAMED["client"](CLIENT).items():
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
        run = subprocess.run(["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                              "runtime/Cargo.toml", "--no-default-features", "--features", "zkir-321",
                              "--test", test, "--", "--ignored", "--exact", "--color", "never",
                              "--format", "pretty", *names], env=env, cwd=ROOT, check=True,
                             stdout=subprocess.PIPE, text=True, timeout=1800)
        if any(run.stdout.splitlines().count(f"test {case} ... ok") != 1 for case in names):
            raise ValueError(f"missing native test in {test}")
    counts = {tag: check_results(path, tag) for tag, path in outputs.items()}
    subprocess.run(["node", HERE / "sdk-pair-readback.mjs", "readback", *bindings, *outputs.values()],
                   check=True, cwd=ROOT, timeout=300)
    check_client(directory)
    VERIFY["check"](frames, FRAMES)
    for tag, path in outputs.items():
        VERIFY["check"](path, counts[tag]["resultsSha256"])
    return counts


def report(tag, artifacts, counts):
    spec = PROFILES[tag]
    return {"schemaVersion": 1, "operation": spec["OPERATION"], "releaseCredit": False,
            "proofReportSha256": spec["REPORT"], "rustTests": CASES, "clientSha256": NAMED["client"](CLIENT),
            "artifactSha256": artifacts, "framesSha256": FRAMES, **counts}


def replay(scratch, exporter, runtime):
    directory = scratch / "pair-conformance"
    artifacts = check_inputs(scratch)
    audit(directory, exporter)
    if runtime:
        counts = run_native(scratch, directory)
        for tag, spec in PROFILES.items():
            path = directory / tag / "readback.json"
            with path.open("x") as stream:
                stream.write(json.dumps(report(tag, artifacts[tag], counts[tag]), indent=2, sort_keys=True) + "\n")
            NAMED["check"](path, ROOT / spec["RUNTIME"], spec["READBACK"])
    check_inputs(scratch)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("exporter")
    parser.add_argument("--runtime", action="store_true")
    args = parser.parse_args()
    replay(args.scratch.resolve(), args.exporter, args.runtime)
