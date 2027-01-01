"""Replay the checked constructor boundary and the complete native readback corpus."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NAMED = runpy.run_path(str(HERE / "sdk_named_readback.py"))
VERIFY = runpy.run_path(str(HERE / "check-observer-export.py"))
INSPECT = runpy.run_path(str(HERE / "check-sdk-inspect-abi.py"))
INITIAL = runpy.run_path(str(HERE / "check-sdk-initializer-abi.py"))
MODEL = VERIFY["MODEL"]
FRAME, FRAME_SHA256 = INITIAL["FRAME"], INITIAL["FRAME_SHA256"]
SOURCE = "proofs/SDKConstructorConformance.lean"
RETAINED = "docs/development/sdk-constructor-conformance.json"
RUNTIME = "docs/development/sdk-constructor-readback.json"
OPERATION = "ConstructorPreflight.constructor"
CASE = "generated_constructor_abi_cells"
COUNT = 65536
MODULE = "proofs.SDKConstructorConformance"
SOURCE_SHA256 = "4703ebe7ee5f4123089f1b769d255345047278b5cf0e6a971f9e33143caa65f4"
REPORT = "6310aa895e55d2edfe5cae4f8960e373525d276687335aafd4cc270ac8d22f05"
PROOFS = "cab4f4650051a169ef0bc5eda7b3ddf8f761d8ff791948ff401fa187669e6b00"
FRAMES = "b4cb4a90bbb1750cba76ad173e9e46309bfc3101cfcfa0652cce5999c3acfbec"
READBACK = runpy.run_path(str(Path(__file__).resolve().parents[1] / "record_pins.py"))["pins_of"]("sdk-readbacks")["sdk-constructor-readback"]
PENDING_R6_I0 = {
    "runtime/src/abi_guard.rs": "88d3bc23bb1d4e04147f54f7c3dfd14131918712da282211d94ccf348e135f72",
    "runtime/src/native_ffi/buffers.rs": "31a957b8dcd559810cdcf6a2e5526488d4df82a7baf9030df57e8128784f108a",
    "runtime/src/native_ffi/client.rs": "6651b5d62053de47c8160314d7072c4353d175ad7fabc019c5d570d031e8913d",
    "runtime/src/native_ffi/composition_owner.rs": "856879da21c327e78875fab364614e3b5db7bd3b3b8c16f1f854dc0ae9ba8369",
    "runtime/src/native_ffi/contract_client.rs": "7f016dff06e4e667041269a8911df7773abed29be91ac5f6e224f40eec1add4f",
    "runtime/src/native_ffi/contract_maintenance.rs": "6de7acbf58f2cad666898ab1ee6296edfa39bf5dea369a70cfe8f714f666b855",
    "runtime/src/native_ffi/contract_state.rs": "10517636f3ac55bf406161a29016b6030949ac5eacee8e600a3824d2695dd918",
    "runtime/src/native_ffi/contract_target.rs": "19eec5084e01701066c04541b27007c205de252f74622e7d35c5404e6ab5faa5",
    "runtime/src/native_ffi/contract_witness.rs": "2d53c680e26bcb255e09370730524e451bcaed5176d3c60e347432efc6c74c54",
    "runtime/src/native_ffi/registry.rs": "10f5c472c4c322924cedb9349544376e71cc6f063404f98d41c772f8cf0d0734",
    "runtime/src/native_ffi/session.rs": "7f8064ed6b6d12297a91ce87144576294e8bb5e4d5d50cd48c8500541d1aa53f",
    "runtime/src/native_ffi/slots.rs": "afd2665e1c311a0c4f0fd80981ffdfcc0342f90cfcfffcbb7ebb79e6658538b5",
    "runtime/src/native_ffi/status.rs": "4f72aaf7c96fa05b593f9f12c8371e5541446f727106f57c913c44e3df808ddc",
    "runtime/src/native_ffi/tests.rs": "6dbde99927ad41b6b4f54dbeb11642494c889fd17588de1395be7a39df339777",
    "runtime/src/native_ffi/typed_call.rs": "8738d444ba95f46bc188f3944cedb29499f07041622508e6a76e26415de0b0ee",
    "runtime/src/native_ffi/witness_status_tests.rs": "fe4bf4d7039b8eae11be4b99ef3a2d9399b051af9fc4cf34b0c3a8e784e4fab1",
    "runtime/src/native_ffi/witness_target.rs": "4db00a40a37bd3abc9ed6de678cfc0300579a480eeab5d80045f4a65435e8d25",
}
SUPPORT = {
    INITIAL["SOURCE"]: INITIAL["SOURCE_SHA256"],
    INSPECT["SOURCE"]: INSPECT["SOURCE_SHA256"],
    **INITIAL["SUPPORT"],
    **INSPECT["SUPPORT"],
    "proofs/SDKInitializerPolicy.lean": "8be2e5bfbdfd006f248f3feea72edc8e2b0abaaca021a25f9dd971fb3536beb7",
    "proofs/SDKInitializerVerification.lean": "ccaac99121922d5e05e57a8125ff27c5410cd181ff8a1f18c8a3226fba61f1e5",
    "proofs/SDKInitializerOperation.lean": "86d5cf9a6ee0fdafb90bbb6f8102f5c66375a628ec34e50233cb2809ff5ab5f8",
    "proofs/SDKInitializerBridge.lean": "bd711ce97d236dc1ca138708787253d50885b2fb29cd2dd43deac93c8efbcfdc",
    "proofs/SDKConstructorInspectPolicy.lean": "4d0510f4b4f6e70b599282c110df33b45bf6ac990632a6cf374dc9bb0d4bc348",
    "proofs/SDKConstructorInspectImpact.lean": "c4c601b0c56748f837e756d251c886450f6cc002c53058f7bbef800c50f7d144",
    "proofs/SDKConstructorInspectRelation.lean": "b16fc8c7448bb48980fbb138409b91e2a4b203697a1234f23b82f65b83c8ca18",
    "scripts/proofs/sdk-constructor-abi.mjs": "9e9b6c2c593f391939d856ce1e4410cfcc55043442863518a4cb7379a052f25c",
    "runtime/tests/sdk_constructor_abi.rs": "bb6f063fed8d1e55417ee7294a3e3ca09e812a0346e0dedf9e9db803dc8eb06b",
    "runtime/tests/common/cell_snapshot.rs": "3970d9abf16183425e45d98f7d1b395dec526c85dab641ebcb09091c04c586e7",
    "runtime/src/constructor.rs": "4fceabcd73ef678a8bdfb7dee3e5a6bc4523f8d13c17b6bcaf4b29cd30b744c4",
    "runtime/src/constructor/initialization.rs": "28517e35bb788c9ebe1e7fc4bac195b759d982f4eb39770feb1e984ee6190494",
    "runtime/src/constructor/bounded_byte_defaults.rs": "68bbdd5198e2549177aac2252ab8275e7a88b6df7808c32edbbd5839d6f96693",
    "runtime/src/constructor/actions.rs": "3539eafa8e2a759bb750b39a2e9a7f7e5ee411165c772eaca260828bdb626a99",
    "runtime/src/collection_ffi.rs": "5830dbfeea4a67f61e97bde03b2ce1583fef03a5ee7b042ff0b2e141325a6430",
    "runtime/src/collection_ffi/opaque_marker_tests.rs": "d3c103fd8c17d0834a8b1cb05096826a670ebfad5a5788cc1e18a2a3b32d82fb",
    "runtime/src/amounts.rs": "a11018c2aaceb4058331b0fbd1bebedc393223ebfb4d6ea73dcfe27165e0a951",
    "runtime/src/call_inputs.rs": "44161e4c7d290dd9f232ea56060d2486fb8f2397fa5ebbcf83bb13c2294f63da",
    "runtime/src/environment.rs": "6c9b975ddc72ec85d14a5289e66f4903f464f9f7fc45bdd0ab25ff898abffc77",
    "runtime/src/expression.rs": "463b72f520bc1d5aef18aa17cda0d8b907305ea3f59f5c74ec118c0002c89250",
    "runtime/src/expression/evaluate.rs": "1957871c525d87a0462d8b71ed52b3e4b6f12a274d043b7401dc12067199933a",
    "runtime/src/impact_widths.rs": "4dda3e6260bf9f320ea91ca75e41e2a057f74995f90d5902b114a5fe00180ea2",
    "runtime/src/ledger_schema.rs": "c52fa40834b7fe308729945e6c78dfac250620b6ff01fc1547f4c0a1120f4f4d",
    "runtime/src/ledger_schema/collections.rs": "5eb1d481d8ba8683b14da987e6ecb5f208c1e2934b3e08a746b5a21acd0d6598",
    "runtime/src/ledger_schema/key_codec.rs": "02a5885535ce3925486147a6ed069ff66ecd4058c8b930db76568089e47c0c6f",
    "runtime/src/ledger_schema/operations.rs": "3a1efc68f0cafc75577f1a8873a983bfb764563f356e0733944bfaa3d0984d7a",
    "runtime/src/ledger_schema/paths.rs": "9ca54968a997ebf182318fb5055f286c8cc4cad92bc19413d87d8a345dd35390",
    "runtime/src/ledger_schema/record_values.rs": "6f07070d9b353c41e145a41292f42366c97d06f6a4e68a5c43850fd0e35f4a1a",
    "runtime/src/ledger_schema/records.rs": "bbf45da1cc17421b9318fb899c430dcaf3a70c7caf13416640bbb3f3e4aab6cc",
    "runtime/src/ledger_schema/trees.rs": "85fc074c319b11f764cabe4f054ac85930b74f1cc75339a68bf1d290f5742845",
    "runtime/src/ledger_schema/writes.rs": "6902342fb05c5d9bfad32056b0096131bfc03e20d73303f34bfe8788a83e3744",
    "runtime/src/native_state.rs": "b69fad23b56d5b454d714f339adc3a8b1ec2f66d75eec5b4bcee4b3407517ffa",
    "runtime/src/native_state/create.rs": "57ab286e9004ca5193b1d9ab149738053a69d10b8df7b7912700f31396b149cf",
    "runtime/src/native_state/read.rs": "6a6ffec54a6eb2fb569858a0b35ef08f09a8fe83cd65d88b4a2bf200377f60c0",
    "runtime/src/opaque_bytes_codec_tests.rs": "855c1ca768061ae529759b3077ddadeae040f5af54026b7f219bc975c248c195",
    "runtime/src/packed_return_view_tests.rs": "ff2374e4a1d47e81c908136a82d7aa6cfff55ab58f5e9569433ef188f83612a8",
    "runtime/src/plan.rs": "44f11644830a6ab19fe4e440790230472b6d619f4667320cc6c8df3e609cc06e",
    "runtime/src/plan/constructor.rs": "9bb3910bda433f66ee3f3c9b46aa0c3ea46139930b2c17f0c51d9de5624cffc9",
    "runtime/src/plan/continuation.rs": "289327e74eeb017fc9ce4bef3e5e3caf9fe9cda5a5fcc4ab68964743ab2f8499",
    "runtime/src/plan/diagnostics.rs": "8a62e307bf1277500c06b94deb0ba5dfad771594c562ef946cca9e9cafa9fec3",
    "runtime/src/preparation.rs": "cb9a7f6cf85f2e8bb1d1de5af3d92f8c8403a6dc3b0edd8103ff02704507a9a8",
    "runtime/src/preparation/advance.rs": "ebf4e4e0005f3d880d072d92bd1f61a11c35aba57e6713c0db3e5f124ce3dad0",
    "runtime/src/preparation/finish.rs": "8526ae001381a353093b6258fc25b6a93ef19f2be2c6f57115d696efababbc79",
    "runtime/src/preparation/ops.rs": "cffdce11393ab8da79e988aa6244c413f9e6cc3347e28c614350e41d576c04f7",
    "runtime/src/preparation/probe.rs": "2272942fc5008f5acb850f619bdfad32060536a1a52b99bb7b31eae04574c4b9",
    "runtime/src/preparation/reads.rs": "2a271b0691aa7e73fa083f70d6cef02a6ed0ab1381a4492292f39c09f805abe1",
    "runtime/src/primitives.rs": "ed6032170b1083bea5b912825b92460f8f58f289ddc9bb3213dae31da128320d",
    "runtime/src/private_config.rs": "aa21bdce9a33a31d7b16421b515b6bc9928a0a6b1d9c46f52cddbad09dba6367",
    "runtime/src/private_config_tests.rs": "61fe953ee8bf8b10942965d95dd6d86403d7c1ad4aa6a46bcb68bd606ff2fbfe",
    "runtime/src/return_views.rs": "0440734f2294e56d5640e8e8a9682d55df31a27023f0248631c72f5008cc4eb7",
    "runtime/src/shared_binding_tests.rs": "a7e2f1bf302dedcbad2654eede44bbee5c3787f016970594ee96222b1f3dc2eb",
    "runtime/src/shielded_claim_tests.rs": "9897f704f896cd3d4f9661eb28e39d02768a2c6f5d8f32bfc4918aba2b87f0b7",
    "runtime/src/stored_number_width_tests.rs": "aa14ac74953964005df789b56f27108d1b5aff8e4d89bbddf7da55dcd3d7794e",
    "runtime/src/value.rs": "cfcd54b79818eb012c44c283c9e1348f417100319aa4ed078a6ac1d788c7e944",
    "runtime/src/value/encoding.rs": "73d988efed7ee1aa539a6f1e12c63336e5a5f206cd1e29039dc5d17744f389f4",
    "runtime/src/value/unsigned.rs": "31e3aaa6e6ae86da15421ca0d5cd8ebccf7dd9cb2546fb365e1fd95f33a26889",
    "runtime/src/lib.rs": "ad981fff6c50091911032bdbd3054ee98d75b4164a550745d650ab475223dec1",
    "runtime/src/native_ffi.rs": "8afc5d69b925509eb605674c22de2d2271870f9f051c68acd8aaae0f172a3758",
    "runtime/Cargo.lock": "b3052a79c696cc19fde84e5ca72b2ef7b50eddbeddcb77e77b250178c013a279",
}
CLIENT = {
    **NAMED["CLIENT"],
    "dist/ConstructorPreflight.inspect.js": "8244559d9ac272fafed59e681cea06cd13255e38981f80a8fcc4bc62dc66eafd",
}


def check_frames(lean, generated, cells):
    frames_hash = hashlib.sha256()
    cells_hash = hashlib.sha256()
    with lean.open("rb") as oracle, generated.open("rb") as sdk, cells.open("rb") as native:
        for seed in range(COUNT):
            frame = b'{"seedValue":"%d"}\n' % seed
            state = b'{"initialAmount":"%d","spent":false}\n' % seed
            for stream, expected, label in ((oracle, frame, "Lean"), (sdk, frame, "SDK"),
                                             (native, state, "native Cell")):
                actual = stream.read(len(expected))
                if actual != expected:
                    raise NAMED["row_error"](actual, expected, f"wrong {label} row for seed {seed}")
            frames_hash.update(frame)
            cells_hash.update(state)
        if any(stream.read(1) for stream in (oracle, sdk, native)):
            raise ValueError("extra constructor rows")
    return {"count": COUNT, "framesSha256": frames_hash.hexdigest(),
            "cellsSha256": cells_hash.hexdigest()}


def check_inputs(scratch, runtime):
    if PENDING_R6_I0:
        for path, pin in PENDING_R6_I0.items():
            VERIFY["check"](ROOT / path, pin)
        runpy.run_path(str(HERE / "pin_review.py"))["review"](
            "R6-i0 native FFI modules", "pending", str(PENDING_R6_I0), sources=tuple(PENDING_R6_I0)
        )
        raise ValueError("R6-i0 native FFI modules await review")
    for path, pin in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT,
                      RUNTIME: READBACK, **SUPPORT}.items():
        VERIFY["check"](ROOT / path, pin)
    for path, pin in INSPECT["ARTIFACTS"].items():
        VERIFY["check"](scratch / "ctor" / path, pin)
    if runtime:
        for path, pin in CLIENT.items():
            VERIFY["check"](scratch / "inspect-abi/client" / path, pin)


def run_runtime(scratch, directory):
    frames = scratch / "inspect-abi/constructor.ndjson"
    cells = directory / "cells.ndjson"
    binding = scratch / "inspect-abi/client/dist/ConstructorPreflight.inspect.js"
    env = dict(os.environ, NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR=str(scratch / "ctor"),
               NOCTIUM_CONSTRUCTOR_SDK_FRAMES=str(frames), NOCTIUM_CONSTRUCTOR_ABI_CELLS=str(cells))
    with (directory / "native.log").open("x") as log:
        subprocess.run(["cargo", "+1.100.0", "test", "--offline", "--locked", "--manifest-path",
                        "runtime/Cargo.toml",
                        "--test", "sdk_constructor_abi", "--", "--ignored", "--exact",
                        "--color", "never", "--format", "pretty", CASE],
                       env=env, cwd=ROOT, check=True, stdout=log, timeout=1200)
    before = measure(scratch)
    subprocess.run(["node", HERE / "sdk-constructor-abi.mjs", binding, frames, cells],
                   check=True, cwd=ROOT, timeout=180)
    if before != measure(scratch):
        raise ValueError("constructor frames changed during readback")
    for name, body in before.items():
        NAMED["record"](scratch / "readbacks" / name, scratch / "ctor/noctium.json", ROOT, body)


def measure(scratch):
    """Read the kept rows, client and artifacts of a finished native run again."""
    directory = scratch / "constructor-conformance"
    check_inputs(scratch, runtime=True)
    NAMED["passed"](directory / "native.log", (CASE,))
    counts = check_frames(scratch / "initializer-abi/lean.jsonl",
                          scratch / "inspect-abi/constructor.ndjson", directory / "cells.ndjson")
    body = {"operation": OPERATION, "releaseCredit": False,
            "proofReportSha256": REPORT, "rustTest": CASE, "clientSha256": CLIENT,
            "artifactSha256": INSPECT["ARTIFACTS"], **counts}
    return {Path(RUNTIME).name: body}


def replay(scratch, exporter, runtime):
    directory = scratch / "constructor-conformance"
    check_inputs(scratch, runtime)
    VERIFY["audit_report"](directory, exporter, module=MODULE, stem="constructor-conformance",
                           report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    if runtime:
        run_runtime(scratch, directory)
    check_inputs(scratch, runtime)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("exporter")
    parser.add_argument("--runtime", action="store_true")
    args = parser.parse_args()
    replay(args.scratch.resolve(), args.exporter, args.runtime)
