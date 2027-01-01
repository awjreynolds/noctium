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
    "runtime/src/abi_guard.rs": "ae912cec7b8810bb94626e366d9189b7d41a604eee75050b9b80e2e9aba18f4a",
    "runtime/src/native_ffi/buffers.rs": "053a07bca576288a3983e200088f6f3130ca5e71dea197046b4f369fe6f36675",
    "runtime/src/native_ffi/client.rs": "65b10b5fe60938ef2f26f8dc7e973503a6f15359819dcb45b94411e0a03ead8b",
    "runtime/src/native_ffi/composition_owner.rs": "e2af76fcc7e2fad57c3a21d91f792d09e894759c884c2e58325391fb9a7a212f",
    "runtime/src/native_ffi/contract_client.rs": "44bd6c61f7086933c52e2f50be88e9042f958d4f8509877d591838051ae4147e",
    "runtime/src/native_ffi/contract_maintenance.rs": "dfbc5c232fcf3bb70aa525733aca57d05ea0c751d11402fd83f5feebdee64ea7",
    "runtime/src/native_ffi/contract_state.rs": "4f11498bf935e1ecda6c5d8722e4c13f7eb2ed5bc7e95dcee654791c23fc3745",
    "runtime/src/native_ffi/contract_target.rs": "b67e88521f3c76b65441c87d18068ab355fd455bc5becd90dfe60aac59bc0378",
    "runtime/src/native_ffi/contract_witness.rs": "c955848690a4fa2072f4fc0b9aee41119ff55b694bf7a640b01287133f706343",
    "runtime/src/native_ffi/registry.rs": "10f5c472c4c322924cedb9349544376e71cc6f063404f98d41c772f8cf0d0734",
    "runtime/src/native_ffi/session.rs": "5af447b35efc3d2a86653d0e9190500b57cc73df3a032d3c84711ef52b2b1889",
    "runtime/src/native_ffi/slots.rs": "afd2665e1c311a0c4f0fd80981ffdfcc0342f90cfcfffcbb7ebb79e6658538b5",
    "runtime/src/native_ffi/status.rs": "44323ec6f0593681f7683702c395747d096303d9bd14e0e8ea5e183e36c02718",
    "runtime/src/native_ffi/tests.rs": "07c38d01a6d929e251fea8666a10a93c2e6c035e90fa5338be5fe22abfe1ee21",
    "runtime/src/native_ffi/typed_call.rs": "7ce62b9938eb0df769949667b8aa346dbb99e777fc589f71b6dd9d6e02674d5f",
    "runtime/src/native_ffi/witness_status_tests.rs": "fe4bf4d7039b8eae11be4b99ef3a2d9399b051af9fc4cf34b0c3a8e784e4fab1",
    "runtime/src/native_ffi/witness_target.rs": "bd96128d01f21d203072fc0a85231d5936dab57588ffd5e6f139c81581a56860",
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
    "runtime/src/constructor.rs": "42b06c3a621d6d83a7e888ba964e8d0c926f62d1a91834c67f6add79eeb4b7c0",
    "runtime/src/constructor/initialization.rs": "436cdae9320616c63446722ad5c352ff4ade9f6d8430d64e8f61c8f8a8959d98",
    "runtime/src/constructor/bounded_byte_defaults.rs": "bc9e812353b2ae0d9ec534ab7a5c656b86b6729e131762cfcf54dabdf1f38b63",
    "runtime/src/constructor/actions.rs": "f47445d237e630e06b1291f069872e18097feb58ff87d61e9540d1be67db9728",
    "runtime/src/collection_ffi.rs": "408cd91912108fc78bd787a2376a21d86f3d2874e21988deda281c500b31028b",
    "runtime/src/collection_ffi/opaque_marker_tests.rs": "e6483a1ea977dc36ce4089d0812cde3432e3ad60d2521db9ffff42715ea69b48",
    "runtime/src/amounts.rs": "a11018c2aaceb4058331b0fbd1bebedc393223ebfb4d6ea73dcfe27165e0a951",
    "runtime/src/call_inputs.rs": "44161e4c7d290dd9f232ea56060d2486fb8f2397fa5ebbcf83bb13c2294f63da",
    "runtime/src/environment.rs": "e1e2a59064493c83f863354291378ac1267149129464d3181960ba3fed428564",
    "runtime/src/expression.rs": "f840ea545af6fb0159cccf36a338882128e55eb94083a43a0769a558b489dfdc",
    "runtime/src/expression/evaluate.rs": "0c06c7f7d5ac9a01127bcb448a371fc86e7588308d620e1aee7da2adb39c8239",
    "runtime/src/impact_widths.rs": "3c7e891fe89aaeee985a4d401eb3f56fd65873bdafe5137dac1aad0903c81e9a",
    "runtime/src/ledger_schema.rs": "5d4ebf477914478a6415ed744a1f2fb3a3082292a99cf86ec59a445584d84837",
    "runtime/src/ledger_schema/collections.rs": "5eb1d481d8ba8683b14da987e6ecb5f208c1e2934b3e08a746b5a21acd0d6598",
    "runtime/src/ledger_schema/key_codec.rs": "02a5885535ce3925486147a6ed069ff66ecd4058c8b930db76568089e47c0c6f",
    "runtime/src/ledger_schema/operations.rs": "3ff8c6aa774f7409ebec0c2d257e26401dea45bab7aa2d46a1c81a6f5514a2af",
    "runtime/src/ledger_schema/paths.rs": "9ca54968a997ebf182318fb5055f286c8cc4cad92bc19413d87d8a345dd35390",
    "runtime/src/ledger_schema/record_values.rs": "385b8e5df0aaf9797c8ae65c9548fd575164921098071e109b90d354eb0727c1",
    "runtime/src/ledger_schema/records.rs": "e410223df219ebce2120986b8b0ab364b3b7bb2b180d0b30f54666754d16a0b3",
    "runtime/src/ledger_schema/trees.rs": "66185ce8338a0afdd1cc564a9978aad61fec185dbf1eb25bd7788d273125ad62",
    "runtime/src/ledger_schema/writes.rs": "6902342fb05c5d9bfad32056b0096131bfc03e20d73303f34bfe8788a83e3744",
    "runtime/src/native_state.rs": "b69fad23b56d5b454d714f339adc3a8b1ec2f66d75eec5b4bcee4b3407517ffa",
    "runtime/src/native_state/create.rs": "66f1c834602b220ee65fcfa0053a712d24c1d208aebd3172bb80e236590b0add",
    "runtime/src/native_state/read.rs": "d41f8054208b67ca0c8bed72219342eeb90562cb00b49593025a8b05d6205d0c",
    "runtime/src/opaque_bytes_codec_tests.rs": "855c1ca768061ae529759b3077ddadeae040f5af54026b7f219bc975c248c195",
    "runtime/src/packed_return_view_tests.rs": "ff2374e4a1d47e81c908136a82d7aa6cfff55ab58f5e9569433ef188f83612a8",
    "runtime/src/plan.rs": "a8116d5100414356774d1a18a948851ed32d09b128654dba98f3da12b2c4ff61",
    "runtime/src/plan/constructor.rs": "9bb3910bda433f66ee3f3c9b46aa0c3ea46139930b2c17f0c51d9de5624cffc9",
    "runtime/src/plan/continuation.rs": "fd6577c52dfff4451eb0ec667f5761d2f7a5d156c23a6be4433ffd2e4e250fcc",
    "runtime/src/plan/diagnostics.rs": "04b383380740c4894910deb6b54e52f1a865709e8d6d9c37b8d1b09e206b8c11",
    "runtime/src/preparation.rs": "909e442c27b90b7b6b97e2c3f773a658e77d7400fb7009e0d638374caedf03a3",
    "runtime/src/preparation/cursor.rs": "ce5905db65c54efc4e2c9da2576a9ad0797923b00c309fd82a9789538a5fec99",
    "runtime/src/preparation/cursor/advance.rs": "927b0a698a530ae13de69627ad8979728a094bdcb5733a4a013b7ec75b82bd88",
    "runtime/src/preparation/cursor/context.rs": "d209e542b840fca1f220fea1e3f7072d10c48cc84d01788ea6081929350d7f47",
    "runtime/src/preparation/cursor/counters.rs": "fde0bb48d0ac191336cb168586ddde9e3a26b06495e2145ba9a2b45ff93e680a",
    "runtime/src/preparation/cursor/driver.rs": "16b8c05c0f60181145a385ccfe54653a52d564c6cb742298e1a2226bcabe64fa",
    "runtime/src/preparation/cursor/finish.rs": "c9305ded47ab13e22116b8a149aa2923a6488251c13885a6bcfcbb85e16569c2",
    "runtime/src/preparation/cursor/inactive.rs": "16f2fc7b9f1620ece139b660a635617c28dab705d7663c9b362494372d3d9d62",
    "runtime/src/preparation/cursor/lists.rs": "0760a3aea76ca2c8c7a274ff4719b98b200956e9e9d4bf14306f1c25c52ac360",
    "runtime/src/preparation/cursor/maps.rs": "40649f7021993ebb4a9f92abebcfd3915f390243675387c32697f20a52867ed4",
    "runtime/src/preparation/cursor/merkle.rs": "397bd0f7454b245b811694370b46fb9a6999b2517cac21aaf328019fce1d81ad",
    "runtime/src/preparation/cursor/reads.rs": "e158ed2c82fddc0f4aeda59b47b58236d35c2011a784d7d55a5dc0a32f8f2420",
    "runtime/src/preparation/cursor/records.rs": "edb7020fe534314f2470893f6fac1595931946116c6100a0128bd9cf23255364",
    "runtime/src/preparation/cursor/refused_tests.rs": "2404e967291c620103aef9f26f7b9e7b91be3aaa465b6054074a50e737c114ac",
    "runtime/src/preparation/cursor/stack.rs": "5fb6d558d7a5c4129d461f3c30c641f09c58c82de5e6efb573d665db60174498",
    "runtime/src/preparation/cursor/tokens.rs": "f3bdfb68f938a305a4dd8c21971970f6743c48571eb5f07e18a808b01cadaa7a",
    "runtime/src/preparation/ops.rs": "65526cf5a59b3923f0e8bbb4939d5fd04f3d20d938199c707f25cf945839536f",
    "runtime/src/preparation/probe.rs": "6e61e140a11fc82607bace21f667d8d7902cfaf30999b7d52de31ec3bb0503cb",
    "runtime/src/preparation/reads.rs": "5a6869d3e0afe08781e8cc65e5b6000916adcd24831084a44ffc9d8631b460f1",
    "runtime/src/primitives.rs": "41e708dd1009cc543ff21103e77365c48b769ca2225fed69e057e630af91e4a8",
    "runtime/src/private_config.rs": "aa21bdce9a33a31d7b16421b515b6bc9928a0a6b1d9c46f52cddbad09dba6367",
    "runtime/src/private_config_tests.rs": "61fe953ee8bf8b10942965d95dd6d86403d7c1ad4aa6a46bcb68bd606ff2fbfe",
    "runtime/src/return_views.rs": "23727738c5e174e97cd2cc0109100301938d7224df5dcf7b17c821998356a82a",
    "runtime/src/shared_binding_tests.rs": "a7e2f1bf302dedcbad2654eede44bbee5c3787f016970594ee96222b1f3dc2eb",
    "runtime/src/shielded_claim_tests.rs": "9897f704f896cd3d4f9661eb28e39d02768a2c6f5d8f32bfc4918aba2b87f0b7",
    "runtime/src/stored_number_width_tests.rs": "aa14ac74953964005df789b56f27108d1b5aff8e4d89bbddf7da55dcd3d7794e",
    "runtime/src/value.rs": "3047ad4084b97768cd59cd1d340133d29ee07327ced534ee538df318802d8ea7",
    "runtime/src/value/encoding.rs": "dd419f9b1ca4a29105d90d381b48384ec33c3fa5c532d79ffd8026165a084149",
    "runtime/src/value/unsigned.rs": "17959d97f1fd16ec83025fef90a5d3b5c3b54a6b1affcd4ba7a579ec7823f0a2",
    "runtime/src/lib.rs": "fdc97a746f3a880307d4a2e8a2874e183d5f16dda607ec4b1836d3fdfc7719e5",
    "runtime/src/native_ffi.rs": "ff9bf556e8170be60221f47f9a12bdb83cfe8a033015d5e475c58fb1fa2ccd4e",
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
