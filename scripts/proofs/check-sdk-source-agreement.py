"""Replay the fixed SDK source fragments and check each complete proof export."""
import argparse
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VERIFY = runpy.run_path(str(HERE / "check-observer-export.py"))
PROFILES = {}

PROFILES["constructor-agreement"] = {
    "SOURCE": "proofs/SDKConstructorElaborationAgreement.lean",
    "SOURCE_SHA256": "140e219e2ac18b759ce91c6cee347367b169df336a5571a7e00a597445474667",
    "FRAME": "tests/ConstructorPreflight.lean",
    "FRAME_SHA256": "79982e251aa13c526f827a5a74a160e368745ef0f82ffa1bd76cb42ca3b9834c",
    "DRIVER": "scripts/proofs/SDKConstructorSource.lean",
    "SUPPORT": {
        "scripts/proofs/SDKConstructorSource.lean": "fbdad29271095f1316cd2a7730cbe7d2a863e54671290e4b2e0f03b278b98636",
        "proofs/SDKConstructorSource.lean": "ac9c4051332b009229f08719a6408a953e1f5a20de8b8b17a47c72cc14b98b0c",
        "proofs/SDKInitializerElaboration.lean": "ec1fca8dcd3d3968936bdb6de3cd8d901f320dee6a27059d3ac411e93a4da370",
        "proofs/SDKConstructorInspectVerification.lean": "f9ab940249adc499759d1495123e8681f78fa869e66f32073119039ca08322c4"
    },
    "RETAINED": "docs/development/sdk-constructor-agreement.json",
    "REPORT": "330f698e05351c4402c33a85e684bba7b0678fc5c40af86db6e965bd5456892f",
    "MODEL": VERIFY["MODEL"],
    "PROOFS": "2f9c1ad7297ad99d28ba854f68963b867e31cfd108c1d0c1162e606de1fd2d39",
}

PROFILES["pair-source"] = {
    "SOURCE": "proofs/SDKPairSource.lean",
    "SOURCE_SHA256": "2579a954e3220982619adee5ff613b744ac0eed926709ca1ce07a02956672a9b",
    "FRAME": "tests/WitnessSource.lean",
    "FRAME_SHA256": "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8",
    "DRIVER": "scripts/proofs/SDKPairSource.lean",
    "SUPPORT": {
        "scripts/proofs/SDKPairSource.lean": "1e269b26ccbea8ccb9c4bb13903d6b05b10f3a69678b5e17ffc7be55e0f0c0e8",
        "proofs/SDKPairArgumentsElaboration.lean": "f0b3d803a3721d4ee2e3caf3557e2edc847d519567eecd9199aca45010a2a519",
        "proofs/SDKPairProvider.lean": "66530eaa05489cd75e338385d5ecef46046ef19445c786ae03771e3997380982"
    },
    "RETAINED": "docs/development/sdk-pair-source.json",
    "REPORT": "e1ff4081341a3adb37fa729453e6c57bd638f5ebe79d8560986dec6a3b4ad0cf",
    "MODEL": VERIFY["MODEL"],
    "PROOFS": "3e4ddd1e48d76353d5f37d4b219bbd94b65118b754e6fe50e46523de65c401d0",
}

PROFILES["caller-source"] = {
    "SOURCE": "proofs/SDKCallerSource.lean",
    "SOURCE_SHA256": "f177497b4735e7022b957ebd24eb7e0bf3cbc16a28ea8e671f29afb05d546a6b",
    "FRAME": "tests/WitnessSource.lean",
    "FRAME_SHA256": "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8",
    "DRIVER": "scripts/proofs/SDKCallerSource.lean",
    "SUPPORT": {
        "scripts/proofs/SDKCallerSource.lean": "5b02210fcae5a41fde4429ad596d3983deb362061949542adde0ba4ecc0d9f9d",
        "proofs/SDKPairCallerVerification.lean": "a0a8f8211ac64df1d9df3da2a10574d2e3b128e3dface3b3eedc7011daf039ba"
    },
    "RETAINED": "docs/development/sdk-caller-source.json",
    "REPORT": "ccb0eafcfd2c45931e4c3c3ef97ef74545dfa592701564e91554b8b81e97fc05",
    "MODEL": VERIFY["MODEL"],
    "PROOFS": "3d59ebce2787b7e1edba7b32ad558681457f4a093719c700b3c0297f882c68f7",
}

def check_inputs(profile):
    for field, pin in (("SOURCE", "SOURCE_SHA256"), ("FRAME", "FRAME_SHA256"), ("RETAINED", "REPORT")):
        VERIFY["check"](ROOT / profile[field], profile[pin])
    for path, digest in profile["SUPPORT"].items():
        VERIFY["check"](ROOT / path, digest)


def replay(scratch, exporter, scope):
    profile = PROFILES[scope]
    check_inputs(profile)
    directory = scratch / scope
    directory.mkdir()
    module = Path(profile["SOURCE"]).stem
    target = scratch / "imports" / "proofs" / (module + ".olean")
    lean = ["lean", "-DElab.async=false", "-DwarningAsError=true"]
    with (directory / "report.json").open("xb") as report:
        # The pair driver emits its evidence after checking both syntax trees.
        from_driver = scope == "pair-source"
        subprocess.run([*lean, "-o", target, profile["SOURCE"]], cwd=ROOT,
                       stdout=None if from_driver else report, check=True)
        subprocess.run([*lean, profile["DRIVER"]], cwd=ROOT,
                       stdout=report if from_driver else None, check=True)
    VERIFY["audit_report"](directory, exporter, module="proofs." + module, stem=scope,
                           report_pin=profile["REPORT"], model_pin=profile["MODEL"],
                           proofs_pin=profile["PROOFS"])
    check_inputs(profile)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("exporter")
    args = parser.parse_args()
    for scope in PROFILES:
        replay(args.scratch.resolve(), args.exporter, scope)
