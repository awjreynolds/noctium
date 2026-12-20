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
        "proofs/SDKConstructorInspectVerification.lean": "942a2d9d2f23fa13c7beb6cb2add5849ddf7e2535ad32f1f85152ff375aa4e52"
    },
    "RETAINED": "docs/development/sdk-constructor-agreement.json",
    "REPORT": "330f698e05351c4402c33a85e684bba7b0678fc5c40af86db6e965bd5456892f",
    "MODEL": VERIFY["MODEL"],
    "PROOFS": "5f47ffe5048ea1f3d4af4db3abee6622200629834044fc2692267bf27bc59cbb",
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
    "PROOFS": "0950d5a49373f4573d60f399d8ea916ff284a88a60c2577cebce6469fe4cac26",
}

PROFILES["caller-source"] = {
    "SOURCE": "proofs/SDKCallerSource.lean",
    "SOURCE_SHA256": "f177497b4735e7022b957ebd24eb7e0bf3cbc16a28ea8e671f29afb05d546a6b",
    "FRAME": "tests/WitnessSource.lean",
    "FRAME_SHA256": "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8",
    "DRIVER": "scripts/proofs/SDKCallerSource.lean",
    "SUPPORT": {
        "scripts/proofs/SDKCallerSource.lean": "5b02210fcae5a41fde4429ad596d3983deb362061949542adde0ba4ecc0d9f9d",
        "proofs/SDKPairCallerVerification.lean": "85c05fa1e1d84639e6830ba0f391b5877f4423f99a652f6ac91b9f21595e4e6e"
    },
    "RETAINED": "docs/development/sdk-caller-source.json",
    "REPORT": "ccb0eafcfd2c45931e4c3c3ef97ef74545dfa592701564e91554b8b81e97fc05",
    "MODEL": VERIFY["MODEL"],
    "PROOFS": "54026167a0229134ac62191783f6f5f5b8f8be1e1c89c3a7e8b52fdad81a6113",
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
