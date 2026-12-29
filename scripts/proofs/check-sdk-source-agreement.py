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
    "FRAME": "contracts/ConstructorPreflight.lean",
    "FRAME_SHA256": "423a633263754e2ce4c7a3455cb492c9dce44587e4e25f755e813e79137e6211",
    "DRIVER": "scripts/proofs/SDKConstructorSource.lean",
    "SUPPORT": {
        "scripts/proofs/SDKConstructorSource.lean": "64b34adcf65acb4f6b23e0a6ac505a84c80cdb1a67d148fe3c754b29e75bbc81",
        "proofs/SDKConstructorSource.lean": "9ec85f968b7184b3f3bd815036ef9b51fdeeb2731e0eb2d719d436f3beddb718",
        "proofs/SDKInitializerElaboration.lean": "ec1fca8dcd3d3968936bdb6de3cd8d901f320dee6a27059d3ac411e93a4da370",
        "proofs/SDKConstructorInspectVerification.lean": "a1ee5268b623873f717ff468eb58d8ca28ecd3ea476bf06f43329d2d77afc653"
    },
    "RETAINED": "docs/development/sdk-constructor-agreement.json",
    "REPORT": "330f698e05351c4402c33a85e684bba7b0678fc5c40af86db6e965bd5456892f",
    "MODEL": VERIFY["MODEL"],
    "PROOFS": "e6b8d86a49c385cb6e5f3568b7544648572dd60101cfc2e7d59b816baee50ca4",
}

PROFILES["pair-source"] = {
    "SOURCE": "proofs/SDKPairSource.lean",
    "SOURCE_SHA256": "7dd282aaa44f8efeb9e992447a04c9b1f84f52593bee852c612c6f51452eb2ea",
    "FRAME": "contracts/WitnessSource.lean",
    "FRAME_SHA256": "b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad",
    "DRIVER": "scripts/proofs/SDKPairSource.lean",
    "SUPPORT": {
        "scripts/proofs/SDKPairSource.lean": "1e269b26ccbea8ccb9c4bb13903d6b05b10f3a69678b5e17ffc7be55e0f0c0e8",
        "proofs/SDKPairArgumentsElaboration.lean": "f0b3d803a3721d4ee2e3caf3557e2edc847d519567eecd9199aca45010a2a519",
        "proofs/SDKPairProvider.lean": "66530eaa05489cd75e338385d5ecef46046ef19445c786ae03771e3997380982"
    },
    "RETAINED": "docs/development/sdk-pair-source.json",
    "REPORT": "e1ff4081341a3adb37fa729453e6c57bd638f5ebe79d8560986dec6a3b4ad0cf",
    "MODEL": VERIFY["MODEL"],
    "PROOFS": "b4df87d92994e58c970ad215174122626b53cfa68810345d55bc071c88ffe43f",
}

PROFILES["caller-source"] = {
    "SOURCE": "proofs/SDKCallerSource.lean",
    "SOURCE_SHA256": "74e9bb68c468f8cbdd05479c3ac5603d700057a9ee0a9330e43b6b965eb11aa0",
    "FRAME": "contracts/WitnessSource.lean",
    "FRAME_SHA256": "b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad",
    "DRIVER": "scripts/proofs/SDKCallerSource.lean",
    "SUPPORT": {
        "scripts/proofs/SDKCallerSource.lean": "1b112097eeaa50d56ebcacdf81d7123d2de83a2d905ac9b0c4e963a1ca412ce9",
        "proofs/SDKPairCallerVerification.lean": "a0a8f8211ac64df1d9df3da2a10574d2e3b128e3dface3b3eedc7011daf039ba"
    },
    "RETAINED": "docs/development/sdk-caller-source.json",
    "REPORT": "ccb0eafcfd2c45931e4c3c3ef97ef74545dfa592701564e91554b8b81e97fc05",
    "MODEL": VERIFY["MODEL"],
    "PROOFS": "a0645f25b25457a3a7ad61c0f7b98a74a2be3c2c2ad9d68cf7a7fc6ebf4dab38",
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
