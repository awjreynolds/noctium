"""Associate both Cell operations and the explicit release with reviewed compiler bytes."""
from pathlib import Path
import runpy
import sys

tools = runpy.run_path(str(Path(__file__).with_name("check-source-operation-artifacts.py")))
require = tools["require"]
profile = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
source = "contracts/OpaqueByteWitnessCell.lean"
contract = "OpaqueByteWitnessCell.OpaqueByteWitnessCell"
circuit = "OpaqueByteWitnessCell.discloseBytes"
provider = "OpaqueByteWitnessCell.readPrivateBytes"
pins = {
    "contracts/OpaqueByteWitnessCell.lean": "795a3798c7e948f86008fa85aae1f827a84c6fa0f0c933492380e6bf136481a2",
    "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json": "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.publish.impact.json": "9f63d6469239aa12f8a5d5dad2888e5096245329e001a14bc5f0500d87661533",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.publish.witness.control.json": "e750fc2183934c5fc3740481616da4813045fe2291b3c8e47a74b2b2801f5129",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.publish.witness.json": "df6bd546a78df4b52b97d6595fce308625a006e1e8ef588d1d470fc7949490c0",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.publish.zkir": "d1303175d5f72054d8cf3c067d66a4749b161a49fcb821915954590a189b4e12",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.readBytes.impact.json": "bc661f1fbcb63175c7a16db3b0b0e611163fde268e4988977535cf2d4931d85e",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.readBytes.zkir": "df213d94a6e43fcc43dd861b1bdd4282742dfd7ec447bd2b23780f2945c5d94b",
    "OpaqueByteWitnessCell.discloseBytes.observations.json": "c723077a57823ef04c30fd517af31eb22d4bb4c16ee0b9ae39b7aa0826cc876a",
    "OpaqueByteWitnessCell.discloseBytes.witness.control.json": "ff82a3bcd71c828d8e1344ba442683e6255e3a8e13edb78b7a259b9f27c85539",
    "OpaqueByteWitnessCell.discloseBytes.witness.json": "2d82a1373b5be1fccad7b0570bf7d25ed8757bbd28636196ccd8ecf2fd923446",
    "OpaqueByteWitnessCell.discloseBytes.zkir": "d60a3cd4c614141bfb39780ec0541c9627db8893cdcef1d0211d4e241be4ddc2",
    "OpaqueByteWitnessCell.readCell.zkir": "832095a4adbfce3bad4f8f49baa790b55a47ef7a463d89b017d9136218c4ea94",
    "noctium.json": "d4a84cb30ff99cb10d441b644de4932a2befbfbf690798a8b85d7382a4eefa9b"
}


def check(directory: Path, selected: Path) -> None:
    documents = {}
    for name, pin in pins.items():
        base = Path.cwd() if name in (source, profile) else directory
        _, data = tools["safe_artifact"](base, name, name)
        if tools["sha256"](data) != pin:
            runpy.run_path(str(Path(__file__).with_name("pin_review.py")))["review"](name, pin, tools["sha256"](data), after=data, sources=(source, "Noctium"))
        require(tools["sha256"](data) == pin, f"changed_file:{name}")
        if name != source:
            documents[name] = data

    def load(name: str):
        return tools["strict_json"](documents[name], name)

    # Standalone emission uses pretty plans. The ledger-only selection
    # binds compact plans by digest in the schema 3 manifest.
    for entry in ("publish", "readBytes"):
        bound = tools["bind_operation"](selected, Path(profile), pins[profile], contract, entry)
        manifest_pin = "8f609299da46b540ca445e38b80c345882eab5e712a3b3a398b15654e43f4c59"
        if bound["manifest"]["sha256"] != manifest_pin:
            runpy.run_path(str(Path(__file__).with_name("pin_review.py")))["review"](
                "opaque ledger manifest", manifest_pin, bound["manifest"]["sha256"],
                after=(selected / "noctium.json").read_bytes(), sources=(source, "Noctium"))
        require(bound["manifest"]["sha256"] == manifest_pin,
                "changed_ledger_manifest")
        for item in bound["artifacts"]:
            name = item["file"]
            _, data = tools["safe_artifact"](selected, name, name)
            require(tools["sha256"](data) == item["sha256"], "changed_during_binding")
            if item["role"] == "impact":
                full = load(name)
                # Only full emission references the standalone circuit file.
                standalone = full["circuit"].pop("file")
                require(standalone == bound["operation"]["circuit"] + ".zkir" and
                        standalone in documents, "wrong_standalone_circuit")
                require(tools["strict_json"](data, name) == full, "different_impact_plan")
            else:
                require(data == documents[name], "different_ledger_circuit")
    for name, expected in documents.items():
        if name.startswith(contract + ".publish.witness.") or name.endswith(".observations.json"):
            _, data = tools["safe_artifact"](selected, name, name)
            require(data == expected, f"different_ledger_binding:{name}")

    manifest = load("noctium.json")
    require(manifest["deployable"] is False, "unexpected_deployment_claim")
    plans = manifest["hostWitnessPlans"]
    require(len(plans) == 2 and {p["target"] for p in plans} == {"standalone", "entrypoint"},
            "unexpected_witness_inventory")
    for plan in plans:
        require(plan["circuit"] == circuit and plan["nativeWitnessQualified"] is False,
                "wrong_circuit_or_qualification")
        binding = load(plan["bindingFile"])
        control = load(plan["controlFile"])
        require(control["binding"].encode() == documents[plan["bindingFile"]], "wrong_binding")
        require(binding["signatures"] == control["witnesses"] == [{
            "name": provider, "capability": provider, "operation": f"noctium.witness.{provider}.v1",
            "parameters": [{"name": "caseId", "type": "UIntRange<256>"}],
            "resultType": "OpaqueBytes", "privateKey": None,
        }], "wrong_provider_signature")
        require(binding["circuitInputs"] == [
            {"name": "caseId", "type": "UIntRange<256>", "visibility": "public"},
            {"name": "$helper2", "type": "OpaqueBytes", "visibility": "private"},
        ], "wrong_input_visibility")
        relation = circuit if plan["target"] == "standalone" else f"{contract}.publish"
        require(binding["nativeRelation"] == load(relation + ".zkir"), "wrong_native_relation")
    observations = load(circuit + ".observations.json")
    require(observations["explicitReleases"] == ["payload"] and
            observations["witnessNames"] == [provider], "wrong_disclosure")
    print("Verified the source, target, 12 emitted files, typed provider and explicit payload release.")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("expected full and ledger compiler output directories")
    try:
        check(Path(sys.argv[1]), Path(sys.argv[2]))
    except (OSError, ValueError) as exc:
        sys.exit(str(exc))
