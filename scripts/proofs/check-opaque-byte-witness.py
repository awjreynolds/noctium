"""Associate both Cell operations and the explicit release with reviewed compiler bytes."""
from pathlib import Path
import runpy
import sys

tools = runpy.run_path(str(Path(__file__).with_name("check-source-operation-artifacts.py")))
require = tools["require"]
profile = "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
source = "tests/OpaqueByteWitnessCell.lean"
contract = "OpaqueByteWitnessCell.OpaqueByteWitnessCell"
circuit = "OpaqueByteWitnessCell.discloseBytes"
provider = "OpaqueByteWitnessCell.readPrivateBytes"
pins = {
    "tests/OpaqueByteWitnessCell.lean": "7ad0beeac2a95e5222318f39d83b9de7874dc566945132b2700ce51b2a505cb3",
    "profiles/midnight-ledger-9-zkir-3.2.1-target.json": "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.publish.impact.json": "a08d0d58a93c4b101519c2e7b1e0caba810811da4614c4d8982c46dd34bf6154",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.publish.witness.control.json": "64ff8a4befd6ea987b660bb3fd4e32bcf9de3900308dd43896dee836ebd4a1eb",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.publish.witness.json": "d26e8571ae5c808b7451f8c155cfcadaeebaa69310ef56e36975c4dc7769610a",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.publish.zkir": "c4a8ff06e68fd3930c12953de26633bf2a3bafa4ac303747322ab95efd02c621",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.readBytes.impact.json": "699ab6c6066e0d023505baa6ff710e58d854c075a33c24af6a7eb97a8a48180e",
    "OpaqueByteWitnessCell.OpaqueByteWitnessCell.readBytes.zkir": "edde98001556a82595641ba6e9ca8a31b38b0a41a2e7ad4966cda553c893dc24",
    "OpaqueByteWitnessCell.discloseBytes.observations.json": "c723077a57823ef04c30fd517af31eb22d4bb4c16ee0b9ae39b7aa0826cc876a",
    "OpaqueByteWitnessCell.discloseBytes.witness.control.json": "a1d5fabfa37b60ad1944fa74cd04276e872992c53cfa8a8d702843987e3269e7",
    "OpaqueByteWitnessCell.discloseBytes.witness.json": "754bb34efd1e54d0c667798a798ae8603dedbedbf6c84e0461b336a17fe54253",
    "OpaqueByteWitnessCell.discloseBytes.zkir": "688f96d8e15dd973f44af0ada261d67efba4e34b91c7bf548c9b3aa43446c8b2",
    "OpaqueByteWitnessCell.readCell.zkir": "028157eaac7d2905122561d5063698f3d561c3abde575148971c01efde8fa748",
    "noctium.json": "9b97542073530e59241f9514f32cfb29181a3ec130befeeb329503ae081722b0"
}


def check(directory: Path, selected: Path) -> None:
    documents = {}
    for name, pin in pins.items():
        base = Path.cwd() if name in (source, profile) else directory
        _, data = tools["safe_artifact"](base, name, name)
        require(tools["sha256"](data) == pin, f"changed_file:{name}")
        if name != source:
            documents[name] = data

    def load(name: str):
        return tools["strict_json"](documents[name], name)

    # Standalone emission uses pretty plans. The ledger-only selection
    # binds compact plans by digest in the schema 3 manifest.
    for entry in ("publish", "readBytes"):
        bound = tools["bind_operation"](selected, Path(profile), pins[profile], contract, entry)
        require(bound["manifest"]["sha256"] == "ade0d95bce57fdca77a8bdc921d7ffe5d76d68597f3ce731e2b74da9be8b5803",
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
