#![allow(dead_code)]

use futures::executor::block_on;
use noctium_runtime::{
    artifacts::{self, Manifest, Recipe, Role, Selection, VerifiedBundle},
    load_circuit, profile,
};
use serde_json::{Value, json};
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};
use transient_crypto::proofs::Zkir;

#[path = "parameters.rs"]
pub mod parameters;
use parameters::TestParameters;

pub fn assemble(recipe: Recipe, destination: &Path) -> artifacts::Result<Manifest> {
    Ok(artifacts::assemble(recipe, &TestParameters, destination)?.manifest)
}

pub fn emitted_recipe(source: &str, emitted: &Path, entry: &str) -> Recipe {
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let files = [
        (Role::Source, checkout.join(source)),
        (Role::Circuit, emitted.join(format!("{entry}.zkir"))),
        (Role::Plan, emitted.join(format!("{entry}.impact.json"))),
        (Role::Metadata, emitted.join("noctium.json")),
        (Role::Abi, checkout.join("runtime/include/noctium_native.h")),
        (
            Role::Profile,
            checkout.join("profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"),
        ),
        (
            Role::Toolchain,
            checkout.join("tests/fixtures/caller-artifact/native-zkir.json"),
        ),
    ]
    .map(|(role, input)| Selection {
        role,
        name: if role == Role::Profile {
            "target.json".into()
        } else {
            input.file_name().unwrap().to_str().unwrap().into()
        },
        input,
    });
    Recipe {
        schema_version: artifacts::SCHEMA_VERSION,
        compiler_digest: "c".repeat(64),
        files: files.into(),
    }
}

pub const NATIVE_HEADER: &str = include_str!("../../include/noctium_native.h");

static NEXT: AtomicU64 = AtomicU64::new(1);
pub struct Fixture {
    root: PathBuf,
    contract: &'static str,
}
impl Fixture {
    pub fn new() -> Self {
        Self::of("Contract")
    }
    pub fn of(contract: &'static str) -> Self {
        let root = std::env::temp_dir().join(format!(
            "noctium-artifact-tests-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&root).unwrap();
        let root = fs::canonicalize(root).unwrap();
        let fixture = Self { root, contract };
        let circuit_file = fixture.file_name("call", "zkir");
        let plan_file = fixture.file_name("call", "impact.json");
        fs::write(fixture.path("Contract.lean"), b"import Noctium\n").unwrap();
        fs::write(fixture.path("entry.zkir"), json!({"version":noctium_runtime::profile::zkir_version(),"do_communications_commitment":true,"instructions":[],"inputs":[],"outputs":[]}).to_string()).unwrap();
        let circuit = json!({"name":"relation","file":"relation.zkir","sharedBindings":[],"inputs":[],"outputs":[],"constraints":[]});
        fs::write(fixture.path("entry.impact.json"), json!({"schemaVersion":2,"nativeCircuitFile":circuit_file,"contractName":contract,"entrypoint":"call","operations":[],"reads":[],"state":[],"circuit":circuit}).to_string()).unwrap();
        let profile = noctium_runtime::profile::target_json();
        fs::write(fixture.path("target.json"), profile.to_string()).unwrap();
        fs::write(fixture.path("noctium.json"), json!({"schemaVersion":4,"stateLayout":noctium_runtime::state_layout::supported_json(),"roles":["ledger","standalone","witness"],"artifacts":fixture.inventory(&["call"]),"target":noctium_runtime::profile::NAME,"targetProfile":profile,"contracts":[{"name":contract,"state":[],"entrypoints":[{"name":"call","circuit":"relation","nativeCircuitFile":circuit_file,"nativePlanFile":plan_file}]}],"circuits":[circuit]}).to_string()).unwrap();
        fs::write(fixture.path("noctium_native.h"), NATIVE_HEADER).unwrap();
        fs::write(fixture.path("tool.json"), json!({"repository":"https://github.com/midnightntwrk/midnight-zkir","revision":noctium_runtime::profile::REVISION,"requestedVersion":noctium_runtime::profile::RELEASE,"releaseLabel":noctium_runtime::profile::RELEASE,"expectedCliVersion":noctium_runtime::profile::CRATE_VERSION,"rust":"1.100.0","host":"test-host","version":noctium_runtime::profile::CLI_BANNER,"binary":"/private/local/build/zkir","binarySha256":"a".repeat(64),"cargoLockSha256":"b".repeat(64),"command":"cargo +1.100.0 build --release --locked --package midnight-zkir --features binary"}).to_string()).unwrap();
        {
            let mut plan: serde_json::Value =
                serde_json::from_slice(&fs::read(fixture.path("entry.impact.json")).unwrap())
                    .unwrap();
            plan["target"] = json!(profile::NAME);
            plan["targetProfile"] = profile;
            fs::write(fixture.path("entry.impact.json"), plan.to_string()).unwrap();
        }
        fixture.record("call", "entry.impact.json", "entry.zkir");
        fixture
    }
    fn file_name(&self, operation: &str, kind: &str) -> String {
        format!("{}.{operation}.{kind}", self.contract)
    }
    pub fn inventory(&self, operations: &[&str]) -> Value {
        let operations = BTreeSet::from_iter(operations);
        let rows = operations.iter().flat_map(|operation| {
            ["zkir", "impact.json"]
                .map(|kind| json!({"file": self.file_name(operation, kind), "role": "ledger"}))
        });
        let standalone = json!({"file": "relation.zkir", "role": "standalone"});
        Value::Array(rows.chain([standalone]).collect())
    }
    pub fn verified(&self, bundle: &str) -> VerifiedBundle {
        let pin = artifacts::digest(&fs::read(self.path(bundle).join("manifest.json")).unwrap());
        artifacts::verify(&self.path(bundle), Some(&pin)).unwrap()
    }
    pub fn assemble_with_conditions(&self, operations: &[(&str, usize)]) {
        let names: Vec<_> = operations.iter().map(|(name, _)| *name).collect();
        self.configure_operations(&names, &self.json("entry.impact.json")["state"]);
        for (name, conditions) in operations {
            let circuit = self.file_name(name, "zkir");
            fs::write(self.path(&circuit), circuit_with_conditions(*conditions)).unwrap();
            self.record(name, &self.file_name(name, "impact.json"), &circuit);
        }
        for name in names {
            let recipe = self.operation_recipe(name, &"c".repeat(64));
            assemble(recipe, &self.path(name)).unwrap();
        }
    }
    pub fn use_verifier_of(&self, bundle: &str, conditions: usize) {
        self.use_key(
            bundle,
            Role::VerifierKey,
            &verifier_with_conditions(conditions),
        );
    }
    pub fn use_key(&self, bundle: &str, role: Role, bytes: &[u8]) {
        let mut manifest: Manifest =
            serde_json::from_value(self.json(&format!("{bundle}/manifest.json"))).unwrap();
        let mut entries = manifest.entries.iter_mut();
        let entry = entries.find(|entry| entry.role == role).unwrap();
        entry.sha256 = artifacts::digest(bytes);
        entry.size = bytes.len() as u64;
        fs::write(self.path(bundle).join(&entry.path), bytes).unwrap();
        rewrite_manifest(&self.path(bundle), &manifest);
    }
    pub fn json(&self, name: &str) -> Value {
        serde_json::from_slice(&fs::read(self.path(name)).unwrap()).unwrap()
    }
    pub fn record(&self, operation: &str, plan: &str, circuit: &str) {
        let mut metadata = self.json("noctium.json");
        let entries = metadata["contracts"][0]["entrypoints"]
            .as_array_mut()
            .unwrap();
        let entry = entries
            .iter_mut()
            .find(|entry| entry["name"] == operation)
            .unwrap();
        let bytes = |name| fs::read(self.path(name)).unwrap();
        entry["nativePlanSha256"] = json!(artifacts::digest(&bytes(plan)));
        entry["nativeCircuitSha256"] = json!(artifacts::digest(&bytes(circuit)));
        fs::write(self.path("noctium.json"), metadata.to_string()).unwrap();
    }
    pub fn path(&self, name: &str) -> PathBuf {
        self.root.join(name)
    }
    pub fn recipe(&self) -> Recipe {
        Recipe {
            schema_version: artifacts::SCHEMA_VERSION,
            compiler_digest: "c".repeat(64),
            files: vec![
                self.selection(
                    Role::Source,
                    &format!("examples/{}.lean", self.contract),
                    "Contract.lean",
                ),
                self.selection(Role::Circuit, &self.file_name("call", "zkir"), "entry.zkir"),
                self.selection(
                    Role::Plan,
                    &self.file_name("call", "impact.json"),
                    "entry.impact.json",
                ),
                self.selection(Role::Metadata, "noctium.json", "noctium.json"),
                self.selection(Role::Abi, "noctium_native.h", "noctium_native.h"),
                self.selection(Role::Profile, "target.json", "target.json"),
                self.selection(Role::Toolchain, "native-zkir.json", "tool.json"),
            ],
        }
    }
    pub fn selection(&self, role: Role, name: &str, path: &str) -> Selection {
        Selection {
            role,
            name: name.into(),
            input: self.path(path),
        }
    }
    pub fn assemble(&self, name: &str) -> Manifest {
        assemble(self.recipe(), &self.path(name)).unwrap()
    }
    pub fn operation_recipe(&self, operation: &str, compiler_digest: &str) -> Recipe {
        let mut recipe = self.recipe();
        recipe.compiler_digest = compiler_digest.into();
        for selection in &mut recipe.files {
            match selection.role {
                Role::Circuit => {
                    selection.name = self.file_name(operation, "zkir");
                    selection.input = self.path(&self.file_name(operation, "zkir"));
                }
                Role::Plan => {
                    selection.name = self.file_name(operation, "impact.json");
                    selection.input = self.path(&self.file_name(operation, "impact.json"));
                }
                _ => {}
            }
        }
        recipe
    }
    pub fn configure_operations(&self, operations: &[&str], state: &Value) {
        let base: Value =
            serde_json::from_slice(&fs::read(self.path("entry.impact.json")).unwrap()).unwrap();
        let circuit = base["circuit"].clone();
        let mut metadata: Value =
            serde_json::from_slice(&fs::read(self.path("noctium.json")).unwrap()).unwrap();
        metadata["contracts"][0]["state"] = state.clone();
        metadata["contracts"][0]["entrypoints"] = json!(
            operations
                .iter()
                .map(|operation| json!({
                    "name": operation,
                    "circuit": "relation",
                    "nativeCircuitFile": self.file_name(operation, "zkir"),
                    "nativePlanFile": self.file_name(operation, "impact.json")
                }))
                .collect::<Vec<_>>()
        );
        fs::write(self.path("noctium.json"), metadata.to_string()).unwrap();
        for operation in operations {
            let circuit_name = self.file_name(operation, "zkir");
            let plan_name = self.file_name(operation, "impact.json");
            let mut plan = base.clone();
            plan["entrypoint"] = json!(operation);
            plan["nativeCircuitFile"] = json!(circuit_name);
            plan["state"] = state.clone();
            fs::write(
                self.path(&circuit_name),
                json!({
                    "version":noctium_runtime::profile::zkir_version(),
                    "do_communications_commitment":true,
                    "instructions":[],
                    "inputs":[],
                    "outputs":[]
                })
                .to_string(),
            )
            .unwrap();
            fs::write(self.path(&plan_name), plan.to_string()).unwrap();
        }
        metadata["circuits"] = json!([circuit]);
        metadata["artifacts"] = self.inventory(operations);
        fs::write(self.path("noctium.json"), metadata.to_string()).unwrap();
        for operation in operations {
            self.record(
                operation,
                &self.file_name(operation, "impact.json"),
                &self.file_name(operation, "zkir"),
            );
        }
    }
    pub fn verified_operation(
        &self,
        directory: &str,
        operation: &str,
        operations: &[&str],
        compiler_digest: &str,
        state: &Value,
    ) -> VerifiedBundle {
        self.configure_operations(operations, state);
        let manifest = assemble(
            self.operation_recipe(operation, compiler_digest),
            &self.path(directory),
        )
        .unwrap();
        let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
        artifacts::verify(&self.path(directory), Some(&pin)).unwrap()
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

pub fn circuit_with_conditions(conditions: usize) -> String {
    json!({
        "version": profile::zkir_version(),
        "do_communications_commitment": true,
        "instructions": vec![json!({"op": "assert", "cond": "0x01"}); conditions],
        "inputs": [],
        "outputs": []
    })
    .to_string()
}

pub fn circuit_with_hashes(count: usize) -> String {
    let hash = |index| {
        json!({
            "op": "persistent_hash",
            "alignment": [{"tag": "atom", "value": {"tag": "field"}}],
            "inputs": ["0x01"],
            "output": format!("%h{index}")
        })
    };
    json!({
        "version": profile::zkir_version(),
        "do_communications_commitment": true,
        "instructions": (0..count).map(hash).collect::<Vec<_>>(),
        "inputs": [],
        "outputs": []
    })
    .to_string()
}

pub fn verifier_with_conditions(conditions: usize) -> Vec<u8> {
    let circuit = load_circuit(circuit_with_conditions(conditions).as_bytes()).unwrap();
    let (_, verifier) = block_on(circuit.keygen(&TestParameters)).unwrap();
    let mut bytes = Vec::new();
    serialize::tagged_serialize(&verifier, &mut bytes).unwrap();
    bytes
}

pub fn rewrite_manifest(root: &Path, manifest: &Manifest) {
    fs::write(
        root.join("manifest.json"),
        artifacts::manifest_bytes(manifest).unwrap(),
    )
    .unwrap();
}

pub fn witness_recipe(fixture: &Fixture) -> Recipe {
    write_witness_metadata(fixture);
    witness_selections(fixture)
}

pub fn write_witness_metadata(fixture: &Fixture) {
    let relation: serde_json::Value =
        serde_json::from_slice(&fs::read(fixture.path("entry.zkir")).unwrap()).unwrap();
    let binding = json!({
        "schemaVersion":1,"kind":"typed-witness-bindings","circuitName":"relation","sourceExport":"main",
        "target":{"kind":"entrypoint","contractName":"Contract","entrypoint":"call",
            "nativeCircuitFile":"Contract.call.zkir","targetProfile":profile::NAME},
        "types":[],"signatures":[],"inputBindings":[],"circuitInputs":[],"circuitOutputs":[],"calls":[],
        "nativeRelation":relation
    });
    write_witness_pair(fixture, &binding);
    let mut metadata: serde_json::Value =
        serde_json::from_slice(&fs::read(fixture.path("noctium.json")).unwrap()).unwrap();
    metadata["hostWitnessPlans"] = json!([{"circuit":"relation","bindingFile":"Contract.call.witness.json",
        "controlFile":"Contract.call.witness.control.json","target":"entrypoint","contract":"Contract",
        "entrypoint":"call","nativeWitnessQualified":false}]);
    metadata["artifacts"] = fixture.inventory(&["call"]);
    metadata["artifacts"].as_array_mut().unwrap().extend([
        json!({"file":"Contract.call.witness.json","role":"witness"}),
        json!({"file":"Contract.call.witness.control.json","role":"witness"}),
    ]);
    fs::write(fixture.path("noctium.json"), metadata.to_string()).unwrap();
}

pub fn witness_selections(fixture: &Fixture) -> Recipe {
    let mut recipe = fixture.recipe();
    recipe.files.push(fixture.selection(
        Role::WitnessBinding,
        "Contract.call.witness.json",
        "call.witness.json",
    ));
    recipe.files.push(fixture.selection(
        Role::WitnessControl,
        "Contract.call.witness.control.json",
        "call.witness.control.json",
    ));
    recipe
}

pub fn write_witness_pair(fixture: &Fixture, binding: &serde_json::Value) {
    let text = serde_json::to_string(binding).unwrap();
    fs::write(fixture.path("call.witness.json"), &text).unwrap();
    fs::write(
        fixture.path("call.witness.control.json"),
        json!({
            "schemaVersion":2,"kind":"host-control","mode":"native","binding":text,"name":"main",
            "types":[],"witnesses":[],"inputs":[],"functions":[{"id":"f","name":"main",
                "parameters":[],"resultType":"Unit","body":[{"tag":"return","value":null}]}],
            "entry":"f","limits":{"maxSteps":1000}
        })
        .to_string(),
    )
    .unwrap();
}
