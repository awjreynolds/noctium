mod common;
#[path = "common/parameters.rs"]
mod parameters;

use ledger::structure::{ContractAction, ContractDeploy};
use noctium_runtime::{
    CompilerRecord, Db,
    assembly::{Inputs, NativeIntent, assemble, check_submitted_files},
};
use onchain_runtime::state::ContractOperation;
use parameters::TestParameters;
use rand::{Rng, SeedableRng, rngs::StdRng};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};

const WRONG_STATE: &str =
    "deployment intent holds another initial state or verifier key than the checked circuit";

struct Contracts(PathBuf);

impl Contracts {
    fn new(name: &str) -> Self {
        let root =
            std::env::temp_dir().join(format!("noctium-deployment-{name}-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        Self(root)
    }

    fn file(&self, directory: &str, name: &str) -> PathBuf {
        self.0.join(directory).join(name)
    }

    fn assemble(&self, directory: &str, circuit: &Json, left: &str) {
        let plan = common::unsigned_json();
        let mut chain_parameters = Vec::new();
        serialize::tagged_serialize(
            &ledger::structure::INITIAL_PARAMETERS,
            &mut chain_parameters,
        )
        .unwrap();
        let config = json!({
            "inputs": {"left": left, "right": "255", "expected": "510"},
            "state": {"total": "0"}
        });
        assemble(
            Inputs {
                metadata: common::metadata_json(&plan, circuit).to_string().as_bytes(),
                plan: plan.to_string().as_bytes(),
                circuit: circuit.to_string().as_bytes(),
                chain_parameters: &chain_parameters,
                config: config.to_string().as_bytes(),
                ttl_unix: 2_000_000_000,
            },
            &TestParameters,
            &self.0.join(directory),
        )
        .unwrap();
    }

    fn check(&self, directory: &str) -> Result<(), String> {
        let read = |name: &str| Ok(fs::read(self.file(directory, name))?);
        let metadata = fs::read(self.file(directory, "noctium.json")).unwrap();
        let (plan, circuit) = CompilerRecord::from_metadata(&metadata, "BoundedScalars", "apply")
            .unwrap()
            .load(
                &fs::read(self.file(directory, "source-plan.json")).unwrap(),
                &fs::read(self.file(directory, "zkir/apply.zkir")).unwrap(),
            )
            .unwrap();
        let summary = fs::read(self.file(directory, "native-contract.json")).unwrap();
        let summary: Json = serde_json::from_slice(&summary).unwrap();
        check_submitted_files(
            &plan,
            &circuit,
            &BTreeMap::from([("total".into(), json!("0"))]),
            summary["address"].as_str().unwrap(),
            &TestParameters,
            read,
        )
        .map_err(|error| error.to_string())
    }

    fn refuses(&self, directory: &str, name: &str, bytes: &[u8], reason: &str) {
        let path = self.file(directory, name);
        let own = fs::read(&path).unwrap();
        assert_ne!(own, bytes, "{name}");
        fs::write(&path, bytes).unwrap();
        assert_eq!(self.check(directory).unwrap_err(), reason, "{name}");
        fs::write(&path, own).unwrap();
    }
}

impl Drop for Contracts {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn weaker_circuit() -> Json {
    let mut circuit = common::unsigned_circuit();
    let steps = circuit["instructions"].as_array_mut().unwrap();
    let condition = steps
        .iter()
        .position(|step| step["op"] == "assert" && step["cond"] == "%v6")
        .unwrap();
    steps.remove(condition);
    circuit
}

#[test]
fn a_deployment_with_any_file_of_a_weaker_circuit_is_refused() {
    let contracts = Contracts::new("weaker");
    contracts.assemble("strong", &common::unsigned_circuit(), "255");
    contracts.assemble("weak", &weaker_circuit(), "1");
    assert_eq!(contracts.check("strong"), Ok(()));
    assert_eq!(contracts.check("weak"), Ok(()));
    for (name, reason) in [
        (
            "keys/apply.verifier",
            "verifier key was not made from this circuit",
        ),
        (
            "keys/apply.prover",
            "prover key was not made from this circuit",
        ),
        (
            "zkir/apply.bzkir",
            "binary circuit differs from the checked circuit",
        ),
        ("deploy-intent.bin", WRONG_STATE),
        (
            "call-intent.bin",
            "call intent does not satisfy the checked circuit",
        ),
    ] {
        let weak = fs::read(contracts.file("weak", name)).unwrap();
        contracts.refuses("strong", name, &weak, reason);
    }
    assert_eq!(contracts.check("strong"), Ok(()));
}

#[test]
fn intents_of_another_address_are_refused() {
    let contracts = Contracts::new("address");
    for directory in ["own", "other"] {
        contracts.assemble(directory, &common::unsigned_circuit(), "255");
    }
    for (name, reason) in [
        (
            "deploy-intent.bin",
            "deployment intent has another contract address",
        ),
        (
            "call-intent.bin",
            "call intent names another contract or entrypoint",
        ),
    ] {
        let other = fs::read(contracts.file("other", name)).unwrap();
        contracts.refuses("own", name, &other, reason);
    }
}

#[test]
fn a_verifier_key_in_an_older_slot_is_refused() {
    let contracts = Contracts::new("slot");
    contracts.assemble("own", &common::unsigned_circuit(), "255");
    let deployment = fs::read(contracts.file("own", "deploy-intent.bin")).unwrap();
    let mut rng = StdRng::seed_from_u64(1);
    let own = with_operation(&deployment, |_| {});
    fs::write(contracts.file("own", "deploy-intent.bin"), own).unwrap();
    assert_eq!(contracts.check("own"), Ok(()));
    for moved in [
        with_operation(&deployment, |operation| operation.v3 = Some(rng.r#gen())), // old ledger form, refused
        with_operation(&deployment, |operation| operation.v2 = Some(rng.r#gen())), // old ledger form, refused
        with_operation(&deployment, |operation| {
            operation.v3 = Some(StdRng::seed_from_u64(2).r#gen()); // old ledger form, refused
            operation.v4 = None;
        }),
    ] {
        contracts.refuses("own", "deploy-intent.bin", &moved, WRONG_STATE);
    }
}

fn with_operation(intent: &[u8], change: impl FnOnce(&mut ContractOperation)) -> Vec<u8> {
    let intent: NativeIntent = serialize::tagged_deserialize(intent).unwrap();
    let Some(ContractAction::Deploy(deployment)) = intent.actions.iter_deref().next() else {
        panic!("expected a deployment")
    };
    let mut state = deployment.initial_state.clone();
    let name = b"apply"[..].into();
    let mut operation: ContractOperation = (*state.operations.get(&name).unwrap()).clone();
    change(&mut operation);
    state.operations = state.operations.insert(name, operation);
    let changed = NativeIntent::empty(&mut StdRng::seed_from_u64(3), intent.ttl).add_deploy(
        ContractDeploy::<Db> {
            initial_state: state,
            nonce: deployment.nonce,
        },
    );
    let mut bytes = Vec::new();
    serialize::tagged_serialize(&changed, &mut bytes).unwrap();
    bytes
}
