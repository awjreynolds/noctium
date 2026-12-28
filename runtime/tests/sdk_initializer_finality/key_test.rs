#[path = "../common/bundles.rs"]
mod bundles;
#[path = "../common/refusal.rs"]
mod refusal;

use super::{SEEDS, encode, load_actions};
use base_crypto::fab::AlignedValue;
use bundles::{circuit_with_conditions, parameters::TestParameters};
use ledger::structure::ContractDeploy;
use noctium_runtime::{Db, circuit_keys::CircuitKeys, load_circuit};
use onchain_runtime::state::{
    ChargedState, ContractOperation, ContractState, EntryPointBuf, StateValue,
};
use rand::{Rng, SeedableRng, rngs::StdRng};
use refusal::refused_in;
use std::{fs, path::Path};
use storage::arena::Sp;

fn operation_with_conditions(conditions: usize) -> ContractOperation {
    let circuit = load_circuit(circuit_with_conditions(conditions).as_bytes()).unwrap();
    let keys = CircuitKeys::derive("inspect", &circuit, &TestParameters).unwrap();
    keys.verifier_key().operation()
}

fn write_actions(directory: &Path, operation: &ContractOperation) {
    for seed in SEEDS {
        let values: [AlignedValue; 2] = [u16::try_from(seed).unwrap().into(), 0_u8.into()];
        let cells = values.map(|value| StateValue::Cell(Sp::new(value)));
        let mut state = ContractState::<Db> {
            data: ChargedState::new(StateValue::Array(cells.to_vec().into())),
            ..Default::default()
        };
        let entry = EntryPointBuf(b"inspect".to_vec());
        state.operations = state.operations.insert(entry, operation.clone());
        let deploy = ContractDeploy::new(&mut StdRng::seed_from_u64(seed), state);
        let file = directory.join(format!("{seed}.deploy.bin"));
        fs::write(file, encode(&deploy).unwrap()).unwrap();
    }
}

#[test]
fn a_prepared_deployment_needs_the_key_of_the_inspect_circuit() {
    let directory = format!("noctium-initializer-keys-{}", std::process::id());
    let directory = std::env::temp_dir().join(directory);
    fs::create_dir(&directory).unwrap();
    let own = operation_with_conditions(2);
    let mut beside = own.clone();
    beside.v3 = Some(StdRng::seed_from_u64(1).r#gen()); // old ledger form, refused
    for (case, operation, reason) in [
        ("the own key", own.clone(), "deploy corpus pin"),
        (
            "the key of a circuit with one condition less",
            operation_with_conditions(1),
            "wrong inspect operation",
        ),
        (
            "an older key beside the own key",
            beside,
            "wrong inspect operation",
        ),
        (
            "no key",
            ContractOperation::new(None, None),
            "wrong inspect operation",
        ),
    ] {
        write_actions(&directory, &operation);
        refused_in(case, load_actions(&directory, &own), reason);
    }
    fs::remove_dir_all(directory).unwrap();
}
