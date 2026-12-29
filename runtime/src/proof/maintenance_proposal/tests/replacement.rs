use super::*;

#[test]
fn replacement_preserves_written_map_and_moved_coins() {
    use base_crypto::hash::HashOutput;
    use coin_structure::coin::{TokenType, UnshieldedTokenType};
    use onchain_runtime::state::{ChargedState, StateValue};
    use storage::{arena::Sp, storage::HashMap};
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/native-second-authority-rotation-state-fixture.json");
    let fixture: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let bytes = fixture["authorityStateFixture"]["replacement"]["contractStateHex"]
        .as_str()
        .unwrap();
    let mut current: ContractState<Db> = decode(&hex::decode(bytes).unwrap()).unwrap();
    let entry = EntryPointBuf(b"updateValue".to_vec());
    let other = EntryPointBuf(b"readValue".to_vec());
    let key = current.operations.get(&other).unwrap().v4.clone().unwrap();
    let token = TokenType::Unshielded(UnshieldedTokenType(HashOutput([1; 32])));
    current.balance = current.balance.insert(token, 91);
    current.data = ChargedState::new(StateValue::Map(
        HashMap::new().insert(1u8.into(), StateValue::Cell(Sp::new(7u8.into()))),
    ));
    let next = state_after(
        &current,
        &[
            KeyUpdate::Remove(entry.clone()),
            KeyUpdate::Insert(entry.clone(), CircuitVerifier::for_test(key)),
        ],
    )
    .unwrap();
    assert_ne!(next.operations.get(&entry), current.operations.get(&entry));
    assert_eq!(next.operations.get(&other), current.operations.get(&other));
    assert_eq!(next.data, current.data);
    assert_eq!(next.balance, current.balance);
    assert_eq!(
        next.maintenance_authority.counter,
        current.maintenance_authority.counter + 1
    );
}
