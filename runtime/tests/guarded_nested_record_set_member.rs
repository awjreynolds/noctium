#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
use onchain_runtime::state::StateValue;
use refusal::{refused, refused_in};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

fn bytes(value: u8) -> Value {
    let raw = [value; 32];
    json!({"kind":"bytes", "values":raw.as_slice()})
}

fn inputs(owner: u8, active: bool, amount: u16, enabled: bool) -> BTreeMap<String, Value> {
    BTreeMap::from([
        ("owner".into(), bytes(owner)),
        ("active".into(), json!(active)),
        ("amount".into(), json!(amount.to_string())),
        ("enabled".into(), json!(enabled)),
    ])
}

#[test]
#[ignore = "requires generated artifacts in NOCTIUM_GUARDED_RECORD_SET_DIR"]
fn guarded_nested_record_membership_binds_public_result() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_GUARDED_RECORD_SET_DIR").expect("NOCTIUM_GUARDED_RECORD_SET_DIR"),
    );
    let seed: Plan = serde_json::from_reader(File::open(
        directory.join("GuardedNestedRecordSetMember.seed.impact.json"),
    )?)?;
    let seed_circuit = load_circuit(File::open(
        directory.join("GuardedNestedRecordSetMember.seed.zkir"),
    )?)?;
    let inspect: Plan = serde_json::from_reader(File::open(
        directory.join("GuardedNestedRecordSetMember.inspect.impact.json"),
    )?)?;
    let inspect_circuit = load_circuit(File::open(
        directory.join("GuardedNestedRecordSetMember.inspect.zkir"),
    )?)?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let mut state = create_state(&inspect, &BTreeMap::from([("buckets".into(), json!([]))]))?;
    for (owner, active, amount) in [(0x11, true, 513), (0x22, true, 513), (0x22, false, 514)] {
        let seed_inputs = inputs(owner, active, amount, false);
        let mut seed_inputs = seed_inputs;
        seed_inputs.remove("enabled");
        let execution = prepare(&seed, &seed_inputs, &state, params, address)?;
        assert_eq!(
            check(&execution, &seed_circuit)?,
            execution.activity_schedule
        );
        assert!(execution.returns_json().is_empty());
        state = execution.after.state;
    }
    let StateValue::Array(slots) = state.get_ref() else {
        anyhow::bail!("expected root state array");
    };
    let Some(StateValue::Map(buckets)) = slots.get(0) else {
        anyhow::bail!("expected owner Map");
    };
    assert_eq!(buckets.size(), 2);
    let owner_a: AlignedValue = [0x11u8; 32].into();
    let owner_b: AlignedValue = [0x22u8; 32].into();
    assert!(buckets.get(&owner_a).is_some());
    assert!(buckets.get(&owner_b).is_some());

    for (owner, active, amount, enabled, expected) in [
        (0x11, true, 513, true, true),
        (0x11, false, 514, true, false),
        (0x11, true, 514, true, false),
        (0x22, true, 513, true, true),
        (0x22, false, 514, true, true),
        (0x33, true, 513, false, false),
    ] {
        let mut execution = prepare(
            &inspect,
            &inputs(owner, active, amount, enabled),
            &state,
            params,
            address,
        )?;
        assert_eq!(
            check(&execution, &inspect_circuit)?,
            execution.activity_schedule
        );
        assert_eq!(execution.returns_json()["isPresent"], json!(expected));
        assert_eq!(execution.after.state, state);
        if owner == 0x11 && active && amount == 513 {
            // The last public output is the selected record membership result.
            let result = execution
                .preimage
                .public_transcript_outputs
                .last_mut()
                .expect("membership public output");
            assert_eq!(*result, Fr::from(1u64));
            *result = Fr::from(0u64);
            refused_in(
                "flipped public membership result reused the checked relation",
                execution.preimage.check(inspect_circuit.as_ir()),
                "Public transcript input mismatch",
            );
        }
    }
    refused(
        prepare(
            &inspect,
            &inputs(0x33, true, 513, true),
            &state,
            params,
            address,
        ),
        "native map membership query rejected",
    );
    Ok(())
}
