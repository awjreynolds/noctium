//! Single-event challenges for the emitted v1 logs and the native intent boundary.

#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value, ValueAtom};
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, artifacts, assembly, check, create_state, load_circuit,
    prepare,
};
use onchain_runtime::{
    ops::{LogEventType, Op},
    result_mode::ResultModeVerify,
    state::StateValue,
};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use storage::arena::Sp;
use transient_crypto::{curve::Fr, repr::FieldRepr};

type Inputs = BTreeMap<String, Json>;

fn root() -> Result<PathBuf> {
    Ok(PathBuf::from(env::var("NOCTIUM_EVENT_BOUNDARIES_DIR")?))
}

fn load(folder: &str, stem: &str) -> Result<(Plan, CheckedCircuit)> {
    let dir = root()?.join(folder);
    Ok((
        serde_json::from_reader(fs::File::open(dir.join(format!("{stem}.impact.json")))?)?,
        load_circuit(fs::File::open(dir.join(format!("{stem}.zkir")))?)?,
    ))
}

fn execute(plan: &Plan, inputs: &Inputs) -> Result<Execution> {
    let seed = create_state(plan, &BTreeMap::new())?;
    prepare(
        plan,
        inputs,
        &seed,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
}

fn bytes(size: usize, start: usize) -> Json {
    json!({"kind":"bytes","values":(0..size).map(|index| (start+index) as u8).collect::<Vec<_>>()})
}

fn payload(execution: &Execution, index: usize, length: u32) -> Vec<u8> {
    let event = &execution.logs[index];
    assert_eq!(event.version, 1);
    let StateValue::Cell(data) = &event.data else {
        panic!("expected event cell")
    };
    assert_eq!(
        data.alignment,
        Alignment::singleton(AlignmentAtom::Bytes { length })
    );
    let [atom] = data.value.0.as_slice() else {
        panic!("expected event bytes")
    };
    assert!(atom.0.len() <= length as usize);
    let mut raw = atom.0.clone();
    raw.resize(length as usize, 0);
    raw
}

// Encode the exact public push/log pair. Each challenge first locates one
// unmodified pair in the checked transcript, keeping all witness data fixed.
fn log_fields(tag: u8, payload: &[u8]) -> Vec<Fr> {
    let data = AlignedValue {
        value: Value(vec![ValueAtom::from(payload)]),
        alignment: Alignment::singleton(AlignmentAtom::Bytes {
            length: payload.len() as u32,
        }),
    };
    let value: StateValue<Db> = StateValue::Array(
        vec![
            StateValue::Cell(Sp::new(1u32.into())),
            StateValue::Cell(Sp::new(tag.into())),
            StateValue::Cell(Sp::new(data)),
        ]
        .into(),
    );
    let push: Op<ResultModeVerify, Db> = Op::Push {
        storage: false,
        value: value.try_into_checked().expect("valid native event"),
    };
    let mut fields = Vec::new();
    push.field_repr(&mut fields);
    Op::<ResultModeVerify, Db>::Log.field_repr(&mut fields);
    fields
}

fn reject_replacement(
    execution: &mut Execution,
    circuit: &CheckedCircuit,
    original: &[Fr],
    replacement: &[Fr],
) {
    let tape = &mut execution.preimage.public_transcript_inputs;
    let locations: Vec<_> = tape
        .windows(original.len())
        .enumerate()
        .filter_map(|(i, window)| (window == original).then_some(i))
        .collect();
    let [start] = locations.as_slice() else {
        panic!("expected one copy of the original event")
    };
    assert_ne!(original, replacement);
    let saved = tape.clone();
    tape.splice(*start..*start + original.len(), replacement.iter().copied());
    refused_in(
        "accepted altered event",
        execution.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
    execution.preimage.public_transcript_inputs = saved;
}

fn challenge(
    execution: &mut Execution,
    circuit: &CheckedCircuit,
    tag: u8,
    payload: &[u8],
    change: impl FnOnce(&mut [u8]),
) {
    let mut altered = payload.to_vec();
    change(&mut altered);
    reject_replacement(
        execution,
        circuit,
        &log_fields(tag, payload),
        &log_fields(tag, &altered),
    );
}

#[test]
#[ignore = "requires StandardEventFlagBranches ledger artifacts"]
fn isolated_event_fields_bind_both_physical_arms_and_amounts() -> Result<()> {
    let (plan, circuit) = load(
        "StandardEventFlagBranches",
        "EventFlagBranches.emitFlagBranches",
    )?;
    let reference: Json = serde_json::from_str(include_str!(
        "../../tests/standard-event-flag-branches-compact.json"
    ))?;
    let mut inputs: Inputs = serde_json::from_value(reference["nativeInputs"].clone())?;
    for (present, route) in [(false, false), (false, true), (true, false), (true, true)] {
        inputs.insert("present".into(), json!(present));
        inputs.insert("route".into(), json!(route));
        let mut execution = execute(&plan, &inputs)?;
        check(&execution, &circuit)?;
        let receive = payload(&execution, 0, 578);
        assert_eq!((receive[32], receive[545]), (present as u8, route as u8));
        assert_eq!(
            json!(receive[33..545]),
            inputs["receiveCiphertext"]["values"]
        );
        assert_eq!(json!(receive[546..]), inputs["receiveContract"]["values"]);
        for flag in [32, 545] {
            challenge(&mut execution, &circuit, 1, &receive, |p| p[flag] ^= 1);
        }
        let mint = payload(&execution, 1, 81);
        assert_eq!(mint[64], present as u8);
        assert!(mint[65..].iter().any(|byte| *byte != 0));
        challenge(&mut execution, &circuit, 2, &mint, |p| {
            p[..64].rotate_left(32)
        });
        let burn = payload(&execution, 2, 49);
        assert_eq!(burn[32], route as u8);
        assert!(burn[33..].iter().any(|byte| *byte != 0));
        challenge(&mut execution, &circuit, 3, &burn, |p| p.swap(31, 32));
        challenge(&mut execution, &circuit, 3, &burn, |p| p[0] ^= 1);
        for (i, tag, width, is_user, user, contract) in [
            (3, 4, 145, present, "spendUserKey", "spendContract"),
            (4, 5, 145, route, "receiveUserKey", "receiveAddress"),
            (
                5,
                7,
                113,
                route,
                "unshieldedBurnUserKey",
                "unshieldedBurnContract",
            ),
        ] {
            let data = payload(&execution, i, width);
            assert_eq!(data[0], is_user as u8);
            assert_eq!(json!(data[1..33]), inputs[user]["values"]);
            assert_eq!(json!(data[33..65]), inputs[contract]["values"]);
            challenge(&mut execution, &circuit, tag, &data, |p| p[0] ^= 1);
            if tag == 4 {
                challenge(&mut execution, &circuit, tag, &data, |p| p[129] ^= 1);
            }
            if tag == 5 {
                let mut omitted = data.clone();
                let offset = if is_user { 33 } else { 1 };
                omitted.drain(offset..offset + 32);
                reject_replacement(
                    &mut execution,
                    &circuit,
                    &log_fields(tag, &data),
                    &log_fields(tag, &omitted),
                );
                let mut bad = inputs.clone();
                bad.remove(if is_user { contract } else { user });
                refused(
                    execute(&plan, &bad),
                    "complete preparation is missing circuit inputs: receive",
                );
            }
        }
        check(&execution, &circuit)?;
        let mut bad = inputs.clone();
        bad.get_mut("receiveCiphertext").unwrap()["values"]
            .as_array_mut()
            .unwrap()
            .pop();
        refused(
            execute(&plan, &bad),
            "invalid input 'receiveCiphertext': byte input length mismatch",
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires StandardEvents ledger artifacts"]
fn catalog_binds_spend_mint_and_pause_order() -> Result<()> {
    let (plan, circuit) = load("StandardEvents", "StandardEvents.Token.logCatalog")?;
    let mut inputs = BTreeMap::from([
        ("commitment".into(), bytes(32, 1)),
        ("domain".into(), bytes(32, 225)),
        ("ciphertext".into(), bytes(512, 1)),
        ("memo".into(), bytes(256, 2)),
        ("value".into(), json!("0")),
    ]);
    for amount in [0u128, (1u128 << 127) + 0x10203] {
        inputs.insert("value".into(), json!(amount.to_string()));
        let mut execution = execute(&plan, &inputs)?;
        check(&execution, &circuit)?;
        let mint = payload(&execution, 6, 80);
        assert_eq!(json!(mint[..32]), inputs["domain"]["values"]);
        assert_eq!(json!(mint[32..64]), inputs["commitment"]["values"]);
        assert_eq!(mint[64..], amount.to_le_bytes());
        challenge(&mut execution, &circuit, 6, &mint, |p| {
            p[..64].rotate_left(32)
        });
        let paused = log_fields(8, &[]);
        let resumed = log_fields(9, &[]);
        reject_replacement(
            &mut execution,
            &circuit,
            &[paused.clone(), resumed.clone()].concat(),
            &[resumed, paused].concat(),
        );
        check(&execution, &circuit)?;
    }
    inputs.insert(
        "value".into(),
        json!("340282366920938463463374607431768211456"),
    );
    refused(
        execute(&plan, &inputs),
        "invalid input 'value': unsigned value outside declared type",
    );

    let (plan, circuit) = load("StandardEvents", "StandardEvents.Token.logHelperSpend")?;
    let mut inputs = BTreeMap::from([
        ("active".into(), json!(true)),
        ("nullifier".into(), bytes(32, 1)),
    ]);
    let mut execution = execute(&plan, &inputs)?;
    check(&execution, &circuit)?;
    let original = payload(&execution, 1, 32);
    inputs.get_mut("nullifier").unwrap()["values"][31] = json!(33);
    let other = execute(&plan, &inputs)?;
    check(&other, &circuit)?;
    let changed = payload(&other, 1, 32);
    assert_eq!(original[..31], changed[..31]);
    assert_eq!((original[31], changed[31]), (32, 33));
    reject_replacement(
        &mut execution,
        &circuit,
        &log_fields(0, &original),
        &log_fields(0, &changed),
    );
    for width in [31, 33] {
        inputs.insert("nullifier".into(), bytes(width, 1));
        refused(
            execute(&plan, &inputs),
            "invalid input 'nullifier': byte input length mismatch",
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires GuardedSpendEvent ledger artifacts"]
fn inactive_spend_cannot_replace_an_active_send() -> Result<()> {
    let (plan, circuit) = load("GuardedSpendEvent", "GuardedSpendEvent.logGuardedSpend")?;
    for user in [false, true] {
        let mut inputs = BTreeMap::from([
            ("active".into(), json!(true)),
            ("isUser".into(), json!(user)),
            ("userKey".into(), bytes(32, 1)),
            ("contractAddress".into(), bytes(32, 2)),
            ("domain".into(), bytes(32, 3)),
            ("token".into(), bytes(32, 4)),
            ("amount".into(), json!("513")),
        ]);
        let mut active = execute(&plan, &inputs)?;
        check(&active, &circuit)?;
        assert_eq!(active.logs.len(), 1);
        assert_eq!(active.logs[0].event_type, LogEventType::UnshieldedSpend);
        let data = payload(&active, 0, 145);
        assert_eq!(data[0], user as u8);
        assert_eq!(json!(data[1..33]), inputs["userKey"]["values"]);
        assert_eq!(json!(data[33..65]), inputs["contractAddress"]["values"]);
        inputs.insert("active".into(), json!(false));
        let inactive = execute(&plan, &inputs)?;
        check(&inactive, &circuit)?;
        assert!(inactive.logs.is_empty());
        active.preimage.public_transcript_inputs =
            inactive.preimage.public_transcript_inputs.clone();
        refused(
            active.preimage.check(circuit.as_ir()),
            "Public transcript input mismatch",
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires an authenticated EventAssertionRollback bundle and emitted artifacts"]
fn rejected_assertion_produces_no_call_intent_or_state_files() -> Result<()> {
    let digest = env::var("NOCTIUM_EVENT_ROLLBACK_MANIFEST_SHA256")?;
    let bundle = artifacts::verify(&root()?.join("bundle"), Some(&digest))?;
    let config = |allowed: bool| {
        serde_json::to_vec(&json!({"inputs":{"allowed":allowed},"state":{}}))
    };
    let parameters = noctium_runtime::circuit_keys::local_parameters()?;
    let mut chain_parameters = Vec::new();
    serialize::tagged_serialize(&INITIAL_PARAMETERS, &mut chain_parameters)?;
    let assembled = |allowed, output: &std::path::Path| {
        assembly::assemble_verified(
            &bundle,
            &config(allowed)?,
            &chain_parameters,
            2_000_000_000,
            &parameters,
            output,
        )
    };
    let output = root()?.join(format!("retry-{:016x}", rand::random::<u64>()));
    let error = assembled(false, &output).unwrap_err();
    assert_eq!(
        error.to_string(),
        "constructor preimage rejected by official checker"
    );
    assert!(
        !output.exists(),
        "failed assertion published a transaction artifact"
    );
    let result = assembled(true, &output)?;
    assert_eq!(result["officialConstructorPreimageChecked"], true);
    assert_eq!(result["nativeSerializationRoundtrip"], true);
    assert_eq!(result["transactionSubmitted"], false);
    assert_ne!(result["initialStateSha256"], result["predictedStateSha256"]);
    assert!(output.join("call-intent.bin").is_file());
    assert!(output.join("predicted-state.bin").is_file());
    fs::remove_dir_all(output)?;
    Ok(())
}
