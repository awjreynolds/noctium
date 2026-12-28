#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, MODULUS, Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    load_circuit, prepare,
};
use num_bigint::BigUint;
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes", "values":value})
}

fn little_endian(value: &BigUint, width: usize) -> Vec<u8> {
    let mut bytes = value.to_bytes_le();
    assert!(
        bytes.len() <= width,
        "value does not fit requested byte width"
    );
    bytes.resize(width, 0);
    bytes
}

fn execute(
    plan: &Plan,
    circuit: &CheckedCircuit,
    native: &[u8],
    uint: [u8; 3],
) -> Result<noctium_runtime::Execution> {
    let supplied = BTreeMap::from([
        ("nativeBytes".into(), bytes(native)),
        ("uintBytes".into(), bytes(&uint)),
    ]);
    let initial = create_state(plan, &BTreeMap::new())?;
    let execution = prepare(
        plan,
        &supplied,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, circuit)?, execution.activity_schedule);
    Ok(execution)
}

fn artifacts() -> PathBuf {
    PathBuf::from(
        std::env::var_os("NOCTIUM_CHECKED_FIXED_BYTES_DECODE_DIR")
            .expect("NOCTIUM_CHECKED_FIXED_BYTES_DECODE_DIR"),
    )
}

fn load(stem: &str) -> Result<(Plan, CheckedCircuit)> {
    let directory = artifacts();
    let plan = serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    Ok((plan, circuit))
}

/// Run a readable circuit through the host session, then check its relation.
fn hosted(entrypoint: &str, value: &BigUint) -> Result<Json> {
    let stem = format!("ReadableDecoding.{entrypoint}");
    let control: Json = serde_json::from_slice(&fs::read(
        artifacts().join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding_text = control["binding"].as_str().unwrap();
    let binding: Json = serde_json::from_str(binding_text)?;
    let context = Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: "a".repeat(64),
        operations: vec![],
        providers: vec![],
        commit_capability: "commit".into(),
        limits: Limits::default(),
        capabilities: vec![Capability {
            id: "commit".into(),
            namespace: "noctium".into(),
            key_prefix: "noctium/".into(),
            operations: vec![host::CAS.into()],
        }],
    };
    let mut session = Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("value".into(), bytes(&little_endian(value, 32)))]),
        context,
        Some(&hex::encode(Sha256::digest(binding_text.as_bytes()))),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: entrypoint.into(),
        }),
    )?;
    let status = session.advance()?;
    anyhow::ensure!(
        status["status"] == "completed",
        "session: {}",
        status["status"]
    );
    let completion = session.private_completion(&binding["nativeRelation"])?;
    let (plan, circuit) = load(&stem)?;
    let execution = prepare(
        &plan,
        &serde_json::from_value(completion["inputs"].clone())?,
        &create_state(&plan, &BTreeMap::new())?,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    check(&execution, &circuit)?;
    Ok(execution.returns_json()["decoded"].clone())
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_CHECKED_FIXED_BYTES_DECODE_DIR"]
fn both_decoding_forms_run_in_a_host_session() -> Result<()> {
    let order = "6554484396890773809930967563523245729705921265872317281365359162392183254199";
    let order = order.parse::<BigUint>()?;
    let scalar = |value: &BigUint| json!({"kind":"jubjubScalar", "value":value.to_str_radix(10)});
    let largest = &order - 1u8;
    for form in ["checked", "reduced"] {
        assert_eq!(hosted(form, &largest)?, scalar(&largest), "{form}");
    }
    let above = &order + 7u8;
    assert_eq!(hosted("reduced", &above)?, scalar(&BigUint::from(7u8)));
    let refusal = hosted("checked", &above).unwrap_err().to_string();
    assert_eq!(refusal, "session: \"failed\"");
    Ok(())
}

/// A contract stores used notes as bytes and pays the credit of the decoded value. Compact refuses
/// a note outside the field in its cast from Bytes to Field, and `fromBytes` does the same.
#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_CHECKED_FIXED_BYTES_DECODE_DIR"]
fn a_note_is_paid_once_for_every_encoding() -> Result<()> {
    let (credit_plan, credit_circuit) = load("UsedNotes.credit")?;
    let (pay_plan, pay_circuit) = load("UsedNotes.pay")?;
    let modulus = BigUint::parse_bytes(MODULUS.as_bytes(), 10).expect("valid field modulus");
    let run = |plan: &Plan, circuit: &CheckedCircuit, inputs, state: &_| -> Result<_> {
        let execution = prepare(
            plan,
            &inputs,
            state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        check(&execution, circuit)?;
        Ok(execution)
    };
    let initial = create_state(
        &credit_plan,
        &BTreeMap::from([("spent".into(), json!([])), ("credits".into(), json!([]))]),
    )?;
    let account = BTreeMap::from([("account".into(), json!("7"))]);
    let credited = run(&credit_plan, &credit_circuit, account, &initial)?;
    let note =
        |value: &BigUint| BTreeMap::from([("note".into(), bytes(&little_endian(value, 32)))]);
    let seven = BigUint::from(7u8);
    let paid = run(&pay_plan, &pay_circuit, note(&seven), &credited.after.state)?;
    assert_eq!(paid.returns_json()["paid"], json!("50"));
    exact::refused(
        run(&pay_plan, &pay_circuit, note(&seven), &paid.after.state),
        "native circuit assertion or preimage check failed",
    );

    // A witness from a decoder that reduces pays the same credit again. Only the constraints stand
    // between such a witness and the ledger.
    let mut reducing = pay_plan.clone();
    reducing.circuit.outputs[0].expression = serde_json::from_value(json!({
        "tag":"fromBytes32", "type":"Native", "value":{"tag":"reference", "name":"note"}
    }))?;
    run(&reducing, &pay_circuit, note(&seven), &credited.after.state)?;
    let mut encoding = &seven + &modulus;
    let mut refused = 0;
    while encoding.bits() <= 256 {
        exact::refused(
            run(&pay_plan, &pay_circuit, note(&encoding), &paid.after.state),
            "helper assertion failed",
        );
        let second = prepare(
            &reducing,
            &note(&encoding),
            &paid.after.state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(second.returns_json()["paid"], json!("50"));
        exact::refused(
            check(&second, &pay_circuit),
            "native circuit assertion or preimage check failed",
        );
        encoding += &modulus;
        refused += 1;
    }
    assert!(refused >= 1);
    Ok(())
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_CHECKED_FIXED_BYTES_DECODE_DIR"]
fn checked_fixed_bytes_decode_enforces_native_and_uint_boundaries() -> Result<()> {
    let (plan, circuit) = load("CheckedFixedBytesDecode.decode")?;
    let modulus = BigUint::parse_bytes(MODULUS.as_bytes(), 10).expect("valid field modulus");
    let native_maximum = &modulus - BigUint::from(1u8);

    let valid = execute(
        &plan,
        &circuit,
        &[little_endian(&native_maximum, 32), vec![0]].concat(),
        [255, 255, 0],
    )?;
    let returns = valid.returns_json();
    assert_eq!(
        returns.get("nativeValue"),
        Some(&json!(native_maximum.to_str_radix(10)))
    );
    assert_eq!(returns.get("uintValue"), Some(&json!("65535")));

    let noncanonical = little_endian(&modulus, 32);
    refused(
        execute(
            &plan,
            &circuit,
            &[noncanonical, vec![0]].concat(),
            [0, 0, 0],
        ),
        "helper assertion failed",
    );

    let nonzero_tail = [&little_endian(&BigUint::from(513u16), 32)[..], &[1][..]].concat();
    refused(
        execute(&plan, &circuit, &nonzero_tail, [0, 0, 0]),
        "helper assertion failed",
    );

    refused(
        execute(
            &plan,
            &circuit,
            &[little_endian(&native_maximum, 32), vec![0]].concat(),
            [0, 0, 1],
        ),
        "unsigned value outside declared type",
    );
    Ok(())
}
