#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

fn bytes(values: Vec<u8>) -> Json {
    json!({"kind":"bytes", "values":values})
}

fn inputs(first: bool, second: bool, selector: Vec<u8>) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("target".into(), bytes(vec![0x11; 32])),
        ("entryHash".into(), bytes(selector)),
        ("firstEnabled".into(), json!(first)),
        ("secondEnabled".into(), json!(second)),
    ])
}

#[test]
#[ignore = "requires fresh NativeCallClaims duplicate artifacts"]
fn identical_raw_claim_payloads_keep_distinct_sequences() -> anyhow::Result<()> {
    let artifacts = PathBuf::from(std::env::var("NOCTIUM_DUPLICATE_RAW_CLAIMS_DIR")?);
    let oracle: Json = serde_json::from_reader(File::open(artifacts.join("compact.json"))?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    let plan: Plan = serde_json::from_reader(File::open(
        artifacts.join("NativeCallClaims.duplicate.impact.json"),
    )?)?;
    let relation = load_circuit(File::open(
        artifacts.join("NativeCallClaims.duplicate.zkir"),
    )?)?;
    let state = create_state(&plan, &BTreeMap::from([("marker".into(), json!("9"))]))?;
    let caller = ContractAddress(HashOutput([0x33; 32]));
    let target = ContractAddress(HashOutput([0x11; 32]));
    let selector = HashOutput([0x22; 32]);

    for (case_index, (first, second, expected_count)) in [
        (true, true, 2usize),
        (true, false, 1),
        (false, true, 1),
        (false, false, 0),
    ]
    .into_iter()
    .enumerate()
    {
        let oracle = &oracle["cases"][case_index];
        assert_eq!(oracle["firstEnabled"], first);
        assert_eq!(oracle["secondEnabled"], second);
        let execution = prepare(
            &plan,
            &inputs(first, second, vec![0x22; 32]),
            &state,
            &INITIAL_PARAMETERS,
            caller,
        )?;
        check(&execution, &relation)?;
        assert_eq!(execution.after.state, state);
        assert_eq!(execution.returns_json()["firstWasEnabled"], first);
        let mut claims: Vec<_> = execution
            .after
            .effects
            .claimed_contract_calls
            .iter()
            .collect();
        claims.sort_by_key(|claim| (***claim).into_inner().0);
        assert_eq!(claims.len(), expected_count);
        assert_eq!(oracle["claims"].as_array().unwrap().len(), expected_count);
        for (index, claim) in claims.iter().enumerate() {
            let (sequence, address, entry_hash, commitment) = (***claim).into_inner();
            assert_eq!(sequence, index as u64);
            assert_eq!(address, target);
            assert_eq!(entry_hash, selector);
            assert_eq!(commitment, Fr::from(17u64));
            assert_eq!(oracle["claims"][index]["sequence"], sequence.to_string());
            assert_eq!(oracle["claims"][index]["target"], hex::encode(address.0.0));
            assert_eq!(
                oracle["claims"][index]["selector"],
                hex::encode(entry_hash.0)
            );
            assert_eq!(oracle["claims"][index]["commitment"], "44");
        }
    }

    exact::refused(
        prepare(
            &plan,
            &inputs(true, true, vec![0x22; 31]),
            &state,
            &INITIAL_PARAMETERS,
            caller,
        ),
        "invalid input 'entryHash': byte input length mismatch",
    );

    for altered in [
        inputs(false, true, vec![0x22; 32]),
        inputs(true, true, vec![0x23; 32]),
    ] {
        let original = prepare(
            &plan,
            &inputs(true, true, vec![0x22; 32]),
            &state,
            &INITIAL_PARAMETERS,
            caller,
        )?;
        let changed = prepare(&plan, &altered, &state, &INITIAL_PARAMETERS, caller)?;
        check(&changed, &relation)?;
        let mut forged = original.preimage;
        forged.public_transcript_inputs = changed.preimage.public_transcript_inputs.clone();
        refused(
            forged.check(relation.as_ir()),
            "Public transcript input mismatch",
        );
    }
    Ok(())
}
