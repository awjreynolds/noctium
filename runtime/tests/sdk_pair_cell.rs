#[path = "common/cell_snapshot.rs"]
mod cell_snapshot;

use cell_snapshot::{Snapshot, read_tagged_cell};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Db, Plan,
    artifacts::digest,
    check,
    collection_ffi::noctium_ledger_collection_size,
    create_state,
    native_ffi::{INVALID_ARGUMENT, OK, noctium_native_result_free},
    prepare,
    zkir::IrSource,
};
use onchain_runtime::state::ChargedState;
use serde_json::{Value, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf, sync::Mutex};

// Snapshot calls share a process-wide FFI work quota.
static FFI: Mutex<()> = Mutex::new(());
const CONTRACTS: [&str; 2] = ["PairWitness", "PairCallArguments"];

struct Claim {
    bytes: Vec<u8>,
    json: Value,
    path: PathBuf,
}

impl Claim {
    fn load(contract: &str) -> anyhow::Result<Self> {
        let dir = PathBuf::from(env::var("NOCTIUM_PAIR_ARTIFACT_DIR")?);
        let path = dir.join(format!("TypedWitness.{contract}.claim"));
        let bytes = fs::read(path.with_extension("claim.impact.json"))?;
        let json: Value = serde_json::from_slice(&bytes)?;
        assert_eq!(json["schemaVersion"], 2);
        assert_eq!(
            json["state"],
            json!([{"name":"total","kind":{"cell":"UIntRange<256>"}}])
        );
        Ok(Self { bytes, json, path })
    }

    fn initial_state(&self, total: &str) -> anyhow::Result<ChargedState<Db>> {
        let plan = serde_json::from_slice(&self.bytes)?;
        create_state(&plan, &BTreeMap::from([("total".into(), json!(total))]))
    }
}

#[test]
#[ignore = "requires emitted pair plans in NOCTIUM_PAIR_ARTIFACT_DIR"]
fn reads_pair_claims_initial_and_written_uint8_bounds() -> anyhow::Result<()> {
    let _guard = FFI.lock().unwrap_or_else(|error| error.into_inner());
    for contract in CONTRACTS {
        let claim = Claim::load(contract)?;
        let plan: Plan = serde_json::from_slice(&claim.bytes)?;
        let initial = claim.initial_state("0")?;
        let snapshot = Snapshot::new(claim.bytes.clone(), initial.clone());
        assert_eq!(
            snapshot.read("total"),
            Ok(json!({"abiVersion":1,"kind":"cell","value":"0"})),
            "{contract} initial total"
        );

        let circuit = IrSource::load(fs::File::open(claim.path.with_extension("claim.zkir"))?)?;
        let execution = prepare(
            &plan,
            &BTreeMap::from([
                ("expected".into(), json!("255")),
                ("request.amount".into(), json!("7")),
                ("request.okay".into(), json!("0")),
                ("$helper7".into(), json!("255")),
                ("$helper8".into(), json!("1")),
            ]),
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        check(&execution, &circuit)?;
        let snapshot = Snapshot::new(claim.bytes, execution.after.state);
        assert_eq!(
            snapshot.read("total"),
            Ok(json!({"abiVersion":1,"kind":"cell","value":"255"})),
            "{contract} written total"
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires emitted pair plans in NOCTIUM_PAIR_ARTIFACT_DIR"]
fn rejects_out_of_range_uint8_and_digest_mismatches() -> anyhow::Result<()> {
    let _guard = FFI.lock().unwrap_or_else(|error| error.into_inner());
    let claim = Claim::load("PairWitness")?;
    let state = claim.initial_state("255")?;
    let snapshot = Snapshot::new(claim.bytes.clone(), state);
    let incorrect_digest = "0".repeat(64);
    assert_ne!(incorrect_digest, digest(&claim.bytes));
    assert_ne!(incorrect_digest, digest(&snapshot.state));
    assert_eq!(
        snapshot.get("total", &incorrect_digest),
        Err(INVALID_ARGUMENT),
        "state digest"
    );
    assert_eq!(
        read_tagged_cell(
            &claim.bytes,
            &snapshot.state,
            &incorrect_digest,
            &digest(&snapshot.state),
            "total",
        ),
        Err(INVALID_ARGUMENT),
        "plan digest"
    );

    let mut wider: Plan = serde_json::from_slice(&claim.bytes)?;
    wider.state[0].kind = json!({"cell":"UIntRange<512>"});
    let out_of_range = create_state(&wider, &BTreeMap::from([("total".into(), json!("256"))]))?;
    let invalid = Snapshot::new(claim.bytes, out_of_range);
    assert_eq!(invalid.read("total"), Err(INVALID_ARGUMENT), "256");
    Ok(())
}

#[test]
#[ignore = "requires emitted pair plans in NOCTIUM_PAIR_ARTIFACT_DIR"]
fn rejects_malformed_pair_plan_bindings_and_schema_versions() -> anyhow::Result<()> {
    let _guard = FFI.lock().unwrap_or_else(|error| error.into_inner());
    let claim = Claim::load("PairCallArguments")?;
    let state = claim.initial_state("0")?;
    let mut empty_bindings = claim.json.clone();
    empty_bindings["circuit"]["sharedBindings"] = json!([]);
    let mut shadowed_binding = claim.json.clone();
    shadowed_binding["circuit"]["sharedBindings"][0][0] = json!("expected");
    let mut duplicate_call_inputs = claim.json.clone();
    duplicate_call_inputs["callInputs"] = json!(["request.amount", "request.amount"]);
    let mut undeclared_call_input = claim.json.clone();
    undeclared_call_input["callInputs"] = json!(["missing"]);
    let mut public_call_input = claim.json.clone();
    public_call_input["callInputs"] = json!(["expected"]);
    let mut downgraded_schema = claim.json.clone();
    downgraded_schema["schemaVersion"] = json!(1);
    let mut unsupported_schema = claim.json;
    unsupported_schema["schemaVersion"] = json!(3);

    for (problem, plan) in [
        ("absent shared bindings", empty_bindings),
        ("shared binding shadows an input", shadowed_binding),
        ("duplicate call input", duplicate_call_inputs),
        ("undeclared call input", undeclared_call_input),
        ("public call input", public_call_input),
        ("schema downgrade", downgraded_schema),
        ("unknown schema version", unsupported_schema),
    ] {
        let snapshot = Snapshot::new(serde_json::to_vec(&plan)?, state.clone());
        assert_eq!(snapshot.read("total"), Err(INVALID_ARGUMENT), "{problem}");
    }
    Ok(())
}

fn map_size(plan: &[u8], state: &[u8]) -> anyhow::Result<i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion":1, "planSha256":digest(plan), "stateSha256":digest(state),
        "name":"items", "keys":[],
    }))?;
    let mut token = u64::MAX;
    let status = unsafe {
        noctium_ledger_collection_size(
            request.as_ptr(),
            request.len(),
            plan.as_ptr(),
            plan.len(),
            state.as_ptr(),
            state.len(),
            &mut token,
        )
    };
    if status == OK {
        assert_eq!(noctium_native_result_free(token), OK);
    } else {
        assert_eq!(token, 0, "rejected collection read returned a result token");
    }
    Ok(status)
}

#[test]
#[ignore = "requires emitted pair plans in NOCTIUM_PAIR_ARTIFACT_DIR"]
fn collection_size_requires_schema_two_without_shared_bindings() -> anyhow::Result<()> {
    let _guard = FFI.lock().unwrap_or_else(|error| error.into_inner());
    let mut claim = Claim::load("PairWitness")?;
    claim.json["state"] =
        json!([{"name":"items","kind":{"map":["UIntRange<256>","UIntRange<256>"]}}]);
    let plan = serde_json::from_value(claim.json.clone())?;
    let state = create_state(&plan, &BTreeMap::from([("items".into(), json!([]))]))?;
    let v2 = serde_json::to_vec(&claim.json)?;
    let snapshot = Snapshot::new(v2.clone(), state);
    assert_eq!(map_size(&v2, &snapshot.state)?, INVALID_ARGUMENT);

    claim.json["circuit"]["sharedBindings"] = json!([]);
    claim.json["circuit"]["outputs"] = json!([]);
    let unshared = serde_json::to_vec(&claim.json)?;
    assert_eq!(map_size(&unshared, &snapshot.state)?, OK);
    claim.json["schemaVersion"] = json!(1);
    let v1 = serde_json::to_vec(&claim.json)?;
    assert_eq!(map_size(&v1, &snapshot.state)?, INVALID_ARGUMENT);
    Ok(())
}
