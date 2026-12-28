use base_crypto::fab::AlignedValue;
use noctium_runtime::{
    Db, MODULUS, Plan,
    artifacts::digest,
    canonical_field, check,
    collection_ffi::{noctium_ledger_collection_size, noctium_ledger_map_lookup},
    create_state, field_value, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, sync::Mutex};
use storage::arena::Sp;

const PRIVATE_CLAIM: &[u8] = include_bytes!("fixtures/issue65/PrivateClaim.claim-321.impact.json");
const ROOT: &str = "28399696706114328615841781920356350076672934126225635254148383513591039775413";
const NULLIFIER: &str =
    "16533581147424469099777953019315187868248076859940057971562926865714239641352";
const STORED_FALSE: &str = "12";

static FFI: Mutex<()> = Mutex::new(());
type Read =
    unsafe extern "C" fn(*const u8, usize, *const u8, usize, *const u8, usize, *mut u64) -> i32;

fn shared_plan() -> Value {
    let mut plan: Value = serde_json::from_slice(PRIVATE_CLAIM).unwrap();
    let output = &mut plan["circuit"]["outputs"][0]["expression"];
    let binding = std::mem::replace(output, json!({"tag":"reference","name":"$nullifier"}));
    plan["circuit"]["sharedBindings"] = json!([["$nullifier", binding]]);
    plan["schemaVersion"] = json!(2);
    plan
}

fn initial_state(plan: &Plan) -> ChargedState<Db> {
    let state = create_state(
        plan,
        &BTreeMap::from([
            ("acceptedRoot".into(), json!(ROOT)),
            ("campaignId".into(), json!("9")),
            ("spent".into(), json!([])),
        ]),
    )
    .unwrap();
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected a root array");
    };
    let Some(StateValue::Map(spent)) = root.get(2) else {
        panic!("expected the spent Map");
    };
    let spent = spent.insert(
        field_value(canonical_field(STORED_FALSE).unwrap()),
        StateValue::Cell(Sp::new(AlignedValue::from(false))),
    );
    ChargedState::new(StateValue::Array(
        vec![
            root.get(0).unwrap().clone(),
            root.get(1).unwrap().clone(),
            StateValue::Map(spent),
        ]
        .into(),
    ))
}

fn snapshot(state: ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state,
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn request(plan: &[u8], state: &[u8]) -> Value {
    json!({"abiVersion":1,"planSha256":digest(plan),"stateSha256":digest(state),"name":"spent","keys":[]})
}

fn read(getter: Read, request: &Value, plan: &[u8], state: &[u8]) -> Result<Value, i32> {
    let request = serde_json::to_vec(request).unwrap();
    let mut token = u64::MAX;
    let status = unsafe {
        getter(
            request.as_ptr(),
            request.len(),
            plan.as_ptr(),
            plan.len(),
            state.as_ptr(),
            state.len(),
            &mut token,
        )
    };
    if status != OK {
        assert_eq!(token, 0, "rejected read returned a result token");
        return Err(status);
    }
    let mut len = 0;
    assert_eq!(unsafe { noctium_native_result_length(token, &mut len) }, OK);
    let mut bytes = vec![0; len];
    let mut written = 0;
    assert_eq!(
        unsafe { noctium_native_result_copy(token, bytes.as_mut_ptr(), len, &mut written) },
        OK,
    );
    assert_eq!(written, len);
    assert_eq!(noctium_native_result_free(token), OK);
    Ok(serde_json::from_slice(&bytes).unwrap())
}

fn lookup(plan: &[u8], state: &[u8], key: Value) -> Result<Value, i32> {
    let mut request = request(plan, state);
    request["key"] = key;
    read(noctium_ledger_map_lookup, &request, plan, state)
}

fn map_reply(value: Option<bool>) -> Value {
    json!({"abiVersion":1,"kind":"mapLookup","found":value.is_some(),"value":value})
}

fn claim_states(plan: &Plan, zkir: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let initial = initial_state(plan);
    // Public development fixture from tests/private-claim-lowering-evidence.json.
    let inputs = BTreeMap::from([
        ("root".into(), json!(ROOT)),
        ("campaign".into(), json!("9")),
        ("suppliedNullifier".into(), json!(NULLIFIER)),
        ("secret".into(), json!("42")),
        ("sibling0".into(), json!("17")),
        ("sibling1".into(), json!("23")),
        ("direction0".into(), json!(false)),
        ("direction1".into(), json!(true)),
    ]);
    let execution = prepare(
        plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        Default::default(),
    )
    .unwrap();
    let circuit = load_circuit(zkir).unwrap();
    check(&execution, &circuit).unwrap();
    (snapshot(initial), snapshot(execution.after.state))
}

#[test]
fn reads_private_claim_spent_before_and_after_native_claim() {
    let _guard = FFI.lock().unwrap_or_else(|error| error.into_inner());
    let shared = shared_plan();
    let plan: Plan = serde_json::from_value(shared.clone()).unwrap();
    let (before, after) = claim_states(
        &plan,
        include_bytes!("fixtures/issue65/PrivateClaim.claim.zkir"),
    );
    let v2 = serde_json::to_vec(&shared).unwrap();
    for plan in [PRIVATE_CLAIM, v2.as_slice()] {
        assert_eq!(lookup(plan, &before, json!(NULLIFIER)), Ok(map_reply(None)));
        assert_eq!(
            lookup(plan, &after, json!(NULLIFIER)),
            Ok(map_reply(Some(true)))
        );
        assert_eq!(
            lookup(plan, &after, json!(STORED_FALSE)),
            Ok(map_reply(Some(false)))
        );
        assert_eq!(lookup(plan, &after, json!("0")), Ok(map_reply(None)));
    }
}

#[test]
fn rejects_malformed_bindings_schema_and_keys_on_schema_two() {
    let _guard = FFI.lock().unwrap_or_else(|error| error.into_inner());
    let valid = shared_plan();
    let state = snapshot(initial_state(
        &serde_json::from_value(valid.clone()).unwrap(),
    ));
    for (label, path, replacement) in [
        ("unsupported schema", "/schemaVersion", json!(3)),
        ("downgraded shared bindings", "/schemaVersion", json!(1)),
        ("absent bindings", "/circuit/sharedBindings", json!([])),
        ("malformed bindings", "/circuit/sharedBindings", json!({})),
        (
            "binding shadows input",
            "/circuit/sharedBindings/0/0",
            json!("campaign"),
        ),
        (
            "invalid circuit input visibility",
            "/circuit/inputs/0/visibility",
            json!("other"),
        ),
        (
            "alternate key type",
            "/state/2/kind/map/0",
            json!("UIntRange<256>"),
        ),
        (
            "alternate value type",
            "/state/2/kind/map/1",
            json!("Native"),
        ),
        (
            "ambiguous map declaration",
            "/state/2/kind",
            json!({"map":["Native","Bool"],"cell":"Bool"}),
        ),
        (
            "tree wrapper",
            "/state/2/kind",
            json!({"tree":{"map":["Native","Bool"]}}),
        ),
    ] {
        let mut invalid = valid.clone();
        *invalid.pointer_mut(path).unwrap() = replacement;
        let invalid = serde_json::to_vec(&invalid).unwrap();
        assert_eq!(
            lookup(&invalid, &state, json!(STORED_FALSE)),
            Err(INVALID_ARGUMENT),
            "{label}"
        );
    }

    let valid = serde_json::to_vec(&valid).unwrap();
    for key in [
        json!(12),
        json!("012"),
        json!("-1"),
        json!(MODULUS),
        json!(null),
    ] {
        assert_eq!(
            lookup(&valid, &state, key.clone()),
            Err(INVALID_ARGUMENT),
            "{key}"
        );
    }
    for (property, replacement) in [
        ("keys", json!([{"type":"Native","value":STORED_FALSE}])),
        ("name", json!("acceptedRoot")),
        ("planSha256", json!("0".repeat(64))),
        ("stateSha256", json!("0".repeat(64))),
    ] {
        let mut invalid = request(&valid, &state);
        invalid["key"] = json!(STORED_FALSE);
        invalid[property] = replacement;
        assert_eq!(
            read(noctium_ledger_map_lookup, &invalid, &valid, &state),
            Err(INVALID_ARGUMENT)
        );
    }
    assert_eq!(
        read(
            noctium_ledger_collection_size,
            &request(&valid, &state),
            &valid,
            &state
        ),
        Err(INVALID_ARGUMENT),
    );
}

#[test]
#[ignore = "requires a freshly compiled PrivateClaim and generated TypeScript binding"]
fn generated_private_claim_map_readback() {
    use noctium_runtime::collection_ffi::noctium_ledger_cell_get;
    use std::{env, fs, path::PathBuf};
    let _guard = FFI.lock().unwrap_or_else(|error| error.into_inner());
    let root = PathBuf::from(env::var_os("NOCTIUM_SDK_MAP_REPLAY").unwrap());
    let bytes = fs::read(root.join("claim/PrivateClaim.claim.impact.json")).unwrap();
    let zkir = fs::read(root.join("claim/PrivateClaim.claim.zkir")).unwrap();
    let plan = serde_json::from_slice(&bytes).unwrap();
    let (before, after) = claim_states(&plan, &zkir);
    let observe = |state: &[u8]| {
        let cell = |name: &str| {
            let mut query = request(&bytes, state);
            query["name"] = json!(name);
            read(noctium_ledger_cell_get, &query, &bytes, state).unwrap()
        };
        json!({
            "stateSha256": digest(state),
            "cells":{"acceptedRoot":cell("acceptedRoot"),"campaignId":cell("campaignId")},
            "spent":([NULLIFIER, STORED_FALSE, "0"].map(|key| json!({
                "key":key, "reply":lookup(&bytes,state,json!(key)).unwrap()
            })))
        })
    };
    assert_ne!(before, after);
    let report = json!({"planSha256":digest(&bytes),"states":[observe(&before),observe(&after)]});
    fs::write(
        root.join("readback.json"),
        serde_json::to_vec(&report).unwrap(),
    )
    .unwrap();
}
