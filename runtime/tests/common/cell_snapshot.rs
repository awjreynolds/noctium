//! Exercise the runtime's authenticated Cell getter on a tagged contract state.
use noctium_runtime::{
    Db, artifacts,
    collection_ffi::noctium_ledger_cell_get,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
};
use onchain_runtime::state::{ChargedState, ContractState};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;

pub struct Snapshot {
    plan: Vec<u8>,
    pub state: Vec<u8>,
}

impl Snapshot {
    pub fn new(plan: Vec<u8>, state: ChargedState<Db>) -> Self {
        let contract = ContractState::<Db> {
            data: state,
            ..Default::default()
        };
        let mut tagged = Vec::new();
        tagged_serialize(&contract, &mut tagged).unwrap();
        Self {
            plan,
            state: tagged,
        }
    }

    pub fn get(&self, name: &str, state_digest: &str) -> Result<Json, i32> {
        read_tagged_cell(
            &self.plan,
            &self.state,
            &artifacts::digest(&self.plan),
            state_digest,
            name,
        )
    }

    pub fn read(&self, name: &str) -> Result<Json, i32> {
        self.get(name, &artifacts::digest(&self.state))
    }
}

pub fn read_tagged_cell(
    plan: &[u8],
    state: &[u8],
    plan_digest: &str,
    state_digest: &str,
    name: &str,
) -> Result<Json, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": plan_digest,
        "stateSha256": state_digest,
        "name": name,
        "keys": [],
    }))
    .unwrap();
    let mut token = u64::MAX;
    let status = unsafe {
        noctium_ledger_cell_get(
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
        assert_eq!(status, INVALID_ARGUMENT);
        assert_eq!(token, 0, "rejected Cell read returned a result token");
        return Err(status);
    }
    let mut length = 0;
    assert_eq!(
        unsafe { noctium_native_result_length(token, &mut length) },
        OK
    );
    let mut output = vec![0; length];
    let mut written = 0;
    assert_eq!(
        unsafe { noctium_native_result_copy(token, output.as_mut_ptr(), length, &mut written) },
        OK
    );
    assert_eq!(written, length);
    assert_eq!(noctium_native_result_free(token), OK);
    Ok(serde_json::from_slice(&output).unwrap())
}
