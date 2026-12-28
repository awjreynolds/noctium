use base_crypto::{
    fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom},
    hash::HashOutput,
};
use coin_structure::coin::{Info, Nonce, ShieldedTokenType};
use noctium_runtime::{
    Db, Plan, artifacts, check,
    collection_ffi::{
        noctium_ledger_cell_get, noctium_ledger_collection_page, noctium_ledger_collection_size,
        noctium_ledger_list_head, noctium_ledger_map_lookup, noctium_ledger_set_member,
    },
    create_state, field_value, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, LIMIT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare, profile,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::{
    collections::BTreeMap,
    sync::{Mutex, MutexGuard, PoisonError},
};
use storage::{arena::Sp, storage::HashMap};
use transient_crypto::curve::Fr;

#[path = "common/saved_files.rs"]
mod saved_files;
use saved_files::{export_or_compare, swift_fixture};

// Keep the pagination cases within the shared native ABI work limit.
static PAGE_TESTS: Mutex<()> = Mutex::new(());

fn one_page_test_at_a_time() -> MutexGuard<'static, ()> {
    PAGE_TESTS.lock().unwrap_or_else(PoisonError::into_inner)
}

struct Snapshot {
    plan: Vec<u8>,
    state: Vec<u8>,
}

impl Snapshot {
    fn new(plan: Value, state: ChargedState<Db>) -> Self {
        Self::from_plan_bytes(serde_json::to_vec(&plan).unwrap(), state)
    }

    fn from_plan_bytes(plan: Vec<u8>, state: ChargedState<Db>) -> Self {
        let contract = ContractState::<Db> {
            data: state,
            ..Default::default()
        };
        let mut state_bytes = Vec::new();
        tagged_serialize(&contract, &mut state_bytes).unwrap();
        Self {
            plan,
            state: state_bytes,
        }
    }

    fn without_state_layout(&self) -> Self {
        let mut plan: Value = serde_json::from_slice(&self.plan).unwrap();
        plan.as_object_mut().unwrap().remove("stateLayout").unwrap();
        Self {
            plan: serde_json::to_vec(&plan).unwrap(),
            state: self.state.clone(),
        }
    }

    fn cell_get(&self, name: &str) -> Value {
        self.cell_get_with_request(json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(&self.plan),
            "stateSha256": artifacts::digest(&self.state),
            "name": name,
            "keys": [],
        }))
        .unwrap_or_else(|status| panic!("read Cell {name}: status {status}"))
    }

    fn cell_get_with_request(&self, request: Value) -> Result<Value, i32> {
        let request = serde_json::to_vec(&request).unwrap();
        let mut token = 0;
        let status = unsafe {
            noctium_ledger_cell_get(
                request.as_ptr(),
                request.len(),
                self.plan.as_ptr(),
                self.plan.len(),
                self.state.as_ptr(),
                self.state.len(),
                &mut token,
            )
        };
        if status != OK {
            assert_eq!(token, 0);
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

    fn page(&self, name: &str, offset: usize, limit: usize) -> Value {
        self.page_at(name, Vec::new(), offset, limit)
    }

    fn page_at(&self, name: &str, keys: Vec<Value>, offset: usize, limit: usize) -> Value {
        self.page_at_with_digests(
            name,
            keys,
            offset,
            limit,
            &artifacts::digest(&self.plan),
            &artifacts::digest(&self.state),
        )
        .unwrap()
    }

    fn page_at_with_digests(
        &self,
        name: &str,
        keys: Vec<Value>,
        offset: usize,
        limit: usize,
        plan_sha256: &str,
        state_sha256: &str,
    ) -> Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": plan_sha256,
            "stateSha256": state_sha256,
            "name": name,
            "keys": keys,
            "offset": offset,
            "limit": limit,
        }))
        .unwrap();
        let mut token = 0;
        let status = unsafe {
            noctium_ledger_collection_page(
                request.as_ptr(),
                request.len(),
                self.plan.as_ptr(),
                self.plan.len(),
                self.state.as_ptr(),
                self.state.len(),
                &mut token,
            )
        };
        if status != OK {
            assert_eq!(token, 0);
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

    fn status(&self, name: &str, offset: usize, limit: usize, state_sha256: &str) -> i32 {
        self.status_at(name, Vec::new(), offset, limit, state_sha256)
    }

    fn status_at(
        &self,
        name: &str,
        keys: Vec<Value>,
        offset: usize,
        limit: usize,
        state_sha256: &str,
    ) -> i32 {
        match self.page_at_with_digests(
            name,
            keys,
            offset,
            limit,
            &artifacts::digest(&self.plan),
            state_sha256,
        ) {
            Ok(_) => OK,
            Err(status) => status,
        }
    }

    fn lookup(&self, name: &str, key: Value) -> Value {
        self.lookup_at(name, Vec::new(), key)
    }

    fn lookup_at(&self, name: &str, keys: Vec<Value>, key: Value) -> Value {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(&self.plan),
            "stateSha256": artifacts::digest(&self.state),
            "name": name,
            "keys": keys,
            "key": key,
        }))
        .unwrap();
        let mut token = 0;
        unsafe {
            assert_eq!(
                noctium_ledger_map_lookup(
                    request.as_ptr(),
                    request.len(),
                    self.plan.as_ptr(),
                    self.plan.len(),
                    self.state.as_ptr(),
                    self.state.len(),
                    &mut token,
                ),
                OK
            );
            let mut length = 0;
            assert_eq!(noctium_native_result_length(token, &mut length), OK);
            let mut output = vec![0; length];
            let mut written = 0;
            assert_eq!(
                noctium_native_result_copy(token, output.as_mut_ptr(), length, &mut written),
                OK
            );
            assert_eq!(written, length);
            assert_eq!(noctium_native_result_free(token), OK);
            serde_json::from_slice(&output).unwrap()
        }
    }

    fn lookup_status_at(
        &self,
        name: &str,
        keys: Vec<Value>,
        key: Option<Value>,
        state_sha256: &str,
    ) -> i32 {
        let mut request = json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(&self.plan),
            "stateSha256": state_sha256,
            "name": name,
            "keys": keys,
        });
        if let Some(key) = key {
            request["key"] = key;
        }
        self.lookup_status(request)
    }

    fn lookup_status(&self, request: Value) -> i32 {
        let request = serde_json::to_vec(&request).unwrap();
        let mut token = 0;
        let status = unsafe {
            noctium_ledger_map_lookup(
                request.as_ptr(),
                request.len(),
                self.plan.as_ptr(),
                self.plan.len(),
                self.state.as_ptr(),
                self.state.len(),
                &mut token,
            )
        };
        if status == OK {
            assert_eq!(noctium_native_result_free(token), OK);
        } else {
            assert_eq!(token, 0);
        }
        status
    }

    fn member(&self, name: &str, key: Value) -> Value {
        self.member_at(name, Vec::new(), key)
    }

    fn member_at(&self, name: &str, keys: Vec<Value>, key: Value) -> Value {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(&self.plan),
            "stateSha256": artifacts::digest(&self.state),
            "name": name,
            "keys": keys,
            "key": key,
        }))
        .unwrap();
        let mut token = 0;
        unsafe {
            assert_eq!(
                noctium_ledger_set_member(
                    request.as_ptr(),
                    request.len(),
                    self.plan.as_ptr(),
                    self.plan.len(),
                    self.state.as_ptr(),
                    self.state.len(),
                    &mut token,
                ),
                OK
            );
            let mut length = 0;
            assert_eq!(noctium_native_result_length(token, &mut length), OK);
            let mut output = vec![0; length];
            let mut written = 0;
            assert_eq!(
                noctium_native_result_copy(token, output.as_mut_ptr(), length, &mut written),
                OK
            );
            assert_eq!(written, length);
            assert_eq!(noctium_native_result_free(token), OK);
            serde_json::from_slice(&output).unwrap()
        }
    }

    fn member_status_at(
        &self,
        name: &str,
        keys: Vec<Value>,
        key: Option<Value>,
        plan_sha256: &str,
        state_sha256: &str,
    ) -> i32 {
        let mut request = json!({
            "abiVersion": 1,
            "planSha256": plan_sha256,
            "stateSha256": state_sha256,
            "name": name,
            "keys": keys,
        });
        if let Some(key) = key {
            request["key"] = key;
        }
        self.member_status(request)
    }

    fn member_status(&self, request: Value) -> i32 {
        let request = serde_json::to_vec(&request).unwrap();
        let mut token = 0;
        let status = unsafe {
            noctium_ledger_set_member(
                request.as_ptr(),
                request.len(),
                self.plan.as_ptr(),
                self.plan.len(),
                self.state.as_ptr(),
                self.state.len(),
                &mut token,
            )
        };
        if status == OK {
            assert_eq!(noctium_native_result_free(token), OK);
        } else {
            assert_eq!(token, 0);
        }
        status
    }

    fn head_at(&self, name: &str, keys: Vec<Value>) -> Value {
        self.head_with_digests(
            name,
            keys,
            &artifacts::digest(&self.plan),
            &artifacts::digest(&self.state),
        )
        .unwrap()
    }

    fn head_with_digests(
        &self,
        name: &str,
        keys: Vec<Value>,
        plan_sha256: &str,
        state_sha256: &str,
    ) -> Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": plan_sha256,
            "stateSha256": state_sha256,
            "name": name,
            "keys": keys,
        }))
        .unwrap();
        let mut token = 0;
        let status = unsafe {
            noctium_ledger_list_head(
                request.as_ptr(),
                request.len(),
                self.plan.as_ptr(),
                self.plan.len(),
                self.state.as_ptr(),
                self.state.len(),
                &mut token,
            )
        };
        if status != OK {
            assert_eq!(token, 0);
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

    fn size_at(&self, name: &str, keys: Vec<Value>) -> Value {
        self.size_with_digests(
            name,
            keys,
            &artifacts::digest(&self.plan),
            &artifacts::digest(&self.state),
        )
        .unwrap()
    }

    fn size_with_digests(
        &self,
        name: &str,
        keys: Vec<Value>,
        plan_sha256: &str,
        state_sha256: &str,
    ) -> Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": plan_sha256,
            "stateSha256": state_sha256,
            "name": name,
            "keys": keys,
        }))
        .unwrap();
        let mut token = 0;
        let status = unsafe {
            noctium_ledger_collection_size(
                request.as_ptr(),
                request.len(),
                self.plan.as_ptr(),
                self.plan.len(),
                self.state.as_ptr(),
                self.state.len(),
                &mut token,
            )
        };
        if status != OK {
            assert_eq!(token, 0);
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
}

fn bytes32_key(value: u8) -> Value {
    json!({"type":"Bytes<32>","value":{"kind":"bytes","values":vec![value;32]}})
}

fn bytes32_member_key(value: u8) -> Value {
    json!({"kind":"bytes","values":vec![value;32]})
}

fn native_key(value: u64) -> Value {
    json!({"type":"Native","value":value.to_string()})
}

fn plan(state: Vec<Value>) -> Value {
    json!({
        "schemaVersion": 2,
        "entrypoint": "read",
        "circuit": {"inputs": [], "outputs": [], "sharedBindings": []},
        "reads": [],
        "target": profile::NAME,
        "targetProfile": profile::target_json(),
        "stateLayout": noctium_runtime::state_layout::supported_json(),
        "state": state,
        "operations": [],
    })
}

fn map_set_snapshot(reverse: bool) -> Snapshot {
    let mut map_entries = vec![(10u64, true), (2, false), (1, true)];
    let mut set_entries = vec![[9u8; 32], [1; 32], [4; 32]];
    if reverse {
        map_entries.reverse();
        set_entries.reverse();
    }
    let map = map_entries
        .into_iter()
        .fold(HashMap::new(), |map, (key, value)| {
            map.insert(
                field_value(Fr::from(key)),
                StateValue::Cell(Sp::new(AlignedValue::from(value))),
            )
        });
    let set = set_entries.into_iter().fold(HashMap::new(), |set, key| {
        set.insert(AlignedValue::from(key), StateValue::Null)
    });
    let state = ChargedState::new(StateValue::Array(
        vec![StateValue::Map(map), StateValue::Map(set)].into(),
    ));
    Snapshot::new(
        plan(vec![
            json!({"name":"flags","kind":{"map":["Native","Bool"]}}),
            json!({"name":"members","kind":{"tree":{"set":"Bytes<32>"}}}),
        ]),
        state,
    )
}

fn one_flag_snapshot(value: AlignedValue) -> Snapshot {
    let map = HashMap::new().insert(
        field_value(Fr::from(1u64)),
        StateValue::Cell(Sp::new(value)),
    );
    Snapshot::new(
        plan(vec![json!({
            "name":"flags",
            "kind":{"map":["Native","Bool"]}
        })]),
        ChargedState::new(StateValue::Array(vec![StateValue::Map(map)].into())),
    )
}

fn one_member_snapshot(marker: StateValue<Db>) -> Snapshot {
    let set = HashMap::new().insert(AlignedValue::from([1u8; 32]), marker);
    Snapshot::new(
        plan(vec![json!({
            "name":"members",
            "kind":{"tree":{"set":"Bytes<32>"}}
        })]),
        ChargedState::new(StateValue::Array(vec![StateValue::Map(set)].into())),
    )
}

fn coin_record_schema() -> Value {
    json!({
        "id":"Vault.Coin",
        "fields":[
            {"name":"nonce","type":"Bytes<32>"},
            {"name":"color","type":"Bytes<32>"},
            {"name":"value","type":"UIntRange<340282366920938463463374607431768211456>"}
        ]
    })
}

fn coin_key(nonce: u8, value: u128) -> AlignedValue {
    AlignedValue::from(Info {
        nonce: Nonce(HashOutput([nonce; 32])),
        type_: ShieldedTokenType(HashOutput([1; 32])),
        value,
    })
}

fn coin_set_snapshot(entries: Vec<(AlignedValue, StateValue<Db>)>) -> Snapshot {
    let set = entries
        .into_iter()
        .fold(HashMap::new(), |set, (key, marker)| set.insert(key, marker));
    Snapshot::new(
        plan(vec![json!({
            "name":"coinSet",
            "kind":{"tree":{"set":{"composite":coin_record_schema()}}}
        })]),
        ChargedState::new(StateValue::Array(vec![StateValue::Map(set)].into())),
    )
}

fn coin_json(nonce: u8, value: u128) -> Value {
    json!({
        "nonce":{"kind":"bytes","values":vec![nonce;32]},
        "color":{"kind":"bytes","values":vec![1u8;32]},
        "value":value.to_string()
    })
}

fn flat_record_set_schema() -> Value {
    json!({
        "id":"RecordSetCollections.Memo",
        "fields":[
            {"name":"active","type":"Bool"},
            {"name":"amount","type":"UIntRange<65536>"}
        ]
    })
}

fn flat_record_set_key(active: bool, amount: u16) -> AlignedValue {
    AlignedValue::concat([AlignedValue::from(active), AlignedValue::from(amount)].iter())
}

fn flat_record_set_snapshot(entries: Vec<(AlignedValue, StateValue<Db>)>) -> Snapshot {
    let set = entries
        .into_iter()
        .fold(HashMap::new(), |set, (key, marker)| set.insert(key, marker));
    Snapshot::new(
        plan(vec![json!({
            "name":"memoSet",
            "kind":{"tree":{"set":{"composite":flat_record_set_schema()}}}
        })]),
        ChargedState::new(StateValue::Array(vec![StateValue::Map(set)].into())),
    )
}

fn flat_record_set_snapshot_from_rows(rows: &[(bool, u16)]) -> Snapshot {
    flat_record_set_snapshot(
        rows.iter()
            .map(|(active, amount)| (flat_record_set_key(*active, *amount), StateValue::Null))
            .collect(),
    )
}

fn scalar_list(values: &[u64]) -> StateValue<Db> {
    let mut list = StateValue::Array(
        vec![
            StateValue::Null,
            StateValue::Null,
            StateValue::Cell(Sp::new(AlignedValue::from(0u64))),
        ]
        .into(),
    );
    for (index, value) in values.iter().enumerate().rev() {
        list = StateValue::Array(
            vec![
                StateValue::Cell(Sp::new(field_value(Fr::from(*value)))),
                list,
                StateValue::Cell(Sp::new(AlignedValue::from((values.len() - index) as u64))),
            ]
            .into(),
        );
    }
    list
}

fn composite_record_schema() -> Value {
    let plan: Value = serde_json::from_str(include_str!(
        "fixtures/generic-state/issue69-composite/321/Issue69CompositeMap.update.impact.json"
    ))
    .unwrap();
    plan["state"][0]["kind"]["tree"]["map"][1]["composite"].clone()
}

fn composite_record(values: [u64; 4]) -> AlignedValue {
    let cells = values.map(|value| field_value(Fr::from(value)));
    AlignedValue::concat(cells.iter())
}

fn composite_list(values: &[[u64; 4]]) -> StateValue<Db> {
    let mut list = StateValue::Array(
        vec![
            StateValue::Null,
            StateValue::Null,
            StateValue::Cell(Sp::new(AlignedValue::from(0u64))),
        ]
        .into(),
    );
    for (index, value) in values.iter().enumerate().rev() {
        list = StateValue::Array(
            vec![
                StateValue::Cell(Sp::new(composite_record(*value))),
                list,
                StateValue::Cell(Sp::new(AlignedValue::from((values.len() - index) as u64))),
            ]
            .into(),
        );
    }
    list
}

fn composite_collection_snapshot(map_value: AlignedValue, list_values: &[[u64; 4]]) -> Snapshot {
    let record_schema = composite_record_schema();
    let map = HashMap::new().insert(
        AlignedValue::from([7u8; 32]),
        StateValue::Cell(Sp::new(map_value)),
    );
    Snapshot::new(
        plan(vec![
            json!({"name":"records","kind":{"tree":{"map":["Bytes<32>",{"composite":record_schema.clone()}]}}}),
            json!({"name":"recordList","kind":{"tree":{"list":{"composite":record_schema}}}}),
        ]),
        ChargedState::new(StateValue::Array(
            vec![StateValue::Map(map), composite_list(list_values)].into(),
        )),
    )
}

fn list_snapshot(values: &[u64]) -> Snapshot {
    Snapshot::new(
        plan(vec![
            json!({"name":"values","kind":{"tree":{"list":{"scalar":"Native"}}}}),
            json!({"name":"empty","kind":{"tree":{"list":{"scalar":"Native"}}}}),
        ]),
        ChargedState::new(StateValue::Array(
            vec![scalar_list(values), scalar_list(&[])].into(),
        )),
    )
}

fn native_collection_page_plan() -> Value {
    plan(vec![
        json!({"name":"flags","kind":{"map":["Native","Bool"]}}),
        json!({"name":"members","kind":{"tree":{"set":"Bytes<32>"}}}),
        json!({"name":"values","kind":{"tree":{"list":{"scalar":"Native"}}}}),
    ])
}

fn native_collection_page_snapshot(
    plan: &[u8],
    flags: &[(u64, bool)],
    members: &[u8],
    values: &[u64],
) -> Snapshot {
    let flags = flags.iter().fold(HashMap::new(), |map, (key, value)| {
        map.insert(
            field_value(Fr::from(*key)),
            StateValue::Cell(Sp::new(AlignedValue::from(*value))),
        )
    });
    native_collection_page_snapshot_with_flags(plan, flags, members, values)
}

fn native_collection_page_snapshot_with_flags(
    plan: &[u8],
    flags: HashMap<AlignedValue, StateValue<Db>, Db>,
    members: &[u8],
    values: &[u64],
) -> Snapshot {
    let members = members.iter().fold(HashMap::new(), |set, value| {
        set.insert(AlignedValue::from([*value; 32]), StateValue::Null)
    });
    native_collection_page_snapshot_with_maps(plan, flags, members, values)
}

fn native_collection_page_snapshot_with_maps(
    plan: &[u8],
    flags: HashMap<AlignedValue, StateValue<Db>, Db>,
    members: HashMap<AlignedValue, StateValue<Db>, Db>,
    values: &[u64],
) -> Snapshot {
    Snapshot::from_plan_bytes(
        plan.to_vec(),
        ChargedState::new(StateValue::Array(
            vec![
                StateValue::Map(flags),
                StateValue::Map(members),
                scalar_list(values),
            ]
            .into(),
        )),
    )
}

fn write_native_collection_page_fixtures(directory: &std::path::Path) -> anyhow::Result<()> {
    const COLLECTIONS: &[&str] = &["flags", "members", "values"];
    let flags = [(10, true), (2, false), (1, true)];
    let values = [11, 22, 33];

    std::fs::create_dir_all(directory)?;
    let plan_bytes = serde_json::to_vec_pretty(&native_collection_page_plan())?;
    std::fs::write(directory.join("plan.impact.json"), &plan_bytes)?;
    let snapshots = [
        (
            "empty",
            native_collection_page_snapshot(&plan_bytes, &[], &[], &[]),
            COLLECTIONS,
            &[0][..],
        ),
        (
            "populated",
            native_collection_page_snapshot(&plan_bytes, &flags, &[9, 1, 4], &values),
            COLLECTIONS,
            &[0, 2][..],
        ),
        (
            "removed",
            native_collection_page_snapshot(&plan_bytes, &flags, &[9, 1], &values),
            &["members"][..],
            &[0][..],
        ),
    ];
    let mut snapshot_manifest = serde_json::Map::new();
    let mut cases = Vec::new();
    for (name, snapshot, collections, offsets) in snapshots {
        let file = format!("{name}.state");
        std::fs::write(directory.join(&file), &snapshot.state)?;
        snapshot_manifest.insert(
            name.to_owned(),
            json!({
                "file": file,
                "sha256": artifacts::digest(&snapshot.state),
            }),
        );
        for &collection in collections {
            for &offset in offsets {
                cases.push(json!({
                    "snapshot": name,
                    "name": collection,
                    "offset": offset,
                    "limit": 2,
                    "expected": snapshot.page(collection, offset, 2),
                }));
            }
        }
    }

    let manifest = json!({
        "schemaVersion": 1,
        "plan": {
            "file": "plan.impact.json",
            "sha256": artifacts::digest(&plan_bytes),
        },
        "snapshots": snapshot_manifest,
        "cases": cases,
    });
    std::fs::write(
        directory.join("manifest.json"),
        serde_json::to_vec_pretty(&manifest)?,
    )?;
    Ok(())
}

fn read_pinned_fixture(
    directory: &std::path::Path,
    descriptor: &Value,
    expected_file: &str,
) -> anyhow::Result<(Vec<u8>, String)> {
    assert_eq!(descriptor["file"], expected_file);
    let digest = descriptor["sha256"]
        .as_str()
        .expect("fixture digest must be a string")
        .to_owned();
    assert_eq!(digest.len(), 64);
    let bytes = std::fs::read(directory.join(expected_file))?;
    assert_eq!(artifacts::digest(&bytes), digest);
    Ok((bytes, digest))
}

fn tamper_digest(digest: &str) -> String {
    let replacement = if digest.starts_with('0') { '1' } else { '0' };
    format!("{replacement}{}", &digest[1..])
}

fn two_value_list_snapshot(tail_count: u64) -> Snapshot {
    let tail = StateValue::Array(
        vec![
            StateValue::Cell(Sp::new(field_value(Fr::from(2u64)))),
            scalar_list(&[]),
            StateValue::Cell(Sp::new(AlignedValue::from(tail_count))),
        ]
        .into(),
    );
    let list = StateValue::Array(
        vec![
            StateValue::Cell(Sp::new(field_value(Fr::from(1u64)))),
            tail,
            StateValue::Cell(Sp::new(AlignedValue::from(2u64))),
        ]
        .into(),
    );
    Snapshot::new(
        plan(vec![json!({
            "name":"values",
            "kind":{"tree":{"list":{"scalar":"Native"}}}
        })]),
        ChargedState::new(StateValue::Array(vec![list].into())),
    )
}

fn nested_collection_snapshot() -> Snapshot {
    let owner = [7u8; 32];
    let flags = [(10u64, true), (2, false), (1, true)].into_iter().fold(
        HashMap::new(),
        |map, (key, value)| {
            map.insert(
                field_value(Fr::from(key)),
                StateValue::Cell(Sp::new(AlignedValue::from(value))),
            )
        },
    );
    let nested_flags = HashMap::new().insert(AlignedValue::from(owner), StateValue::Map(flags));

    let members = [[9u8; 32], [1; 32], [4; 32]]
        .into_iter()
        .fold(HashMap::new(), |set, member| {
            set.insert(AlignedValue::from(member), StateValue::Null)
        });
    let nested_members = HashMap::new().insert(AlignedValue::from(owner), StateValue::Map(members));
    let nested_values =
        HashMap::new().insert(AlignedValue::from(owner), scalar_list(&[11, 22, 33]));

    Snapshot::new(
        plan(vec![
            json!({"name":"nestedFlags","kind":{"tree":{"map":["Bytes<32>",{"map":["Native",{"scalar":"Bool"}]}]}}}),
            json!({"name":"nestedMembers","kind":{"tree":{"map":["Bytes<32>",{"set":"Bytes<32>"}]}}}),
            json!({"name":"nestedValues","kind":{"tree":{"map":["Bytes<32>",{"list":{"scalar":"Native"}}]}}}),
        ]),
        ChargedState::new(StateValue::Array(
            vec![
                StateValue::Map(nested_flags),
                StateValue::Map(nested_members),
                StateValue::Map(nested_values),
            ]
            .into(),
        )),
    )
}

fn swift_nested_field_bool_snapshot() -> Snapshot {
    let inner = |entries: &[(u128, bool)]| {
        entries.iter().fold(HashMap::new(), |map, (key, value)| {
            map.insert(
                field_value(Fr::from(*key)),
                StateValue::Cell(Sp::new(AlignedValue::from(*value))),
            )
        })
    };
    let selected = inner(&[
        (18446744073709551618, false),
        (10, true),
        (18446744073709551617, true),
    ]);
    let sibling = inner(&[(8, false), (4, true)]);
    let outer = HashMap::new()
        .insert(AlignedValue::from([7u8; 32]), StateValue::Map(selected))
        .insert(AlignedValue::from([9u8; 32]), StateValue::Map(sibling));
    Snapshot::new(
        plan(vec![json!({
            "name":"nestedFlags",
            "kind":{"tree":{"map":["Bytes<32>",{"map":["Native",{"scalar":"Bool"}]}]}}
        })]),
        ChargedState::new(StateValue::Array(vec![StateValue::Map(outer)].into())),
    )
}

#[test]
fn swift_nested_field_bool_map_fixture_matches_compact_and_native_abi() -> anyhow::Result<()> {
    let _guard = one_page_test_at_a_time();
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/snapshots/NestedFieldBoolMap");
    let compact: Value = serde_json::from_slice(&std::fs::read(fixture.join("compact.json"))?)?;
    assert_eq!(compact["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(compact["runtime"], "0.23.0");
    let snapshot = swift_nested_field_bool_snapshot();
    let plan_digest = artifacts::digest(&snapshot.plan);
    let state_digest = artifacts::digest(&snapshot.state);
    let selected = compact["selected"].as_array().unwrap();
    assert_eq!(selected.len(), 3);
    let first = snapshot.page_at("nestedFlags", vec![bytes32_key(7)], 0, 2);
    assert_eq!(first["entries"], json!(&selected[..2]));
    assert_eq!(first["nextOffset"], 2);
    let second = snapshot.page_at("nestedFlags", vec![bytes32_key(7)], 2, 2);
    assert_eq!(second["entries"], json!(&selected[2..]));
    assert_eq!(second["nextOffset"], Value::Null);
    let sibling = snapshot.page_at("nestedFlags", vec![bytes32_key(9)], 0, 2);
    assert_eq!(sibling["entries"], compact["sibling"]);
    assert_eq!(sibling["nextOffset"], Value::Null);
    for key in [bytes32_key(8), native_key(7)] {
        assert_eq!(
            snapshot.page_at_with_digests(
                "nestedFlags",
                vec![key],
                0,
                2,
                &plan_digest,
                &state_digest
            ),
            Err(INVALID_ARGUMENT)
        );
    }
    if std::env::var_os("NOCTIUM_SWIFT_NESTED_FIELD_BOOL_FIXTURE_DIR").is_some() {
        std::fs::create_dir_all(&fixture)?;
        std::fs::write(fixture.join("plan.impact.json"), &snapshot.plan)?;
        std::fs::write(fixture.join("populated.state"), &snapshot.state)?;
    }
    assert_eq!(
        std::fs::read(fixture.join("plan.impact.json"))?,
        snapshot.plan
    );
    assert_eq!(
        std::fs::read(fixture.join("populated.state"))?,
        snapshot.state
    );
    Ok(())
}

fn emitted_list_snapshots(
    directory: &std::path::Path,
    contract: &str,
    read_entry: &str,
    seed_entry: &str,
    list_name: &str,
    seed_inputs: BTreeMap<String, Value>,
) -> anyhow::Result<(Snapshot, Snapshot)> {
    let read_stem = format!("{contract}.{read_entry}");
    let read_plan_bytes = std::fs::read(directory.join(format!("{read_stem}.impact.json")))?;
    let read_plan: Plan = serde_json::from_slice(&read_plan_bytes)?;
    let seed_stem = format!("{contract}.{seed_entry}");
    let seed_plan: Plan = serde_json::from_slice(&std::fs::read(
        directory.join(format!("{seed_stem}.impact.json")),
    )?)?;
    let seed_circuit =
        load_circuit(std::fs::read(directory.join(format!("{seed_stem}.zkir")))?.as_slice())?;

    let empty_state = create_state(
        &read_plan,
        &BTreeMap::from([(list_name.to_owned(), json!([]))]),
    )?;
    let seeded = prepare(
        &seed_plan,
        &seed_inputs,
        &empty_state,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    check(&seeded, &seed_circuit)?;
    Ok((
        Snapshot::from_plan_bytes(read_plan_bytes.clone(), empty_state),
        Snapshot::from_plan_bytes(read_plan_bytes, seeded.after.state),
    ))
}

#[test]
fn map_and_set_pages_are_typed_stable_and_bounded() {
    let _guard = one_page_test_at_a_time();
    let snapshot = map_set_snapshot(false);
    let reverse = map_set_snapshot(true);

    assert_eq!(
        snapshot.size_at("flags", Vec::new()),
        json!({"abiVersion":1,"kind":"collectionSize","collection":"map","size":"3"})
    );
    assert_eq!(
        snapshot.size_at("members", Vec::new()),
        json!({"abiVersion":1,"kind":"collectionSize","collection":"set","size":"3"})
    );

    let first_map_page = snapshot.page("flags", 0, 2);
    assert_eq!(
        first_map_page,
        json!({
            "abiVersion": 1,
            "kind": "map",
            "entries": [
                {"key":"1","value":true},
                {"key":"2","value":false}
            ],
            "nextOffset": 2
        })
    );
    assert_eq!(
        snapshot.page("flags", 2, 2),
        json!({
            "abiVersion": 1,
            "kind": "map",
            "entries": [{"key":"10","value":true}],
            "nextOffset": null
        })
    );
    assert_eq!(reverse.page("flags", 0, 2), first_map_page);
    assert_eq!(reverse.page("flags", 2, 2), snapshot.page("flags", 2, 2));

    let first_set_page = snapshot.page("members", 0, 2);
    assert_eq!(
        first_set_page,
        json!({
            "abiVersion": 1,
            "kind": "set",
            "entries": [
                {"kind":"bytes","values":vec![1u8;32]},
                {"kind":"bytes","values":vec![4u8;32]}
            ],
            "nextOffset": 2
        })
    );
    assert_eq!(reverse.page("members", 0, 2), first_set_page);
    assert_eq!(
        reverse.page("members", 2, 2),
        snapshot.page("members", 2, 2)
    );
    assert_eq!(
        snapshot.page("members", 2, 2),
        json!({
            "abiVersion": 1,
            "kind": "set",
            "entries": [{"kind":"bytes","values":vec![9u8;32]}],
            "nextOffset": null
        })
    );

    assert_eq!(
        snapshot.status("flags", 0, 2, &"0".repeat(64)),
        INVALID_ARGUMENT
    );
}

#[test]
fn a_page_reads_a_contract_with_3375_fields_and_refuses_one_more() {
    let _guard = one_page_test_at_a_time();
    let fields = |count: usize| {
        let mut state = vec![json!({"name":"flags","kind":{"map":["Native","Bool"]}})];
        state.extend((1..count).map(|n| json!({"name":format!("f{n}"),"kind":{"cell":"Bool"}})));
        plan(state)
    };
    let array = |entries: Vec<StateValue<Db>>| StateValue::Array(entries.into());
    let cell = StateValue::Cell(Sp::new(AlignedValue::from(true)));
    let segment = array(vec![cell.clone(); 15]);
    let group = array(vec![segment.clone(); 15]);
    let flags = HashMap::new().insert(field_value(Fr::from(1u64)), cell.clone());
    let first_segment = array([vec![StateValue::Map(flags)], vec![cell; 14]].concat());
    let first_group = array([vec![first_segment], vec![segment; 14]].concat());
    let root = array([vec![first_group], vec![group; 14]].concat());

    let largest = Snapshot::new(fields(3375), ChargedState::new(root.clone()));
    let page = largest.page("flags", 0, 1);
    assert_eq!(page["entries"], json!([{"key":"1","value":true}]));
    let larger = Snapshot::new(fields(3376), ChargedState::new(root));
    let digests = [&larger.plan, &larger.state].map(|bytes| artifacts::digest(bytes));
    let refused = larger.page_at_with_digests("flags", vec![], 0, 1, &digests[0], &digests[1]);
    assert_eq!(refused, Err(LIMIT));
}

#[test]
fn map_lookup_returns_typed_root_values_and_null_for_missing_keys() {
    let _guard = one_page_test_at_a_time();
    let snapshot = map_set_snapshot(false);

    assert_eq!(
        snapshot.lookup("flags", json!("1")),
        json!({
            "abiVersion":1,
            "kind":"mapLookup",
            "found":true,
            "value":true
        })
    );
    assert_eq!(
        snapshot.lookup("flags", json!("2")),
        json!({
            "abiVersion":1,
            "kind":"mapLookup",
            "found":true,
            "value":false
        })
    );
    assert_eq!(
        snapshot.lookup("flags", json!("3")),
        json!({
            "abiVersion":1,
            "kind":"mapLookup",
            "found":false,
            "value":null
        })
    );

    let state_digest = artifacts::digest(&snapshot.state);
    assert_eq!(
        snapshot.lookup_status_at(
            "flags",
            Vec::new(),
            Some(json!({"type":"Native","value":"1"})),
            &state_digest
        ),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.lookup_status_at("flags", Vec::new(), None, &state_digest),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.lookup_status_at("flags", Vec::new(), Some(json!("1")), &"0".repeat(64)),
        INVALID_ARGUMENT
    );

    assert_eq!(
        snapshot.lookup_status(json!({
            "abiVersion": 1,
            "planSha256": "0".repeat(64),
            "stateSha256": state_digest,
            "name": "flags",
            "keys": [],
            "key": "1"
        })),
        INVALID_ARGUMENT
    );

    assert_eq!(
        one_flag_snapshot(AlignedValue::from(true)).lookup("flags", json!("1"))["value"],
        true
    );
    let corrupt = one_flag_snapshot(AlignedValue::from(2u8));
    let corrupt_digest = artifacts::digest(&corrupt.state);
    assert_eq!(
        corrupt.lookup_status_at("flags", Vec::new(), Some(json!("1")), &corrupt_digest),
        INVALID_ARGUMENT
    );
}

#[test]
fn set_member_reports_root_membership_and_rejects_invalid_requests() {
    let _guard = one_page_test_at_a_time();
    let snapshot = map_set_snapshot(false);

    assert_eq!(
        snapshot.member("members", bytes32_member_key(1)),
        json!({"abiVersion":1,"kind":"setMember","member":true})
    );
    assert_eq!(
        snapshot.member("members", bytes32_member_key(2)),
        json!({"abiVersion":1,"kind":"setMember","member":false})
    );

    let plan_digest = artifacts::digest(&snapshot.plan);
    let state_digest = artifacts::digest(&snapshot.state);
    assert_eq!(
        snapshot.member_status_at(
            "members",
            Vec::new(),
            Some(bytes32_member_key(1)),
            &plan_digest,
            &"0".repeat(64),
        ),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.member_status_at(
            "members",
            Vec::new(),
            Some(bytes32_member_key(1)),
            &"0".repeat(64),
            &state_digest,
        ),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.member_status_at(
            "members",
            Vec::new(),
            Some(json!({"kind":"bytes","values":vec![1u8;31]})),
            &plan_digest,
            &state_digest,
        ),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.member_status_at("members", Vec::new(), None, &plan_digest, &state_digest,),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.member_status_at(
            "flags",
            Vec::new(),
            Some(json!("1")),
            &plan_digest,
            &state_digest,
        ),
        INVALID_ARGUMENT
    );

    assert_eq!(
        one_member_snapshot(StateValue::Null).member("members", bytes32_member_key(1))["member"],
        true
    );
    let corrupt = one_member_snapshot(StateValue::Cell(Sp::new(field_value(Fr::from(1u64)))));
    assert_eq!(
        corrupt.member_status_at(
            "members",
            Vec::new(),
            Some(bytes32_member_key(1)),
            &artifacts::digest(&corrupt.plan),
            &artifacts::digest(&corrupt.state),
        ),
        INVALID_ARGUMENT
    );
}

#[test]
fn set_member_decodes_checked_record_keys() {
    let _guard = one_page_test_at_a_time();
    let snapshot = flat_record_set_snapshot_from_rows(&[(true, 513)]);

    assert_eq!(
        snapshot.member("memoSet", json!({"active":true,"amount":"513"}),),
        json!({"abiVersion":1,"kind":"setMember","member":true})
    );
    assert_eq!(
        snapshot.member("memoSet", json!({"active":false,"amount":"513"}),),
        json!({"abiVersion":1,"kind":"setMember","member":false})
    );

    let digest_plan = artifacts::digest(&snapshot.plan);
    let digest_state = artifacts::digest(&snapshot.state);
    assert_eq!(
        snapshot.member_status_at(
            "memoSet",
            Vec::new(),
            Some(json!({"active":true,"amount":"65536"})),
            &digest_plan,
            &digest_state,
        ),
        INVALID_ARGUMENT
    );
}

#[test]
fn nested_set_member_uses_the_selected_parent() {
    let _guard = one_page_test_at_a_time();
    let snapshot = nested_collection_snapshot();
    let owner_path = vec![bytes32_key(7)];

    assert_eq!(
        snapshot.size_at("nestedFlags", owner_path.clone()),
        json!({"abiVersion":1,"kind":"collectionSize","collection":"map","size":"3"})
    );
    assert_eq!(
        snapshot.size_at("nestedMembers", owner_path.clone()),
        json!({"abiVersion":1,"kind":"collectionSize","collection":"set","size":"3"})
    );
    assert_eq!(
        snapshot.size_at("nestedValues", owner_path.clone()),
        json!({"abiVersion":1,"kind":"collectionSize","collection":"list","size":"3"})
    );

    assert_eq!(
        snapshot.member_at("nestedMembers", owner_path.clone(), bytes32_member_key(1),),
        json!({"abiVersion":1,"kind":"setMember","member":true})
    );
    assert_eq!(
        snapshot.member_at("nestedMembers", owner_path.clone(), bytes32_member_key(2),),
        json!({"abiVersion":1,"kind":"setMember","member":false})
    );

    let plan_digest = artifacts::digest(&snapshot.plan);
    let state_digest = artifacts::digest(&snapshot.state);
    assert_eq!(
        snapshot.member_status_at(
            "nestedMembers",
            vec![bytes32_key(8)],
            Some(bytes32_member_key(1)),
            &plan_digest,
            &state_digest,
        ),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.member_status_at(
            "nestedMembers",
            vec![native_key(7)],
            Some(bytes32_member_key(1)),
            &plan_digest,
            &state_digest,
        ),
        INVALID_ARGUMENT
    );
}

#[test]
fn coin_set_pages_decode_records_and_validate_all_members() {
    let _guard = one_page_test_at_a_time();
    let first = (coin_key(2, 5), StateValue::Null);
    let second = (coin_key(3, 7), StateValue::Null);
    let snapshot = coin_set_snapshot(vec![first, second]);
    let reverse = coin_set_snapshot(vec![
        (coin_key(3, 7), StateValue::Null),
        (coin_key(2, 5), StateValue::Null),
    ]);

    let first_page = snapshot.page("coinSet", 0, 1);
    assert_eq!(
        first_page,
        json!({
            "abiVersion": 1,
            "kind": "set",
            "entries": [coin_json(2, 5)],
            "nextOffset": 1
        })
    );
    let second_page = snapshot.page("coinSet", 1, 1);
    assert_eq!(
        second_page,
        json!({
            "abiVersion": 1,
            "kind": "set",
            "entries": [coin_json(3, 7)],
            "nextOffset": null
        })
    );
    assert_eq!(reverse.page("coinSet", 0, 1), first_page);
    assert_eq!(reverse.page("coinSet", 1, 1), second_page);

    let malformed_key = coin_set_snapshot(vec![
        (coin_key(2, 5), StateValue::Null),
        (coin_key(3, 7), StateValue::Null),
        (AlignedValue::from(1u64), StateValue::Null),
    ]);
    assert_eq!(
        malformed_key.status("coinSet", 0, 1, &artifacts::digest(&malformed_key.state)),
        INVALID_ARGUMENT
    );

    let member = StateValue::Cell(Sp::new(field_value(Fr::from(1u64))));
    for (marker, expected) in [(StateValue::Null, OK), (member, INVALID_ARGUMENT)] {
        let third = coin_set_snapshot(vec![
            (coin_key(2, 5), StateValue::Null),
            (coin_key(3, 7), StateValue::Null),
            (coin_key(4, 9), marker),
        ]);
        assert_eq!(
            third.status("coinSet", 0, 1, &artifacts::digest(&third.state)),
            expected
        );
    }
}

#[test]
fn coin_set_members_match_in_every_field() {
    let _guard = one_page_test_at_a_time();
    let snapshot = coin_set_snapshot(vec![(coin_key(2, 5), StateValue::Null)]);
    let coin = coin_json(2, 5);
    assert_eq!(
        snapshot.member("coinSet", coin.clone()),
        json!({"abiVersion":1,"kind":"setMember","member":true})
    );

    let mut other_nonce = coin.clone();
    other_nonce["nonce"]["values"][31] = json!(3);
    let mut other_color = coin.clone();
    other_color["color"]["values"][31] = json!(3);
    let mut other_value = coin;
    other_value["value"] = json!("6");
    for other in [other_nonce, other_color, other_value] {
        assert_eq!(
            snapshot.member("coinSet", other.clone()),
            json!({"abiVersion":1,"kind":"setMember","member":false}),
            "{other}"
        );
    }
}

#[test]
fn coin_set_membership_refuses_a_short_nonce_and_a_damaged_marker() {
    let _guard = one_page_test_at_a_time();
    let damaged = StateValue::Cell(Sp::new(field_value(Fr::from(1u64))));
    let snapshot = coin_set_snapshot(vec![
        (coin_key(2, 5), StateValue::Null),
        (coin_key(4, 9), damaged),
    ]);
    let status = |coin: Value| {
        snapshot.member_status_at(
            "coinSet",
            Vec::new(),
            Some(coin),
            &artifacts::digest(&snapshot.plan),
            &artifacts::digest(&snapshot.state),
        )
    };
    assert_eq!(status(coin_json(2, 5)), OK);

    let mut short_nonce = coin_json(2, 5);
    short_nonce["nonce"]["values"] = json!(vec![2u8; 31]);
    assert_eq!(status(short_nonce), INVALID_ARGUMENT, "short nonce");
    assert_eq!(status(coin_json(4, 9)), INVALID_ARGUMENT, "damaged marker");
}

#[test]
fn flat_record_set_pages_follow_declared_typed_order_after_removal() {
    let _guard = one_page_test_at_a_time();
    let rows = [(true, 513), (false, 513), (true, 514)];
    let snapshot = flat_record_set_snapshot_from_rows(&rows);
    let reverse = flat_record_set_snapshot_from_rows(&[(true, 514), (false, 513), (true, 513)]);

    let first_page = json!({
        "abiVersion":1,
        "kind":"set",
        "entries":[
            {"active":false,"amount":"513"},
            {"active":true,"amount":"513"}
        ],
        "nextOffset":2
    });
    let second_page = json!({
        "abiVersion":1,
        "kind":"set",
        "entries":[{"active":true,"amount":"514"}],
        "nextOffset":null
    });
    assert_eq!(snapshot.page("memoSet", 0, 2), first_page);
    assert_eq!(snapshot.page("memoSet", 2, 2), second_page);
    assert_eq!(reverse.page("memoSet", 0, 2), first_page);
    assert_eq!(reverse.page("memoSet", 2, 2), second_page);

    let empty = flat_record_set_snapshot_from_rows(&[]);
    assert_eq!(
        empty.page("memoSet", 0, 2),
        json!({
            "abiVersion":1,
            "kind":"set",
            "entries":[],
            "nextOffset":null
        })
    );

    let after_remove_rows = rows
        .iter()
        .copied()
        .filter(|row| *row != (false, 513))
        .collect::<Vec<_>>();
    let after_remove = flat_record_set_snapshot_from_rows(&after_remove_rows);
    assert_eq!(
        after_remove.page("memoSet", 0, 1),
        json!({
            "abiVersion":1,
            "kind":"set",
            "entries":[{"active":true,"amount":"513"}],
            "nextOffset":1
        })
    );
    assert_eq!(
        after_remove.page("memoSet", 1, 1),
        json!({
            "abiVersion":1,
            "kind":"set",
            "entries":[{"active":true,"amount":"514"}],
            "nextOffset":null
        })
    );

    let malformed_marker = flat_record_set_snapshot(vec![
        (flat_record_set_key(true, 513), StateValue::Null),
        (flat_record_set_key(false, 513), StateValue::Null),
        (
            flat_record_set_key(true, 514),
            StateValue::Cell(Sp::new(field_value(Fr::from(1u64)))),
        ),
    ]);
    assert_eq!(
        malformed_marker.status("memoSet", 0, 1, &artifacts::digest(&malformed_marker.state)),
        INVALID_ARGUMENT
    );

    let mut swapped_schema: Value = serde_json::from_slice(&snapshot.plan).unwrap();
    swapped_schema["state"][0]["kind"]["tree"]["set"]["composite"]["fields"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    let malformed_record = Snapshot {
        plan: serde_json::to_vec(&swapped_schema).unwrap(),
        state: snapshot.state.clone(),
    };
    assert_eq!(
        malformed_record.status("memoSet", 0, 1, &artifacts::digest(&malformed_record.state)),
        INVALID_ARGUMENT
    );
}

#[test]
fn scalar_list_pages_validate_count_and_empty_sentinel() {
    let _guard = one_page_test_at_a_time();
    let snapshot = list_snapshot(&[11, 22, 33]);
    assert_eq!(
        snapshot.size_at("values", Vec::new()),
        json!({"abiVersion":1,"kind":"collectionSize","collection":"list","size":"3"})
    );
    assert_eq!(
        snapshot.size_at("empty", Vec::new()),
        json!({"abiVersion":1,"kind":"collectionSize","collection":"list","size":"0"})
    );
    assert_eq!(
        snapshot.page("empty", 0, 2),
        json!({
            "abiVersion": 1,
            "kind": "list",
            "entries": [],
            "nextOffset": null
        })
    );
    assert_eq!(
        snapshot.page("values", 0, 2),
        json!({
            "abiVersion": 1,
            "kind": "list",
            "entries": ["11", "22"],
            "nextOffset": 2
        })
    );
    assert_eq!(
        snapshot.page("values", 2, 2),
        json!({
            "abiVersion": 1,
            "kind": "list",
            "entries": ["33"],
            "nextOffset": null
        })
    );

    let well_formed = two_value_list_snapshot(1);
    assert_eq!(
        well_formed.page("values", 0, 2)["entries"],
        json!(["1", "2"])
    );
    assert_eq!(well_formed.size_at("values", Vec::new())["size"], "2");
    let malformed = two_value_list_snapshot(8);
    assert_eq!(
        malformed.status("values", 0, 2, &artifacts::digest(&malformed.state)),
        INVALID_ARGUMENT
    );
    assert_eq!(
        malformed.size_with_digests(
            "values",
            Vec::new(),
            &artifacts::digest(&malformed.plan),
            &artifacts::digest(&malformed.state),
        ),
        Err(INVALID_ARGUMENT)
    );
}

#[test]
fn collection_size_rejects_invalid_collection_parent_and_pins() {
    let _guard = one_page_test_at_a_time();
    let snapshot = nested_collection_snapshot();
    let plan_sha256 = artifacts::digest(&snapshot.plan);
    let state_sha256 = artifacts::digest(&snapshot.state);

    assert_eq!(
        snapshot.size_at("nestedValues", vec![bytes32_key(7)])["size"],
        "3"
    );
    assert_eq!(
        snapshot.size_with_digests("missing", Vec::new(), &plan_sha256, &state_sha256),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        snapshot.size_with_digests(
            "nestedValues",
            vec![bytes32_key(8)],
            &plan_sha256,
            &state_sha256,
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        snapshot.size_with_digests(
            "nestedValues",
            vec![native_key(7)],
            &plan_sha256,
            &state_sha256,
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        snapshot.size_with_digests(
            "nestedValues",
            vec![bytes32_key(7)],
            &"0".repeat(64),
            &state_sha256,
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        snapshot.size_with_digests(
            "nestedValues",
            vec![bytes32_key(7)],
            &plan_sha256,
            &"0".repeat(64),
        ),
        Err(INVALID_ARGUMENT)
    );
}

#[test]
fn list_head_reads_typed_values_and_rejects_invalid_paths_and_snapshots() {
    let _guard = one_page_test_at_a_time();
    let scalar = list_snapshot(&[11, 22, 33]);
    assert_eq!(
        scalar.head_at("values", Vec::new()),
        json!({"abiVersion":1,"kind":"listHead","found":true,"value":"11"})
    );
    let empty = list_snapshot(&[]);
    assert_eq!(
        empty.head_at("values", Vec::new()),
        json!({"abiVersion":1,"kind":"listHead","found":false,"value":null})
    );

    let nested = nested_collection_snapshot();
    assert_eq!(
        nested.head_at("nestedValues", vec![bytes32_key(7)]),
        json!({"abiVersion":1,"kind":"listHead","found":true,"value":"11"})
    );
    let nested_plan_sha256 = artifacts::digest(&nested.plan);
    let state_sha256 = artifacts::digest(&nested.state);
    assert_eq!(
        nested.head_with_digests(
            "nestedValues",
            vec![bytes32_key(8)],
            &nested_plan_sha256,
            &state_sha256,
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        nested.head_with_digests(
            "nestedValues",
            vec![native_key(7)],
            &nested_plan_sha256,
            &state_sha256,
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        scalar.head_with_digests(
            "values",
            Vec::new(),
            &"0".repeat(64),
            &artifacts::digest(&scalar.state),
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        scalar.head_with_digests(
            "values",
            Vec::new(),
            &artifacts::digest(&scalar.plan),
            &"0".repeat(64),
        ),
        Err(INVALID_ARGUMENT)
    );

    let checked_record = composite_collection_snapshot(AlignedValue::from(0u64), &[[5, 6, 7, 8]]);
    assert_eq!(
        checked_record.head_at("recordList", Vec::new()),
        json!({
            "abiVersion":1,
            "kind":"listHead",
            "found":true,
            "value":{
                "kind":"struct",
                "id":"Issue69CompositeMap.Ciphertext4",
                "fields":[
                    {"name":"c1x","value":{"kind":"native","value":"5"}},
                    {"name":"c1y","value":{"kind":"native","value":"6"}},
                    {"name":"c2x","value":{"kind":"native","value":"7"}},
                    {"name":"c2y","value":{"kind":"native","value":"8"}}
                ]
            }
        })
    );

    assert_eq!(
        two_value_list_snapshot(1).head_at("values", Vec::new())["value"],
        "1"
    );
    let malformed = two_value_list_snapshot(8);
    assert_eq!(
        malformed.head_with_digests(
            "values",
            Vec::new(),
            &artifacts::digest(&malformed.plan),
            &artifacts::digest(&malformed.state),
        ),
        Err(INVALID_ARGUMENT)
    );
}

#[test]
#[ignore = "requires fresh NativeScalarListMaybe and RecordListHeadMaybe outputs in the ABI fixture directories"]
fn list_head_reads_source_emitted_scalar_and_record_snapshots() -> anyhow::Result<()> {
    let _guard = one_page_test_at_a_time();
    let scalar_directory = std::path::PathBuf::from(std::env::var("NOCTIUM_LIST_HEAD_SCALAR_DIR")?);
    let (empty_scalar, populated_scalar) = emitted_list_snapshots(
        &scalar_directory,
        "NativeScalarListMaybe",
        "head",
        "push",
        "values",
        BTreeMap::from([("value".into(), json!("37"))]),
    )?;
    for (snapshot, length) in [(&empty_scalar, "0"), (&populated_scalar, "1")] {
        assert_eq!(
            snapshot.size_at("values", Vec::new()),
            json!({"abiVersion":1,"kind":"collectionSize","collection":"list","size":length})
        );
    }
    assert_eq!(
        empty_scalar.head_at("values", Vec::new()),
        json!({"abiVersion":1,"kind":"listHead","found":false,"value":null})
    );
    assert_eq!(
        populated_scalar.head_at("values", Vec::new()),
        json!({"abiVersion":1,"kind":"listHead","found":true,"value":"37"})
    );

    let record_directory = std::path::PathBuf::from(std::env::var("NOCTIUM_LIST_HEAD_RECORD_DIR")?);
    let (empty_record, populated_record) = emitted_list_snapshots(
        &record_directory,
        "RecordListHeadMaybe",
        "peek",
        "seed",
        "inbox",
        BTreeMap::new(),
    )?;
    assert_eq!(
        empty_record.head_at("inbox", Vec::new()),
        json!({"abiVersion":1,"kind":"listHead","found":false,"value":null})
    );
    assert_eq!(
        populated_record.head_at("inbox", Vec::new()),
        json!({
            "abiVersion":1,
            "kind":"listHead",
            "found":true,
            "value":{
                "kind":"struct",
                "id":"RecordListHeadMaybe.Memo",
                "fields":[
                    {"name":"first","value":{"kind":"native","value":"17"}},
                    {"name":"second","value":{"kind":"native","value":"23"}}
                ]
            }
        })
    );
    Ok(())
}

#[test]
fn composite_record_map_and_list_pages_decode_checked_values() {
    let _guard = one_page_test_at_a_time();
    let snapshot = composite_collection_snapshot(composite_record([1, 2, 3, 4]), &[[5, 6, 7, 8]]);
    let map_record = json!({
        "kind":"struct",
        "id":"Issue69CompositeMap.Ciphertext4",
        "fields":[
            {"name":"c1x","value":{"kind":"native","value":"1"}},
            {"name":"c1y","value":{"kind":"native","value":"2"}},
            {"name":"c2x","value":{"kind":"native","value":"3"}},
            {"name":"c2y","value":{"kind":"native","value":"4"}}
        ]
    });
    assert_eq!(
        snapshot.page("records", 0, 2),
        json!({
            "abiVersion":1,
            "kind":"map",
            "entries":[{"key":{"kind":"bytes","values":vec![7u8;32]},"value":map_record}],
            "nextOffset":null
        })
    );
    assert_eq!(
        snapshot.lookup("records", json!({"kind":"bytes","values":vec![7u8;32]})),
        json!({
            "abiVersion":1,
            "kind":"mapLookup",
            "found":true,
            "value":map_record
        })
    );
    assert_eq!(
        snapshot.lookup("records", json!({"kind":"bytes","values":vec![8u8;32]})),
        json!({
            "abiVersion":1,
            "kind":"mapLookup",
            "found":false,
            "value":null
        })
    );
    assert_eq!(
        snapshot.page("recordList", 0, 2),
        json!({
            "abiVersion":1,
            "kind":"list",
            "entries":[{
                "kind":"struct",
                "id":"Issue69CompositeMap.Ciphertext4",
                "fields":[
                    {"name":"c1x","value":{"kind":"native","value":"5"}},
                    {"name":"c1y","value":{"kind":"native","value":"6"}},
                    {"name":"c2x","value":{"kind":"native","value":"7"}},
                    {"name":"c2y","value":{"kind":"native","value":"8"}}
                ]
            }],
            "nextOffset":null
        })
    );

    let malformed = composite_collection_snapshot(AlignedValue::from(1u64), &[[5, 6, 7, 8]]);
    assert_eq!(
        malformed.status("records", 0, 2, &artifacts::digest(&malformed.state)),
        INVALID_ARGUMENT
    );
}

#[test]
fn swift_record_list_fixture_replays_exact_native_pages() {
    let _guard = one_page_test_at_a_time();
    const ROOT: &str = "tests/fixtures/snapshots/RecordList";
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(ROOT);
    let plan = std::fs::read(directory.join("plan.impact.json")).unwrap();
    let record = |values: [u64; 4]| {
        json!({
            "kind":"struct",
            "id":"Issue69CompositeMap.Ciphertext4",
            "fields":[
                {"name":"c1x","value":{"kind":"native","value":values[0].to_string()}},
                {"name":"c1y","value":{"kind":"native","value":values[1].to_string()}},
                {"name":"c2x","value":{"kind":"native","value":values[2].to_string()}},
                {"name":"c2y","value":{"kind":"native","value":values[3].to_string()}},
            ]
        })
    };
    let snapshot = |name: &str| Snapshot {
        plan: plan.clone(),
        state: std::fs::read(directory.join(format!("{name}.state"))).unwrap(),
    };
    let empty = snapshot("empty");
    assert_eq!(
        empty.page("recordList", 0, 1),
        json!({"abiVersion":1,"kind":"list","entries":[],"nextOffset":null})
    );
    let populated = snapshot("populated");
    for (offset, values, next) in [
        (0, [5, 6, 7, 8], json!(1)),
        (1, [9, 10, 11, 12], json!(2)),
        (2, [13, 14, 15, 16], Value::Null),
    ] {
        assert_eq!(
            populated.page("recordList", offset, 1),
            json!({"abiVersion":1,"kind":"list","entries":[record(values)],"nextOffset":next})
        );
    }
    let malformed = snapshot("malformed");
    assert_eq!(
        malformed.status("recordList", 0, 1, &artifacts::digest(&malformed.state)),
        INVALID_ARGUMENT
    );
    assert_eq!(
        populated.status(
            "recordList",
            0,
            1,
            &tamper_digest(&artifacts::digest(&populated.state))
        ),
        INVALID_ARGUMENT
    );
}

fn swift_nested_set(first: &[u8], second: &[u8]) -> StateValue<Db> {
    let set = |members: &[u8]| {
        StateValue::Map(members.iter().fold(HashMap::new(), |set, member| {
            set.insert(AlignedValue::from([*member; 32]), StateValue::Null)
        }))
    };
    let owner = |last: u8| {
        let mut bytes = [7u8; 32];
        bytes[31] = last;
        AlignedValue::from(bytes)
    };
    StateValue::Map(
        HashMap::new()
            .insert(owner(1), set(first))
            .insert(owner(2), set(second)),
    )
}

#[test]
fn state_only_swift_fixtures_match_their_declared_contents() {
    let check = |directory: &str, plan: Value, states: Vec<(&str, StateValue<Db>)>| {
        let plan = serde_json::to_vec(&plan).unwrap();
        let states: Vec<_> = states
            .into_iter()
            .map(|(name, state)| {
                let state = ChargedState::new(StateValue::Array(vec![state].into()));
                let snapshot = Snapshot::from_plan_bytes(plan.clone(), state);
                (format!("{name}.state"), snapshot.state)
            })
            .collect();
        let files: Vec<(&str, &[u8])> = std::iter::once(("plan.impact.json", plan.as_slice()))
            .chain(
                states
                    .iter()
                    .map(|(name, bytes)| (name.as_str(), &bytes[..])),
            )
            .collect();
        export_or_compare(
            "NOCTIUM_SWIFT_STATE_ONLY_FIXTURES",
            &swift_fixture(directory),
            &files,
        );
    };

    let nested = json!({"map":["Bytes<32>",{"set":"Bytes<32>"}]});
    check(
        "NestedSet",
        plan(vec![
            json!({"name":"nestedMembers", "kind":{"tree":nested}}),
        ]),
        vec![
            ("empty", swift_nested_set(&[], &[])),
            ("inserted", swift_nested_set(&[1, 4, 9], &[2, 5])),
            ("removed", swift_nested_set(&[1, 9], &[2, 5])),
        ],
    );

    let list_with_cell_as_tail = StateValue::Array(
        vec![
            StateValue::Cell(Sp::new(composite_record([5, 6, 7, 8]))),
            StateValue::Cell(Sp::new(AlignedValue::from(0u64))),
            StateValue::Cell(Sp::new(AlignedValue::from(1u64))),
        ]
        .into(),
    );
    let list = json!({"list":{"composite":composite_record_schema()}});
    check(
        "RecordList",
        plan(vec![json!({"name":"recordList", "kind":{"tree":list}})]),
        vec![
            ("empty", composite_list(&[])),
            (
                "populated",
                composite_list(&[[5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16]]),
            ),
            ("malformed", list_with_cell_as_tail),
        ],
    );

    let memos = |rows: &[(bool, u16)]| {
        StateValue::Map(rows.iter().fold(HashMap::new(), |set, (active, amount)| {
            set.insert(flat_record_set_key(*active, *amount), StateValue::Null)
        }))
    };
    let set = json!({"set":{"composite":flat_record_set_schema()}});
    check(
        "RecordSet",
        plan(vec![json!({"name":"memoSet", "kind":{"tree":set}})]),
        vec![
            ("empty", memos(&[])),
            (
                "populated",
                memos(&[(false, 513), (true, 513), (true, 514)]),
            ),
            ("removed", memos(&[(true, 513), (true, 514)])),
        ],
    );
}

#[test]
#[ignore = "requires fresh RecordMapKeys outputs in NOCTIUM_RECORD_MAP_KEY_PAGE_DIR"]
fn record_key_map_pages_sort_and_validate_typed_keys() -> anyhow::Result<()> {
    let _guard = one_page_test_at_a_time();
    let directory = std::path::PathBuf::from(std::env::var("NOCTIUM_RECORD_MAP_KEY_PAGE_DIR")?);
    let stem = "RecordMapKeys.update";
    let plan_bytes = std::fs::read(directory.join(format!("{stem}.impact.json")))?;
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let circuit = load_circuit(std::fs::read(directory.join(format!("{stem}.zkir")))?.as_slice())?;
    let empty = create_state(&plan, &BTreeMap::from([("memos".into(), json!([]))]))?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let records = [(true, 513u16, 33u16), (false, 513, 22), (true, 514, 44)];
    let snapshot = |reverse: bool| -> anyhow::Result<Snapshot> {
        let mut state = empty.clone();
        let mut records = records;
        if reverse {
            records.reverse();
        }
        for (active, amount, value) in records {
            let arguments = BTreeMap::from([
                ("active".into(), json!(active)),
                ("amount".into(), json!(amount.to_string())),
                ("value".into(), json!(value.to_string())),
            ]);
            let execution = prepare(&plan, &arguments, &state, parameters, address)?;
            assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
            assert_eq!(execution.returns_json()["presentBefore"], json!(false));
            assert_eq!(execution.returns_json()["presentAfter"], json!(true));
            state = execution.after.state;
        }
        Ok(Snapshot::from_plan_bytes(plan_bytes.clone(), state))
    };

    let forward = snapshot(false)?;
    let reverse = snapshot(true)?;
    let first_page = json!({
        "abiVersion":1,
        "kind":"map",
        "entries":[
            {"key":{"active":false,"amount":"513"},"value":"22"},
            {"key":{"active":true,"amount":"513"},"value":"33"}
        ],
        "nextOffset":2
    });
    let second_page = json!({
        "abiVersion":1,
        "kind":"map",
        "entries":[
            {"key":{"active":true,"amount":"514"},"value":"44"}
        ],
        "nextOffset":null
    });
    assert_eq!(forward.page("memos", 0, 2), first_page);
    assert_eq!(forward.page("memos", 2, 2), second_page);
    assert_eq!(reverse.page("memos", 0, 2), first_page);
    assert_eq!(reverse.page("memos", 2, 2), second_page);
    assert_eq!(
        forward.lookup("memos", json!({"active":false,"amount":"513"})),
        json!({
            "abiVersion":1,
            "kind":"mapLookup",
            "found":true,
            "value":"22"
        })
    );
    assert_eq!(
        forward.lookup("memos", json!({"active":true,"amount":"513"})),
        json!({
            "abiVersion":1,
            "kind":"mapLookup",
            "found":true,
            "value":"33"
        })
    );
    assert_eq!(
        forward.lookup("memos", json!({"active":true,"amount":"515"})),
        json!({
            "abiVersion":1,
            "kind":"mapLookup",
            "found":false,
            "value":null
        })
    );

    let mut malformed_schema: Value = serde_json::from_slice(&plan_bytes)?;
    malformed_schema["state"][0]["kind"]["tree"]["map"][0]["composite"]["fields"][1]["type"] =
        json!("Bool");
    let malformed_schema = Snapshot {
        plan: serde_json::to_vec(&malformed_schema)?,
        state: forward.state.clone(),
    };
    assert_eq!(
        malformed_schema.status("memos", 0, 2, &artifacts::digest(&malformed_schema.state)),
        INVALID_ARGUMENT
    );

    let one_entry = |key: AlignedValue| {
        let map = HashMap::new().insert(key, StateValue::Cell(Sp::new(AlignedValue::from(33u16))));
        Snapshot::from_plan_bytes(
            plan_bytes.clone(),
            ChargedState::new(StateValue::Array(vec![StateValue::Map(map)].into())),
        )
    };
    let record_key = AlignedValue::concat(&[AlignedValue::from(true), AlignedValue::from(513u16)]);
    assert_eq!(
        one_entry(record_key).page("memos", 0, 2),
        json!({
            "abiVersion":1,
            "kind":"map",
            "entries":[{"key":{"active":true,"amount":"513"},"value":"33"}],
            "nextOffset":null
        })
    );
    let malformed_payload = one_entry(field_value(Fr::from(513u64)));
    assert_eq!(
        malformed_payload.status("memos", 0, 2, &artifacts::digest(&malformed_payload.state)),
        INVALID_ARGUMENT
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh RootFixedByteRecordMap.insertPair outputs and pinned Compact output"]
fn record_key_map_pages_with_fixed_bytes_match_compact() -> anyhow::Result<()> {
    let _guard = one_page_test_at_a_time();
    let directory = std::path::PathBuf::from(std::env::var("NOCTIUM_FIXED_RECORD_MAP_PAGE_DIR")?);
    let compact_path =
        std::path::PathBuf::from(std::env::var("NOCTIUM_FIXED_RECORD_MAP_PAGE_COMPACT")?);
    let stem = "RootFixedByteRecordMap.insertPair";
    let plan_bytes = std::fs::read(directory.join(format!("{stem}.impact.json")))?;
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let circuit = load_circuit(std::fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let compact: Value = serde_json::from_slice(&std::fs::read(&compact_path)?)?;
    assert_eq!(compact["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(compact["runtime"], "0.23.0");

    let tag = [7u8];
    let first_id = [3u8; 33];
    let mut late_id = first_id;
    late_id[32] = 4;
    let empty = create_state(&plan, &BTreeMap::from([("memos".into(), json!([]))]))?;
    let snapshot = |reverse: bool| -> anyhow::Result<Snapshot> {
        let (first_id, first_value, late_id, late_value) = if reverse {
            (&late_id, 303u16, &first_id, 101u16)
        } else {
            (&first_id, 101u16, &late_id, 303u16)
        };
        let arguments = BTreeMap::from([
            (
                "tag".into(),
                json!({"kind":"bytes", "values":tag.as_slice()}),
            ),
            (
                "firstId".into(),
                json!({"kind":"bytes", "values":first_id.as_slice()}),
            ),
            (
                "lateId".into(),
                json!({"kind":"bytes", "values":late_id.as_slice()}),
            ),
            ("firstValue".into(), json!(first_value.to_string())),
            ("lateValue".into(), json!(late_value.to_string())),
        ]);
        let execution = prepare(
            &plan,
            &arguments,
            &empty,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        Ok(Snapshot::from_plan_bytes(
            plan_bytes.clone(),
            execution.after.state,
        ))
    };

    let forward = snapshot(false)?;
    let reverse = snapshot(true)?;
    assert_eq!(forward.state, reverse.state);
    let compact_entries = compact["recordMapPageEntries"]
        .as_array()
        .ok_or_else(|| anyhow::anyhow!("Compact output is missing recordMapPageEntries"))?;
    assert_eq!(compact_entries.len(), 2);
    for snapshot in [&forward, &reverse] {
        let first_page = snapshot.page("memos", 0, 1);
        let next_offset = first_page["nextOffset"].as_u64().unwrap() as usize;
        assert_eq!(next_offset, 1);
        let late_page = snapshot.page("memos", next_offset, 1);
        for (page, expected_offset) in [(&first_page, json!(1)), (&late_page, Value::Null)] {
            assert_eq!(page["abiVersion"], 1);
            assert_eq!(page["kind"], "map");
            assert_eq!(page["entries"].as_array().unwrap().len(), 1);
            assert_eq!(page["nextOffset"], expected_offset);
        }
        assert_eq!(
            snapshot.page("memos", 2, 1),
            json!({
                "abiVersion": 1,
                "kind": "map",
                "entries": [],
                "nextOffset": null
            })
        );

        assert_eq!(
            [&first_page["entries"][0], &late_page["entries"][0]],
            [&compact_entries[0], &compact_entries[1]]
        );
    }

    fn aligned_bytes(value: &[u8]) -> AlignedValue {
        AlignedValue::new(
            FabValue(vec![ValueAtom::from(value)]),
            Alignment::singleton(AlignmentAtom::Bytes {
                length: value.len() as u32,
            }),
        )
        .unwrap()
    }
    let one_entry = |id: &[u8]| {
        let map = HashMap::new().insert(
            AlignedValue::concat(&[aligned_bytes(&tag), aligned_bytes(id)]),
            StateValue::Cell(Sp::new(AlignedValue::from(101u16))),
        );
        Snapshot::from_plan_bytes(
            plan_bytes.clone(),
            ChargedState::new(StateValue::Array(vec![StateValue::Map(map)].into())),
        )
    };
    assert_eq!(
        one_entry(&first_id).page("memos", 0, 1),
        json!({
            "abiVersion": 1,
            "kind": "map",
            "entries": [compact_entries[0]],
            "nextOffset": null
        })
    );
    let malformed = one_entry(&first_id[..32]);
    assert_eq!(
        malformed.status("memos", 0, 1, &artifacts::digest(&malformed.state)),
        INVALID_ARGUMENT
    );
    export_or_compare(
        "NOCTIUM_SWIFT_FIXED_RECORD_MAP_FIXTURE",
        &swift_fixture("FixedRecordMap"),
        &[
            ("plan.impact.json", &forward.plan),
            ("populated.state", &forward.state),
            ("malformed.state", &malformed.state),
        ],
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh FixedByteRecordSet outputs and compact.json in NOCTIUM_FIXED_BYTE_RECORD_SET_PAGE_DIR"]
fn source_emitted_fixed_byte_record_set_pages_match_compact() -> anyhow::Result<()> {
    let _guard = one_page_test_at_a_time();
    let directory =
        std::path::PathBuf::from(std::env::var("NOCTIUM_FIXED_BYTE_RECORD_SET_PAGE_DIR")?);
    let stem = "FixedByteRecordSet.update";
    let plan_bytes = std::fs::read(directory.join(format!("{stem}.impact.json")))?;
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let circuit = load_circuit(std::fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let compact: Value = serde_json::from_slice(&std::fs::read(directory.join("compact.json"))?)?;
    assert_eq!(compact["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(compact["runtime"], "0.23.0");
    let expected_selected = compact["selectedPageEntries"]
        .as_array()
        .ok_or_else(|| anyhow::anyhow!("missing Compact selectedPageEntries"))?;
    let expected_sibling = compact["siblingPageEntries"]
        .as_array()
        .ok_or_else(|| anyhow::anyhow!("missing Compact siblingPageEntries"))?;
    assert_eq!(expected_selected.len(), 2);
    assert_eq!(expected_sibling.len(), 1);

    let owner = [1u8; 32];
    let sibling_owner = [2u8; 32];
    let tag = [7u8];
    let first_id = [3u8; 33];
    let mut late_id = first_id;
    late_id[32] = 4;
    let mut absent_id = first_id;
    absent_id[32] = 5;
    let inputs = BTreeMap::from([
        ("owner".into(), json!({"kind":"bytes","values":owner})),
        (
            "siblingOwner".into(),
            json!({"kind":"bytes","values":sibling_owner}),
        ),
        ("tag".into(), json!({"kind":"bytes","values":tag})),
        (
            "firstId".into(),
            json!({"kind":"bytes","values":first_id.as_slice()}),
        ),
        (
            "lateId".into(),
            json!({"kind":"bytes","values":late_id.as_slice()}),
        ),
        (
            "missingKeyId".into(),
            json!({"kind":"bytes","values":absent_id.as_slice()}),
        ),
    ]);
    let empty = create_state(&plan, &BTreeMap::from([("buckets".into(), json!([]))]))?;
    let execution = prepare(
        &plan,
        &inputs,
        &empty,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert_eq!(execution.returns_json()["count"], "2");
    assert_eq!(execution.returns_json()["siblingCount"], "1");
    let state = execution.after.state;
    let snapshot = Snapshot::from_plan_bytes(plan_bytes.clone(), state.clone());
    let original_state = snapshot.state.clone();
    export_or_compare(
        "NOCTIUM_SWIFT_FIXED_BYTE_RECORD_SET_FIXTURE",
        &swift_fixture("FixedByteRecordSet"),
        &[
            ("plan.impact.json", &snapshot.plan),
            ("populated.state", &snapshot.state),
        ],
    );
    if let Ok(export) = std::env::var("NOCTIUM_FIXED_BYTE_RECORD_SET_MEMBER_EXPORT_DIR") {
        let export = std::path::PathBuf::from(export);
        std::fs::create_dir_all(&export)?;
        std::fs::write(export.join("tagged.state"), &snapshot.state)?;
    }

    let member = |owner: u8, id: &[u8]| -> Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(&snapshot.plan),
            "stateSha256": artifacts::digest(&snapshot.state),
            "name": "buckets",
            "keys": [bytes32_key(owner)],
            "key": {
                "tag": {"kind":"bytes","values":tag},
                "id": {"kind":"bytes","values":id},
            },
        }))
        .unwrap();
        let mut token = u64::MAX;
        let status = unsafe {
            noctium_ledger_set_member(
                request.as_ptr(),
                request.len(),
                snapshot.plan.as_ptr(),
                snapshot.plan.len(),
                snapshot.state.as_ptr(),
                snapshot.state.len(),
                &mut token,
            )
        };
        if status != OK {
            assert_eq!(token, 0, "rejected Set membership left a result token");
            return Err(status);
        }
        assert_ne!(token, 0);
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
    };
    let membership = |present| json!({"abiVersion":1,"kind":"setMember","member":present});
    assert_eq!(compact["outputs"][0], true);
    assert_eq!(compact["outputs"][1], true);
    assert_eq!(compact["outputs"][2], false);
    assert_eq!(compact["outputs"][3], true);
    assert_eq!(member(1, &first_id), Ok(membership(true)));
    assert_eq!(member(1, &late_id), Ok(membership(true)));
    assert_eq!(member(1, &absent_id), Ok(membership(false)));
    assert_eq!(member(2, &first_id), Ok(membership(true)));
    assert_eq!(member(2, &late_id), Ok(membership(false)));
    assert_eq!(member(1, &first_id[..32]), Err(INVALID_ARGUMENT));
    assert_eq!(member(9, &first_id), Err(INVALID_ARGUMENT));
    assert_eq!(snapshot.state, original_state);

    let selected_path = vec![bytes32_key(1)];
    let sibling_path = vec![bytes32_key(2)];
    for (offset, expected_next) in [(0, json!(1)), (1, Value::Null)] {
        let page = snapshot.page_at("buckets", selected_path.clone(), offset, 1);
        assert_eq!(page["abiVersion"], 1);
        assert_eq!(page["kind"], "set");
        assert_eq!(page["entries"].as_array().unwrap().len(), 1);
        assert_eq!(page["entries"][0], expected_selected[offset]);
        assert_eq!(page["nextOffset"], expected_next);
    }
    assert_eq!(
        snapshot.page_at("buckets", selected_path.clone(), 2, 1),
        json!({"abiVersion":1,"kind":"set","entries":[],"nextOffset":null})
    );
    assert_eq!(
        snapshot.page_at("buckets", sibling_path, 0, 1),
        json!({"abiVersion":1,"kind":"set","entries":expected_sibling,"nextOffset":null})
    );
    assert_eq!(expected_selected[0]["id"]["values"][32], 3);
    assert_eq!(expected_selected[1]["id"]["values"][32], 4);
    assert_eq!(
        expected_selected[0]["id"]["values"]
            .as_array()
            .unwrap()
            .len(),
        33
    );
    assert_eq!(
        expected_selected[1]["id"]["values"]
            .as_array()
            .unwrap()
            .len(),
        33
    );

    let digest = artifacts::digest(&snapshot.state);
    assert_eq!(
        snapshot.status_at(
            "buckets",
            vec![json!({
                "type":"Bytes<31>","value":{"kind":"bytes","values":vec![1u8;31]}
            })],
            0,
            1,
            &digest
        ),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.status_at("buckets", vec![bytes32_key(3)], 0, 1, &digest),
        INVALID_ARGUMENT
    );

    fn aligned_bytes(value: &[u8]) -> AlignedValue {
        AlignedValue::new(
            FabValue(vec![ValueAtom::from(value)]),
            Alignment::singleton(AlignmentAtom::Bytes {
                length: value.len() as u32,
            }),
        )
        .unwrap()
    }
    let late_key = AlignedValue::concat(&[aligned_bytes(&tag), aligned_bytes(&late_id)]);
    let StateValue::Array(slots) = state.get_ref() else {
        anyhow::bail!("expected source-emitted state array");
    };
    let Some(StateValue::Map(buckets)) = slots.get(0) else {
        anyhow::bail!("expected source-emitted buckets map");
    };
    let selected = buckets.get(&AlignedValue::from(owner)).unwrap();
    let StateValue::Map(members) = &*selected else {
        anyhow::bail!("expected selected Set-backed map");
    };
    assert!(matches!(
        members.get(&late_key).as_deref(),
        Some(StateValue::Null)
    ));
    let malformed_members = members.clone().insert(
        late_key,
        StateValue::Cell(Sp::new(field_value(Fr::from(1u64)))),
    );
    let malformed_buckets = buckets.clone().insert(
        AlignedValue::from(owner),
        StateValue::Map(malformed_members),
    );
    let malformed = Snapshot::from_plan_bytes(
        plan_bytes,
        ChargedState::new(StateValue::Array(
            vec![StateValue::Map(malformed_buckets)].into(),
        )),
    );
    assert_eq!(
        malformed.status_at(
            "buckets",
            selected_path,
            0,
            1,
            &artifacts::digest(&malformed.state)
        ),
        INVALID_ARGUMENT
    );
    assert_eq!(snapshot.state, original_state);
    Ok(())
}

#[test]
fn nested_scalar_collection_pages_follow_typed_paths() {
    let _guard = one_page_test_at_a_time();
    let snapshot = nested_collection_snapshot();
    let owner_path = vec![bytes32_key(7)];

    assert_eq!(
        snapshot.page_at("nestedFlags", owner_path.clone(), 0, 2),
        json!({
            "abiVersion": 1,
            "kind": "map",
            "entries": [
                {"key":"1","value":true},
                {"key":"2","value":false}
            ],
            "nextOffset": 2
        })
    );
    assert_eq!(
        snapshot.page_at("nestedMembers", owner_path.clone(), 0, 2),
        json!({
            "abiVersion": 1,
            "kind": "set",
            "entries": [
                {"kind":"bytes","values":vec![1u8;32]},
                {"kind":"bytes","values":vec![4u8;32]}
            ],
            "nextOffset": 2
        })
    );
    assert_eq!(
        snapshot.page_at("nestedValues", owner_path.clone(), 1, 2),
        json!({
            "abiVersion": 1,
            "kind": "list",
            "entries": ["22", "33"],
            "nextOffset": null
        })
    );

    assert_eq!(
        snapshot.lookup_at("nestedFlags", owner_path.clone(), json!("1")),
        json!({
            "abiVersion":1,
            "kind":"mapLookup",
            "found":true,
            "value":true
        })
    );
    assert_eq!(
        snapshot.lookup_at("nestedFlags", owner_path.clone(), json!("99")),
        json!({
            "abiVersion":1,
            "kind":"mapLookup",
            "found":false,
            "value":null
        })
    );

    let state_digest = artifacts::digest(&snapshot.state);
    assert_eq!(
        snapshot.lookup_status_at("nestedFlags", Vec::new(), Some(json!("1")), &state_digest),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.lookup_status_at(
            "nestedFlags",
            vec![native_key(7)],
            Some(json!("1")),
            &state_digest
        ),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.lookup_status_at(
            "nestedFlags",
            vec![bytes32_key(8)],
            Some(json!("1")),
            &state_digest
        ),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.status_at("nestedFlags", vec![native_key(7)], 0, 2, &state_digest),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.status_at("nestedFlags", vec![bytes32_key(8)], 0, 2, &state_digest),
        INVALID_ARGUMENT
    );
    assert_eq!(
        snapshot.status_at(
            "nestedFlags",
            vec![bytes32_key(7), native_key(1)],
            0,
            2,
            &state_digest
        ),
        INVALID_ARGUMENT
    );
}

#[test]
#[ignore = "requires fresh Lean outputs in NOCTIUM_SET_DIR and NOCTIUM_RECORD_SET_COLLECTIONS_DIR"]
fn source_emitted_sets_support_native_and_checked_record_membership() -> anyhow::Result<()> {
    let _guard = one_page_test_at_a_time();
    let native_dir = std::path::PathBuf::from(
        std::env::var_os("NOCTIUM_SET_DIR").expect("NativeSet Lean outputs"),
    );
    let native_plan_bytes = std::fs::read(native_dir.join("NativeSet.update.impact.json"))?;
    let native_plan: Plan = serde_json::from_slice(&native_plan_bytes)?;
    let native_circuit =
        load_circuit(std::fs::read(native_dir.join("NativeSet.update.zkir"))?.as_slice())?;
    let native_state = create_state(
        &native_plan,
        &BTreeMap::from([
            ("registered".into(), json!([])),
            ("groups".into(), json!([])),
        ]),
    )?;
    let initial = Snapshot::from_plan_bytes(native_plan_bytes.clone(), native_state.clone());
    assert_eq!(
        initial.size_at("groups", Vec::new()),
        json!({"abiVersion":1,"kind":"collectionSize","collection":"map","size":"0"})
    );
    let native_inputs = BTreeMap::from([
        ("bucket".into(), json!("1")),
        ("tag".into(), bytes32_member_key(7)),
        ("adding".into(), json!(true)),
        ("removing".into(), json!(false)),
        ("clearing".into(), json!(false)),
    ]);
    let native_step = prepare(
        &native_plan,
        &native_inputs,
        &native_state,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(
        check(&native_step, &native_circuit)?,
        native_step.activity_schedule
    );
    let native = Snapshot::from_plan_bytes(native_plan_bytes, native_step.after.state);
    assert_eq!(
        native.size_at("groups", Vec::new()),
        json!({"abiVersion":1,"kind":"collectionSize","collection":"map","size":"1"})
    );
    assert_eq!(
        native.size_at("groups", vec![native_key(1)]),
        json!({"abiVersion":1,"kind":"collectionSize","collection":"set","size":"1"})
    );
    assert_eq!(
        native.member("registered", bytes32_member_key(7)),
        json!({"abiVersion":1,"kind":"setMember","member":true})
    );
    assert_eq!(
        native.member_at("groups", vec![native_key(1)], bytes32_member_key(7)),
        json!({"abiVersion":1,"kind":"setMember","member":true})
    );

    let record_dir = std::path::PathBuf::from(
        std::env::var_os("NOCTIUM_RECORD_SET_COLLECTIONS_DIR")
            .expect("RecordSetCollections Lean outputs"),
    );
    let record_plan_bytes =
        std::fs::read(record_dir.join("RecordSetCollections.update.impact.json"))?;
    let record_plan: Plan = serde_json::from_slice(&record_plan_bytes)?;
    let record_circuit = load_circuit(
        std::fs::read(record_dir.join("RecordSetCollections.update.zkir"))?.as_slice(),
    )?;
    let record_state = create_state(
        &record_plan,
        &BTreeMap::from([("memoSet".into(), json!([]))]),
    )?;
    let record_inputs = BTreeMap::from([
        ("active".into(), json!(true)),
        ("amount".into(), json!("513")),
        ("adding".into(), json!(true)),
        ("clear".into(), json!(false)),
    ]);
    let record_step = prepare(
        &record_plan,
        &record_inputs,
        &record_state,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(
        check(&record_step, &record_circuit)?,
        record_step.activity_schedule
    );
    let record = Snapshot::from_plan_bytes(record_plan_bytes, record_step.after.state);
    assert_eq!(
        record.member("memoSet", json!({"active":true,"amount":"513"})),
        json!({"abiVersion":1,"kind":"setMember","member":true})
    );
    assert_eq!(
        record.member("memoSet", json!({"active":false,"amount":"513"})),
        json!({"abiVersion":1,"kind":"setMember","member":false})
    );
    Ok(())
}

#[test]
fn pinned_cell_get_decodes_scalar_record_u128_and_opaque_values() {
    let _guard = one_page_test_at_a_time();
    let scalar = Snapshot::new(
        plan(vec![json!({"name":"total","kind":{"cell":"Native"}})]),
        ChargedState::new(StateValue::Array(
            vec![StateValue::Cell(Sp::new(field_value(Fr::from(42u64))))].into(),
        )),
    );
    assert_eq!(
        scalar.cell_get("total"),
        json!({"abiVersion":1,"kind":"cell","value":"42"})
    );

    let record = Snapshot::new(
        plan(vec![json!({
            "name":"memo",
            "kind":{"tree":{"composite":flat_record_set_schema()}}
        })]),
        ChargedState::new(StateValue::Array(
            vec![StateValue::Cell(Sp::new(flat_record_set_key(true, 513)))].into(),
        )),
    );
    assert_eq!(
        record.cell_get("memo"),
        json!({
            "abiVersion":1,
            "kind":"cell",
            "value":{"active":true,"amount":"513"}
        })
    );

    let u128_value = u128::MAX;
    let u128_cell = Snapshot::new(
        plan(vec![json!({
            "name":"totalSupply",
            "kind":{"cell":"UIntRange<340282366920938463463374607431768211456>"}
        })]),
        ChargedState::new(StateValue::Array(
            vec![StateValue::Cell(Sp::new(AlignedValue::from(u128_value)))].into(),
        )),
    );
    assert_eq!(
        u128_cell.cell_get("totalSupply"),
        json!({
            "abiVersion":1,
            "kind":"cell",
            "value":"340282366920938463463374607431768211455"
        })
    );

    let opaque = Snapshot::new(
        plan(vec![json!({"name":"label","kind":{"opaqueString":true}})]),
        ChargedState::new(StateValue::Array(
            vec![StateValue::Cell(Sp::new(AlignedValue {
                value: FabValue(vec![ValueAtom::from(b"stored label".as_slice())]),
                alignment: Alignment::singleton(AlignmentAtom::Compress),
            }))]
            .into(),
        )),
    );
    assert_eq!(
        opaque.cell_get("label"),
        json!({
            "abiVersion":1,
            "kind":"cell",
            "value":{"kind":"opaqueString","value":"stored label"}
        })
    );
}

#[test]
fn every_read_refuses_a_plan_without_its_state_layout() {
    let _guard = one_page_test_at_a_time();
    let nested = nested_collection_snapshot();
    let cell = Snapshot::new(
        plan(vec![json!({"name":"total","kind":{"cell":"Native"}})]),
        ChargedState::new(StateValue::Array(
            vec![StateValue::Cell(Sp::new(field_value(Fr::from(1u64))))].into(),
        )),
    );
    let statuses = |nested: &Snapshot, cell: &Snapshot| {
        let owner = || vec![bytes32_key(7)];
        let plan_digest = artifacts::digest(&nested.plan);
        let state_digest = artifacts::digest(&nested.state);
        let status = |result: Result<Value, i32>| result.err().unwrap_or(OK);
        [
            nested.status_at("nestedFlags", owner(), 0, 2, &state_digest),
            nested.lookup_status_at("nestedFlags", owner(), Some(json!("1")), &state_digest),
            nested.member_status_at(
                "nestedMembers",
                owner(),
                Some(bytes32_member_key(1)),
                &plan_digest,
                &state_digest,
            ),
            status(nested.head_with_digests("nestedValues", owner(), &plan_digest, &state_digest)),
            status(nested.size_with_digests("nestedValues", owner(), &plan_digest, &state_digest)),
            status(cell.cell_get_with_request(json!({
                "abiVersion":1,
                "planSha256":artifacts::digest(&cell.plan),
                "stateSha256":artifacts::digest(&cell.state),
                "name":"total",
                "keys":[]
            }))),
        ]
    };
    assert_eq!(statuses(&nested, &cell), [OK; 6]);
    assert_eq!(
        statuses(&nested.without_state_layout(), &cell.without_state_layout()),
        [INVALID_ARGUMENT; 6]
    );
}

#[test]
fn pinned_cell_get_rejects_bad_alignment_pins_keys_and_collections() {
    let _guard = one_page_test_at_a_time();
    let malformed_alignment = Snapshot::new(
        plan(vec![json!({"name":"total","kind":{"cell":"Native"}})]),
        ChargedState::new(StateValue::Array(
            vec![StateValue::Cell(Sp::new(AlignedValue::from([1u8; 16])))].into(),
        )),
    );
    assert_eq!(
        malformed_alignment.cell_get_with_request(json!({
            "abiVersion":1,
            "planSha256":artifacts::digest(&malformed_alignment.plan),
            "stateSha256":artifacts::digest(&malformed_alignment.state),
            "name":"total",
            "keys":[]
        })),
        Err(INVALID_ARGUMENT)
    );

    let scalar = Snapshot::new(
        plan(vec![json!({"name":"total","kind":{"cell":"Native"}})]),
        ChargedState::new(StateValue::Array(
            vec![StateValue::Cell(Sp::new(field_value(Fr::from(1u64))))].into(),
        )),
    );
    assert_eq!(scalar.cell_get("total")["value"], "1");
    let valid_request = json!({
        "abiVersion":1,
        "planSha256":artifacts::digest(&scalar.plan),
        "stateSha256":artifacts::digest(&scalar.state),
        "name":"total",
        "keys":[]
    });

    for (field, digest) in [
        ("planSha256", artifacts::digest(&scalar.plan)),
        ("stateSha256", artifacts::digest(&scalar.state)),
    ] {
        let mut request = valid_request.clone();
        request[field] = json!(if let Some(rest) = digest.strip_prefix('0') {
            format!("1{rest}")
        } else {
            format!("0{}", &digest[1..])
        });
        assert_eq!(scalar.cell_get_with_request(request), Err(INVALID_ARGUMENT));
    }

    let mut keyed_request = valid_request;
    keyed_request["keys"] = json!([native_key(1)]);
    assert_eq!(
        scalar.cell_get_with_request(keyed_request),
        Err(INVALID_ARGUMENT)
    );

    let map = map_set_snapshot(false);
    assert_eq!(map.lookup("flags", json!("1"))["value"], true);
    assert_eq!(
        map.cell_get_with_request(json!({
            "abiVersion":1,
            "planSha256":artifacts::digest(&map.plan),
            "stateSha256":artifacts::digest(&map.state),
            "name":"flags",
            "keys":[]
        })),
        Err(INVALID_ARGUMENT)
    );
}

#[test]
#[ignore = "requires fresh ByteAlignedUInt128Cell and TypedRecordCell outputs in their artifact directories"]
fn source_emitted_cell_get_reads_u128_and_checked_record() -> anyhow::Result<()> {
    let _guard = one_page_test_at_a_time();
    let u128_directory =
        std::path::PathBuf::from(std::env::var("NOCTIUM_BYTE_ALIGNED_UINT128_CELL_DIR")?);
    let u128_plan_bytes =
        std::fs::read(u128_directory.join("ByteAlignedUInt128Cell.update.impact.json"))?;
    let u128_plan: Plan = serde_json::from_slice(&u128_plan_bytes)?;
    let u128_state = create_state(
        &u128_plan,
        &BTreeMap::from([
            ("totalSupply".into(), json!(u128::MAX.to_string())),
            ("ordinary".into(), json!("9")),
        ]),
    )?;
    let u128_snapshot = Snapshot::from_plan_bytes(u128_plan_bytes, u128_state);
    assert_eq!(
        u128_snapshot.cell_get("totalSupply"),
        json!({
            "abiVersion":1,
            "kind":"cell",
            "value":"340282366920938463463374607431768211455"
        })
    );

    let record_directory =
        std::path::PathBuf::from(std::env::var("NOCTIUM_TYPED_RECORD_CELL_DIR")?);
    let record_plan_bytes =
        std::fs::read(record_directory.join("TypedRecordCell.inspectMemo.impact.json"))?;
    let record_plan: Plan = serde_json::from_slice(&record_plan_bytes)?;
    let record_state = create_state(
        &record_plan,
        &BTreeMap::from([("memo".into(), json!({"active":true,"amount":"513"}))]),
    )?;
    let record_snapshot = Snapshot::from_plan_bytes(record_plan_bytes, record_state);
    assert_eq!(
        record_snapshot.cell_get("memo"),
        json!({
            "abiVersion":1,
            "kind":"cell",
            "value":{"active":true,"amount":"513"}
        })
    );
    Ok(())
}

#[test]
#[ignore = "requires pinned Compact observations in NOCTIUM_MAP_ISEMPTY_COMPACT"]
fn host_map_is_empty_matches_compact_after_updates() -> anyhow::Result<()> {
    let _guard = one_page_test_at_a_time();
    let compact_path = std::path::PathBuf::from(
        std::env::var_os("NOCTIUM_MAP_ISEMPTY_COMPACT")
            .expect("pinned Compact observations in NOCTIUM_MAP_ISEMPTY_COMPACT"),
    );
    let compact: Value = serde_json::from_slice(&std::fs::read(compact_path)?)?;
    assert_eq!(compact["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(compact["runtime"], "0.23.0");

    let plan_bytes = serde_json::to_vec(&native_collection_page_plan())?;
    let key = field_value(Fr::from(2u64));
    let empty = HashMap::new();
    let inserted = empty.insert(
        key.clone(),
        StateValue::Cell(Sp::new(AlignedValue::from(true))),
    );
    let overwritten = inserted.insert(
        key.clone(),
        StateValue::Cell(Sp::new(AlignedValue::from(false))),
    );
    let removed = overwritten.remove(&key);

    let snapshots = [
        ("empty", empty),
        ("insert", inserted),
        ("overwrite", overwritten),
        ("remove", removed),
    ]
    .map(|(stage, flags)| {
        (
            stage,
            native_collection_page_snapshot_with_flags(&plan_bytes, flags, &[], &[]),
        )
    });
    let observations = compact["observations"]
        .as_array()
        .expect("Compact observations array");
    assert_eq!(observations.len(), snapshots.len());
    for ((stage, snapshot), observation) in snapshots.iter().zip(observations) {
        assert_eq!(observation["stage"], *stage);
        let native_size = snapshot.size_at("flags", Vec::new());
        let size = native_size["size"]
            .as_str()
            .expect("native size must be a canonical UInt64 decimal string");
        assert_eq!(
            native_size,
            json!({
                "abiVersion":1,
                "kind":"collectionSize",
                "collection":"map",
                "size":size
            }),
            "{stage} exact native size JSON"
        );
        let parsed_size: u64 = size.parse()?;
        assert_eq!(parsed_size.to_string(), size, "{stage} canonical UInt64");
        let is_empty = parsed_size == 0;
        assert_eq!(observation["size"].as_str(), Some(size), "{stage} size");
        assert_eq!(
            observation["isEmpty"].as_bool(),
            Some(is_empty),
            "{stage} Map.isEmpty"
        );
    }

    assert_eq!(
        snapshots[2].1.lookup("flags", json!("2")),
        json!({
            "abiVersion":1,
            "kind":"mapLookup",
            "found":true,
            "value":false
        }),
        "overwrite retains key 2 with its false value"
    );

    let mut malformed = native_collection_page_snapshot(&plan_bytes, &[], &[], &[]);
    malformed.state.truncate(8);
    let plan_sha256 = artifacts::digest(&plan_bytes);
    let malformed_state_sha256 = artifacts::digest(&malformed.state);
    assert_eq!(
        malformed.size_with_digests("flags", Vec::new(), &plan_sha256, &malformed_state_sha256,),
        Err(INVALID_ARGUMENT),
        "truncated tagged state with its matching digest must be rejected"
    );
    Ok(())
}

#[test]
#[ignore = "requires a fresh AndroidCollectionPages.inspect plan"]
fn android_collection_snapshot_transitions() -> anyhow::Result<()> {
    let _guard = one_page_test_at_a_time();
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let fixture = root.join("sdk/android/tests");
    let manifest: Value = serde_json::from_slice(&std::fs::read(
        fixture.join("collection-pages-fixture.json"),
    )?)?;
    let plan = std::fs::read(std::env::var("NOCTIUM_ANDROID_COLLECTION_PLAN")?)?;
    assert_eq!(artifacts::digest(&plan), manifest["plan"]["sha256"]);
    assert_eq!(
        serde_json::from_slice::<Value>(&plan)?["state"],
        native_collection_page_plan()["state"]
    );

    let key = |n: u64| field_value(Fr::from(n));
    let flag = |b: bool| StateValue::Cell(Sp::new(AlignedValue::from(b)));
    let flags = HashMap::new()
        .insert(key(2), flag(true))
        .insert(key(1), flag(true));
    let before = native_collection_page_snapshot_with_flags(&plan, flags.clone(), &[], &[]);
    let after = native_collection_page_snapshot_with_flags(
        &plan,
        flags.insert(key(2), flag(false)),
        &[],
        &[],
    );
    let export =
        std::env::var_os("NOCTIUM_ANDROID_COLLECTION_EXPORT").map(std::path::PathBuf::from);
    if let Some(directory) = &export {
        std::fs::create_dir(directory)?;
    }
    for (name, snapshot, value) in [("before", before, true), ("after", after, false)] {
        assert_eq!(
            snapshot.page("flags", 0, 2),
            json!({"abiVersion":1, "kind":"map", "nextOffset":null,
                "entries":[{"key":"1","value":true},{"key":"2","value":value}]})
        );
        let file = format!("flags-{name}-overwrite.state");
        if let Some(directory) = &export {
            std::fs::write(directory.join(file), snapshot.state)?;
        } else {
            assert_eq!(std::fs::read(fixture.join(file))?, snapshot.state);
        }
    }

    // Build all Set transitions with native Ledger operations. Inserting an
    // existing member must reproduce the entire tagged snapshot byte for byte.
    let retained = root.join("tests/fixtures/native-collection-pages");
    let empty = native_collection_page_snapshot(&plan, &[], &[], &[]);
    assert_eq!(empty.state, std::fs::read(retained.join("empty.state"))?);
    let flags = HashMap::new()
        .insert(key(10), flag(true))
        .insert(key(2), flag(false))
        .insert(key(1), flag(true));
    let snapshot = |members| {
        native_collection_page_snapshot_with_maps(&plan, flags.clone(), members, &[11, 22, 33])
    };
    let member = |n: u8| AlignedValue::from([n; 32]);
    let initial = HashMap::new()
        .insert(member(9), StateValue::Null)
        .insert(member(1), StateValue::Null);
    let inserted = initial.insert(member(4), StateValue::Null);
    let duplicate = inserted.insert(member(4), StateValue::Null);
    let removed = duplicate.remove(&member(4));
    let populated = snapshot(inserted);
    assert_eq!(
        populated.state,
        std::fs::read(retained.join("populated.state"))?
    );
    assert_eq!(populated.state, snapshot(duplicate).state);
    let removed = snapshot(removed);
    assert_eq!(
        removed.state,
        std::fs::read(retained.join("removed.state"))?
    );
    for (state, present) in [(&empty, false), (&populated, true), (&removed, false)] {
        assert_eq!(
            state.member("members", bytes32_member_key(4)),
            json!({"abiVersion":1,"kind":"setMember","member":present})
        );
    }
    Ok(())
}

#[test]
fn retained_collection_snapshot_pages_match_c_abi() -> anyhow::Result<()> {
    let _guard = one_page_test_at_a_time();
    let fixture_directory = match std::env::var_os("NOCTIUM_COLLECTION_FIXTURE_EXPORT") {
        Some(directory) => {
            let directory = std::path::PathBuf::from(directory);
            assert!(
                directory.is_absolute(),
                "NOCTIUM_COLLECTION_FIXTURE_EXPORT must be an absolute path"
            );
            write_native_collection_page_fixtures(&directory)?;
            directory
        }
        None => std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../tests/fixtures/native-collection-pages"),
    };

    let manifest: Value =
        serde_json::from_slice(&std::fs::read(fixture_directory.join("manifest.json"))?)?;
    assert_eq!(manifest["schemaVersion"], 1);
    assert_eq!(manifest["snapshots"].as_object().unwrap().len(), 3);
    let (plan_bytes, plan_sha256) =
        read_pinned_fixture(&fixture_directory, &manifest["plan"], "plan.impact.json")?;
    let plan_json: Value = serde_json::from_slice(&plan_bytes)?;
    assert_eq!(plan_json["state"], native_collection_page_plan()["state"]);

    let mut snapshots = BTreeMap::new();
    let mut state_sha256 = BTreeMap::new();
    for (name, file) in [
        ("empty", "empty.state"),
        ("populated", "populated.state"),
        ("removed", "removed.state"),
    ] {
        let (state, digest) =
            read_pinned_fixture(&fixture_directory, &manifest["snapshots"][name], file)?;
        snapshots.insert(
            name.to_owned(),
            Snapshot {
                plan: plan_bytes.clone(),
                state,
            },
        );
        state_sha256.insert(name.to_owned(), digest);
    }

    let cases = manifest["cases"].as_array().expect("manifest cases array");
    assert_eq!(cases.len(), 10);
    for case in cases {
        let snapshot_name = case["snapshot"].as_str().expect("case snapshot name");
        let name = case["name"].as_str().expect("case collection name");
        let offset = case["offset"].as_u64().expect("case offset") as usize;
        let limit = case["limit"].as_u64().expect("case limit") as usize;
        let snapshot = snapshots
            .get(snapshot_name)
            .unwrap_or_else(|| panic!("unknown snapshot in case: {snapshot_name}"));
        let state_digest = &state_sha256[snapshot_name];
        assert_eq!(
            snapshot
                .page_at_with_digests(name, Vec::new(), offset, limit, &plan_sha256, state_digest,)
                .unwrap(),
            case["expected"],
            "{snapshot_name}.{name} page at offset {offset}"
        );
    }

    let populated = &snapshots["populated"];
    let removed = &snapshots["removed"];
    for (name, offset) in [("flags", 0), ("flags", 2), ("values", 0), ("values", 2)] {
        assert_eq!(
            removed
                .page_at_with_digests(
                    name,
                    Vec::new(),
                    offset,
                    2,
                    &plan_sha256,
                    &state_sha256["removed"],
                )
                .unwrap(),
            populated
                .page_at_with_digests(
                    name,
                    Vec::new(),
                    offset,
                    2,
                    &plan_sha256,
                    &state_sha256["populated"],
                )
                .unwrap(),
            "removed snapshot changed {name} at offset {offset}"
        );
    }

    let empty = &snapshots["empty"];
    assert_eq!(
        empty.page_at_with_digests(
            "flags",
            Vec::new(),
            0,
            2,
            &tamper_digest(&plan_sha256),
            &state_sha256["empty"],
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        empty.page_at_with_digests(
            "flags",
            Vec::new(),
            0,
            2,
            &plan_sha256,
            &tamper_digest(&state_sha256["empty"]),
        ),
        Err(INVALID_ARGUMENT)
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh FixedByteCollectionKeys artifacts and pinned Compact output"]
fn bytes33_map_pages_match_compact_after_overwrite() -> anyhow::Result<()> {
    let _guard = one_page_test_at_a_time();
    let artifact_directory =
        std::path::PathBuf::from(std::env::var("NOCTIUM_FIXED_BYTE_KEYS_DIR")?);
    let compact_path = std::path::PathBuf::from(std::env::var("NOCTIUM_BYTES33_PAGE_COMPACT")?);
    let plan_path = artifact_directory.join("FixedByteGenericCollectionKeys.putWide.impact.json");
    let plan_bytes = std::fs::read(&plan_path)?;
    let put_plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let put_circuit = load_circuit(std::fs::File::open(
        artifact_directory.join("FixedByteGenericCollectionKeys.putWide.zkir"),
    )?)?;
    let compact: Value = serde_json::from_slice(&std::fs::read(compact_path)?)?;
    assert_eq!(compact["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(compact["runtime"], "0.23.0");

    let wide_slots: Vec<_> = put_plan
        .state
        .iter()
        .enumerate()
        .filter(|(_, declaration)| {
            declaration.kind.get("map") == Some(&json!(["Bytes<33>", "Native"]))
        })
        .map(|(index, _)| index)
        .collect();
    assert_eq!(wide_slots.len(), 1, "putWide must target one Bytes<33> map");
    let wide_slot = wide_slots[0];
    let wide_state_name = &put_plan.state[wide_slot].name;

    let empty_config = put_plan
        .state
        .iter()
        .map(|declaration| (declaration.name.clone(), json!([])))
        .collect();
    let mut state = create_state(&put_plan, &empty_config)?;
    let prefix: Vec<u8> = (1..=32).collect();
    for (suffix, value) in [(128u8, 80u8), (1, 10), (255, 255), (1, 11)] {
        let key: Vec<u8> = prefix
            .iter()
            .copied()
            .chain(std::iter::once(suffix))
            .collect();
        let mut inputs: BTreeMap<String, Value> = key
            .iter()
            .enumerate()
            .map(|(index, byte)| (format!("key.{index}"), json!(byte.to_string())))
            .collect();
        inputs.insert("enabled".into(), json!(true));
        inputs.insert("next".into(), json!(value.to_string()));

        let execution = prepare(
            &put_plan,
            &inputs,
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        assert_eq!(
            check(&execution, &put_circuit)?,
            execution.activity_schedule
        );
        state = execution.after.state;
    }

    let snapshot = Snapshot::from_plan_bytes(plan_bytes, state);
    let first_page = snapshot.page(wide_state_name, 0, 2);
    assert_eq!(first_page["kind"], "map");
    assert_eq!(first_page["entries"].as_array().unwrap().len(), 2);
    assert_eq!(first_page["nextOffset"], 2);
    let next_offset = first_page["nextOffset"].as_u64().unwrap() as usize;
    let second_page = snapshot.page(wide_state_name, next_offset, 2);
    assert_eq!(second_page["entries"].as_array().unwrap().len(), 1);
    assert_eq!(second_page["nextOffset"], Value::Null);
    let empty_page = snapshot.page(wide_state_name, 3, 2);
    assert_eq!(empty_page["entries"], json!([]));
    assert_eq!(empty_page["nextOffset"], Value::Null);

    let native_entries: Vec<Value> = [&first_page, &second_page]
        .into_iter()
        .flat_map(|page| page["entries"].as_array().unwrap().iter())
        .map(|entry| {
            assert_eq!(entry["key"]["kind"], "bytes");
            let key = entry["key"]["values"]
                .as_array()
                .expect("native Bytes key values");
            assert_eq!(key.len(), 33, "native page key must retain all 33 bytes");
            json!({"key": key, "value": entry["value"]})
        })
        .collect();
    assert_eq!(json!(native_entries), compact["bytes33PageEntries"]);

    let state_digest = artifacts::digest(&snapshot.state);
    assert_eq!(
        snapshot.status(wide_state_name, 0, 2, &"0".repeat(64)),
        INVALID_ARGUMENT,
        "reject a mismatched snapshot digest"
    );
    assert_eq!(
        snapshot.lookup_status_at(
            wide_state_name,
            Vec::new(),
            Some(json!({"kind":"bytes","values":vec![1u8;32]})),
            &state_digest,
        ),
        INVALID_ARGUMENT,
        "reject a 32-byte key for the Bytes<33> map"
    );
    Ok(())
}

#[test]
#[ignore = "requires freshly emitted EnumState in NOCTIUM_LANGUAGE_DIR"]
fn enum_getters_read_one_byte_and_reject_an_unknown_stored_ordinal() {
    let _guard = one_page_test_at_a_time();
    let directory =
        std::path::PathBuf::from(std::env::var("NOCTIUM_LANGUAGE_DIR").unwrap()).join("EnumState");
    let bytes = std::fs::read(directory.join("EnumState.Workflow.store.impact.json")).unwrap();
    let plan: Plan = serde_json::from_slice(&bytes).unwrap();
    let initial = noctium_runtime::constructor::deployment_state(
        &plan,
        &BTreeMap::from([("initial".into(), json!("0"))]),
    )
    .unwrap();
    let execution = prepare(
        &plan,
        &BTreeMap::from([("p".into(), json!("2")), ("q".into(), json!("0"))]),
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        Default::default(),
    )
    .unwrap();
    let circuit =
        load_circuit(std::fs::File::open(directory.join("EnumState.Workflow.store.zkir")).unwrap())
            .unwrap();
    check(&execution, &circuit).unwrap();
    let state = execution.after.state;
    let snapshot = Snapshot::from_plan_bytes(bytes.clone(), state.clone());
    assert_eq!(snapshot.cell_get("phase")["value"], "2");
    assert_eq!(snapshot.lookup("phases", json!("2"))["value"], "2");
    assert_eq!(snapshot.member("seen", json!("2"))["member"], true);
    let StateValue::Array(root) = state.get_ref() else {
        panic!()
    };
    let bad = StateValue::Cell(Sp::new(AlignedValue::from(3u8)));
    let invalid = Snapshot::from_plan_bytes(
        bytes,
        ChargedState::new(StateValue::Array(root.insert(0, bad).unwrap())),
    );
    assert_eq!(invalid.cell_get_with_request(json!({
        "abiVersion":1,"planSha256":artifacts::digest(&invalid.plan),"stateSha256":artifacts::digest(&invalid.state),
        "name":"phase","keys":[]
    })),Err(INVALID_ARGUMENT));
}
