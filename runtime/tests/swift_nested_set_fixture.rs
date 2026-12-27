use noctium_runtime::{
    artifacts,
    collection_ffi::noctium_ledger_collection_page,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
};
use serde_json::{Value, json};

fn page(plan: &[u8], state: &[u8], path: Value, offset: usize) -> Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": artifacts::digest(state),
        "name": "nestedMembers",
        "keys": [path],
        "offset": offset,
        "limit": 1,
    }))
    .unwrap();
    let mut token = 0;
    let status = unsafe {
        noctium_ledger_collection_page(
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
        assert_eq!(token, 0, "rejected page must not return partial output");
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

fn parent(suffix: u8) -> Value {
    let mut bytes = [7u8; 32];
    bytes[31] = suffix;
    json!({"type":"Bytes<32>","value":{"kind":"bytes","values":bytes}})
}

fn member(value: u8) -> Value {
    json!({"kind":"bytes","values":vec![value; 32]})
}

#[test]
fn swift_nested_set_snapshots_replay_exact_native_pages() {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../sdk/swift/Tests/NoctiumTests/Fixtures/NestedSet");
    let read = |name: &str| std::fs::read(directory.join(name)).unwrap();
    let plan = read("plan.impact.json");
    let empty = read("empty.state");
    let inserted = read("inserted.state");
    let removed = read("removed.state");

    let empty_page = json!({"abiVersion":1,"kind":"set","entries":[],"nextOffset":null});
    assert_eq!(page(&plan, &empty, parent(1), 0), Ok(empty_page.clone()));
    assert_eq!(page(&plan, &empty, parent(2), 0), Ok(empty_page));
    for (state, suffix, entries) in [
        (&inserted, 1, vec![1, 4, 9]),
        (&inserted, 2, vec![2, 5]),
        (&removed, 1, vec![1, 9]),
        (&removed, 2, vec![2, 5]),
    ] {
        for (offset, value) in entries.iter().enumerate() {
            let next = (offset + 1 < entries.len()).then(|| offset + 1);
            assert_eq!(
                page(&plan, state, parent(suffix), offset),
                Ok(json!({
                    "abiVersion":1,
                    "kind":"set",
                    "entries":[member(*value)],
                    "nextOffset":next,
                }))
            );
        }
    }
    assert_eq!(page(&plan, &empty, parent(3), 0), Err(INVALID_ARGUMENT));
    assert_eq!(
        page(&plan, &empty, json!({"type":"Native","value":"7"}), 0),
        Err(INVALID_ARGUMENT)
    );
}
