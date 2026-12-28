use std::sync::{Mutex, MutexGuard, PoisonError};

fn reserve_snapshot_work() -> MutexGuard<'static, ()> {
    static SNAPSHOT_WORK: Mutex<()> = Mutex::new(());
    SNAPSHOT_WORK.lock().unwrap_or_else(PoisonError::into_inner)
}

mod bytes33_snapshot_point_lookup_abi {
    use anyhow::Result;
    use noctium_runtime::{
        artifacts,
        collection_ffi::noctium_ledger_map_lookup,
        native_ffi::{
            INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
            noctium_native_result_length,
        },
    };
    use serde_json::{Value, json};
    use std::{fs, path::Path};

    const FIXTURES: &str = "tests/fixtures/snapshots/Bytes33Map";
    const ROOT_NAME: &str = "nlm_16288565938969572259_state_0";

    fn key(suffix: u8) -> Vec<u8> {
        let mut value: Vec<u8> = (1..=32).collect();
        value.push(suffix);
        value
    }

    fn lookup(
        plan: &[u8],
        state: &[u8],
        key_bytes: &[u8],
        state_digest: &str,
    ) -> std::result::Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(plan),
            "stateSha256": state_digest,
            "name": ROOT_NAME,
            "keys": [],
            "key": {"kind": "bytes", "values": key_bytes},
        }))
        .unwrap();
        let mut token = u64::MAX;
        let status = unsafe {
            noctium_ledger_map_lookup(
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
            assert_eq!(token, 0, "rejected lookup did not clear its seeded token");
            return Err(status);
        }
        assert_ne!(token, 0, "successful lookup returned no result token");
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

    #[test]
    fn bytes33_point_lookup_preserves_overwrite_and_final_octet() -> Result<()> {
        let _guard = super::reserve_snapshot_work();
        let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURES);
        let plan = fs::read(directory.join("plan.impact.json"))?;
        let state = fs::read(directory.join("populated.state"))?;
        let before = state.clone();
        let oracle: Value = serde_json::from_slice(&fs::read(directory.join("compact.json"))?)?;
        assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
        assert_eq!(oracle["runtime"], "0.23.0");
        let entries = oracle["bytes33PageEntries"].as_array().unwrap();
        assert_eq!(entries.len(), 3);
        let digest = artifacts::digest(&state);

        for (index, suffix, value) in [(0, 1, "11"), (1, 128, "80"), (2, 255, "255")] {
            assert_eq!(entries[index]["key"], json!(key(suffix)));
            assert_eq!(entries[index]["value"], value);
            assert_eq!(
                lookup(&plan, &state, &key(suffix), &digest),
                Ok(json!({
                    "abiVersion": 1,
                    "kind": "mapLookup",
                    "found": true,
                    "value": value,
                })),
                "suffix {suffix:#x}"
            );
            assert_eq!(state, before, "lookup changed tagged state bytes");
        }

        assert_eq!(
            lookup(&plan, &state, &key(254), &digest),
            Ok(json!({"abiVersion":1,"kind":"mapLookup","found":false,"value":null}))
        );
        assert_eq!(state, before, "absent lookup changed tagged state bytes");
        assert_eq!(
            lookup(&plan, &state, &key(1)[..32], &digest),
            Err(INVALID_ARGUMENT)
        );
        assert_eq!(
            lookup(&plan, &state, &key(1), &"0".repeat(64)),
            Err(INVALID_ARGUMENT)
        );
        assert_eq!(state, before, "invalid lookup changed tagged state bytes");
        Ok(())
    }
}

mod deep_opaque_bytes_list_snapshot_size_abi {
    use anyhow::Result;
    use noctium_runtime::{
        artifacts,
        collection_ffi::noctium_ledger_collection_size,
        native_ffi::{
            INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
            noctium_native_result_length,
        },
    };
    use serde_json::{Value, json};
    use std::{fs, path::Path};

    const FIXTURES: &str = "tests/fixtures/snapshots/DeepOpaqueBytesList";

    fn key(byte: u8, width: usize) -> Value {
        json!({"type":"Bytes<32>","value":{"kind":"bytes","values":vec![byte; width]}})
    }

    fn size(
        plan: &[u8],
        state: &[u8],
        keys: Vec<Value>,
        state_digest: &str,
    ) -> std::result::Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(plan),
            "stateSha256": state_digest,
            "name": "payloads",
            "keys": keys,
        }))
        .unwrap();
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
        if status != OK {
            assert_eq!(token, 0, "rejected size read did not clear its token");
            return Err(status);
        }
        assert_ne!(token, 0, "successful size read returned no handle");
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

    #[test]
    fn selected_opaque_bytes_list_size_counts_present_empty_item() -> Result<()> {
        let _guard = super::reserve_snapshot_work();
        let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURES);
        let plan = fs::read(directory.join("plan.impact.json"))?;
        let oracle: Value = serde_json::from_slice(&fs::read(directory.join("compact.json"))?)?;
        assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
        assert_eq!(oracle["runtime"], "0.23.0");

        for (stage, file, selected_count) in [
            ("afterBinaryPush", "afterBinaryPush.state", "2"),
            ("afterFinalPop", "afterFinalPop.state", "0"),
        ] {
            let state = fs::read(directory.join(file))?;
            let before = state.clone();
            let digest = artifacts::digest(&state);
            assert_eq!(
                oracle[stage]["selected"]["items"]
                    .as_array()
                    .unwrap()
                    .len()
                    .to_string(),
                selected_count
            );
            if stage == "afterBinaryPush" {
                assert_eq!(oracle[stage]["selected"]["items"], json!([[0, 255], []]));
            }
            assert_eq!(oracle[stage]["sibling"]["items"], json!([[128, 0, 254]]));
            let mut selected_is_empty = None;
            for (group, count) in [(0x62, selected_count), (0x63, "1")] {
                let observed = size(&plan, &state, vec![key(0x61, 32), key(group, 32)], &digest);
                assert_eq!(
                    observed,
                    Ok(json!({
                        "abiVersion": 1,
                        "kind": "collectionSize",
                        "collection": "list",
                        "size": count,
                    })),
                    "{stage}: group {group:#x}"
                );
                if group == 0x62 {
                    selected_is_empty = Some(observed.unwrap()["size"] == "0");
                }
                assert_eq!(state, before, "{stage}: read changed tagged state bytes");
            }
            assert_eq!(selected_is_empty, Some(stage == "afterFinalPop"));

            let stale_digest = "0".repeat(64);
            for (keys, supplied_digest) in [
                (vec![key(0x64, 32), key(0x62, 32)], digest.as_str()),
                (vec![key(0x61, 32), key(0x65, 32)], digest.as_str()),
                (vec![key(0x61, 32), key(0x62, 31)], digest.as_str()),
                (vec![key(0x61, 32), key(0x62, 32)], stale_digest.as_str()),
            ] {
                assert_eq!(
                    size(&plan, &state, keys, supplied_digest),
                    Err(INVALID_ARGUMENT)
                );
                assert_eq!(
                    state, before,
                    "{stage}: invalid read changed tagged state bytes"
                );
            }
        }
        Ok(())
    }
}

mod generic_record_snapshot_lookup_abi {
    use anyhow::Result;
    use noctium_runtime::{
        artifacts,
        collection_ffi::noctium_ledger_map_lookup,
        native_ffi::{
            INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
            noctium_native_result_length,
        },
    };
    use serde_json::{Value, json};
    use std::{fs, path::Path};

    fn lookup(
        plan: &[u8],
        state: &[u8],
        key: &str,
        digest: &str,
    ) -> std::result::Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion":1,
            "planSha256":artifacts::digest(plan),
            "stateSha256":digest,
            "name":"nlm_512935148750951597_state_0",
            "keys":[],
            "key":key,
        }))
        .unwrap();
        let mut token = u64::MAX;
        let status = unsafe {
            noctium_ledger_map_lookup(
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
            assert_eq!(token, 0, "rejected lookup did not clear its seeded token");
            return Err(status);
        }
        assert_ne!(token, 0, "successful lookup returned no result token");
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

    #[test]
    fn generic_receipt_point_lookup_validates_selected_record() -> Result<()> {
        let _guard = super::reserve_snapshot_work();
        let directory =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/snapshots/GenericRecordMap");
        let plan = fs::read(directory.join("plan.impact.json"))?;
        let populated = fs::read(directory.join("populated.state"))?;
        let malformed = fs::read(directory.join("malformed.state"))?;
        let original_populated = populated.clone();
        let original_malformed = malformed.clone();
        let oracle: Value = serde_json::from_slice(&fs::read(directory.join("compact.json"))?)?;
        assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
        assert_eq!(oracle["runtime"], "0.23.0");
        assert_eq!(
            oracle["entries"],
            json!([
                {"key":"11","value":{"amount":"101","active":true}},
                {"key":"12","value":{"amount":"303","active":true}},
            ])
        );

        let digest = artifacts::digest(&populated);
        let response = |found: bool, value: Value| json!({"abiVersion":1,"kind":"mapLookup","found":found,"value":value});
        for (key, expected) in [
            ("11", response(true, json!({"amount":"101","active":true}))),
            ("12", response(true, json!({"amount":"303","active":true}))),
            ("13", response(false, Value::Null)),
        ] {
            assert_eq!(lookup(&plan, &populated, key, &digest), Ok(expected));
            assert_eq!(
                populated, original_populated,
                "C lookup changed tagged state"
            );
        }

        let malformed_digest = artifacts::digest(&malformed);
        assert_eq!(
            lookup(&plan, &malformed, "11", &malformed_digest),
            Err(INVALID_ARGUMENT),
            "Receipt without active must reject with its authentic digest"
        );
        assert_eq!(
            malformed, original_malformed,
            "invalid lookup changed malformed state"
        );
        assert_eq!(
            lookup(&plan, &populated, "11", &"0".repeat(64)),
            Err(INVALID_ARGUMENT),
            "stale trusted digest must reject"
        );
        assert_eq!(
            populated, original_populated,
            "invalid lookup changed populated state"
        );
        Ok(())
    }
}

mod memo_set_snapshot_membership_abi {
    use anyhow::Result;
    use noctium_runtime::{
        artifacts,
        collection_ffi::noctium_ledger_set_member,
        native_ffi::{
            INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
            noctium_native_result_length,
        },
    };
    use serde_json::{Value, json};
    use std::{fs, path::Path};

    const FIXTURES: &str = "tests/fixtures/snapshots/RecordSet";

    fn member(plan: &[u8], state: &[u8], key: Value, state_digest: &str) -> Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(plan),
            "stateSha256": state_digest,
            "name": "memoSet",
            "keys": [],
            "key": key,
        }))
        .unwrap();
        let mut token = u64::MAX;
        let status = unsafe {
            noctium_ledger_set_member(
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
            assert_eq!(token, 0, "failed query must clear the seeded result token");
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
    }

    #[test]
    fn memo_membership_distinguishes_removed_record_and_retained_fields() -> Result<()> {
        let _guard = super::reserve_snapshot_work();
        assert_eq!(INVALID_ARGUMENT, 1);
        let fixtures = Path::new(FIXTURES);
        let plan = fs::read(fixtures.join("plan.impact.json"))?;
        let empty = fs::read(fixtures.join("empty.state"))?;
        let populated = fs::read(fixtures.join("populated.state"))?;
        let removed = fs::read(fixtures.join("removed.state"))?;
        let original = [&plan, &empty, &populated, &removed].map(|bytes| bytes.clone());
        let keys = [
            json!({"active": false, "amount": "513"}),
            json!({"active": true, "amount": "513"}),
            json!({"active": true, "amount": "514"}),
            json!({"active": false, "amount": "514"}),
        ];
        for (state, expected) in [
            (&empty, [false, false, false, false]),
            (&populated, [true, true, true, false]),
            (&removed, [false, true, true, false]),
        ] {
            let digest = artifacts::digest(state);
            for (key, present) in keys.iter().zip(expected) {
                assert_eq!(
                    member(&plan, state, key.clone(), &digest),
                    Ok(json!({"abiVersion": 1, "kind": "setMember", "member": present}))
                );
            }
        }

        let populated_digest = artifacts::digest(&populated);
        assert_eq!(
            member(
                &plan,
                &populated,
                json!({"active": true, "amount": "65536"}),
                &populated_digest,
            ),
            Err(INVALID_ARGUMENT)
        );
        assert_eq!(
            member(&plan, &populated, keys[0].clone(), &"0".repeat(64)),
            Err(INVALID_ARGUMENT)
        );
        for (actual, before) in [&plan, &empty, &populated, &removed]
            .into_iter()
            .zip(original)
        {
            assert_eq!(
                *actual, before,
                "fixture bytes changed during membership query"
            );
        }
        Ok(())
    }
}

mod nested_field_bool_map_lookup_abi {
    use anyhow::Result;
    use noctium_runtime::{
        artifacts,
        collection_ffi::noctium_ledger_map_lookup,
        native_ffi::{
            INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
            noctium_native_result_length,
        },
    };
    use serde_json::{Value, json};
    use std::{fs, path::Path};

    fn owner(byte: u8) -> Value {
        json!({"type":"Bytes<32>","value":{"kind":"bytes","values":vec![byte;32]}})
    }

    fn lookup(
        plan: &[u8],
        state: &[u8],
        parent: u8,
        key: Value,
        state_digest: &str,
    ) -> std::result::Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(plan),
            "stateSha256": state_digest,
            "name": "nestedFlags",
            "keys": [owner(parent)],
            "key": key,
        }))
        .unwrap();
        let mut token = u64::MAX;
        let status = unsafe {
            noctium_ledger_map_lookup(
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
            assert_eq!(token, 0, "failed lookup must clear the seeded result token");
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
    }

    #[test]
    fn adjacent_field_keys_preserve_false_and_absence_in_c_lookup() -> Result<()> {
        let _guard = super::reserve_snapshot_work();
        let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/snapshots/NestedFieldBoolMap");
        let plan = fs::read(fixture.join("plan.impact.json"))?;
        let state = fs::read(fixture.join("populated.state"))?;
        let original_state = state.clone();
        let oracle: Value = serde_json::from_slice(&fs::read(fixture.join("compact.json"))?)?;
        assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
        assert_eq!(oracle["runtime"], "0.23.0");
        assert_eq!(
            oracle["selected"],
            json!([
                {"key":"10","value":true},
                {"key":"18446744073709551617","value":true},
                {"key":"18446744073709551618","value":false},
            ])
        );
        assert_eq!(
            oracle["sibling"],
            json!([
                {"key":"4","value":true}, {"key":"8","value":false},
            ])
        );
        let digest = artifacts::digest(&state);
        let response = |found: bool, value: Value| json!({"abiVersion":1,"kind":"mapLookup","found":found,"value":value});
        for (parent, key, expected) in [
            (7, "18446744073709551617", response(true, json!(true))),
            (7, "18446744073709551618", response(true, json!(false))),
            (7, "18446744073709551619", response(false, Value::Null)),
            (9, "8", response(true, json!(false))),
        ] {
            assert_eq!(
                lookup(&plan, &state, parent, json!(key), &digest),
                Ok(expected)
            );
        }
        assert_eq!(
            lookup(&plan, &state, 8, json!("8"), &digest),
            Err(INVALID_ARGUMENT)
        );
        assert_eq!(
            lookup(&plan, &state, 7, json!(8), &digest),
            Err(INVALID_ARGUMENT)
        );
        assert_eq!(
            lookup(
                &plan,
                &state,
                7,
                json!("18446744073709551617"),
                &"0".repeat(64)
            ),
            Err(INVALID_ARGUMENT)
        );
        assert_eq!(state, original_state, "C lookup changed tagged state bytes");
        Ok(())
    }
}

mod nested_set_snapshot_size_abi {
    use anyhow::Result;
    use noctium_runtime::{
        artifacts,
        collection_ffi::noctium_ledger_collection_size,
        native_ffi::{
            INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
            noctium_native_result_length,
        },
    };
    use serde_json::{Value, json};
    use std::{fs, path::Path};

    const FIXTURES: &str = "tests/fixtures/snapshots/NestedSet";

    fn owner(suffix: u8) -> Value {
        let mut bytes = vec![7u8; 32];
        bytes[31] = suffix;
        json!({"type":"Bytes<32>","value":{"kind":"bytes","values":bytes}})
    }

    fn size(
        plan: &[u8],
        state: &[u8],
        key: Value,
        digest: &str,
    ) -> std::result::Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion":1,
            "planSha256":artifacts::digest(plan),
            "stateSha256":digest,
            "name":"nestedMembers",
            "keys":[key],
        }))
        .unwrap();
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
        if status != OK {
            assert_eq!(
                token, 0,
                "rejected size read did not clear its seeded token"
            );
            return Err(status);
        }
        assert_ne!(token, 0, "successful size read returned no result token");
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

    #[test]
    fn selected_nested_set_sizes_match_compact_across_removal() -> Result<()> {
        let _guard = super::reserve_snapshot_work();
        let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURES);
        let plan = fs::read(directory.join("plan.impact.json"))?;
        for (stage, file, counts) in [
            ("empty", "empty.state", ["0", "0"]),
            ("inserted", "inserted.state", ["3", "2"]),
            ("removed", "removed.state", ["2", "2"]),
        ] {
            let state = fs::read(directory.join(file))?;
            let before = state.clone();
            let digest = artifacts::digest(&state);
            for (suffix, count) in [(1, counts[0]), (2, counts[1])] {
                assert_eq!(
                    size(&plan, &state, owner(suffix), &digest),
                    Ok(json!({
                        "abiVersion":1,
                        "kind":"collectionSize",
                        "collection":"set",
                        "size":count,
                    })),
                    "{stage}: owner {suffix}"
                );
                assert_eq!(state, before, "{stage}: size read changed tagged state");
            }
            if stage == "removed" {
                let stale_digest = "0".repeat(64);
                for (key, supplied_digest) in [
                    (owner(3), digest.as_str()),
                    (json!({"type":"Native","value":"1"}), digest.as_str()),
                    (owner(1), stale_digest.as_str()),
                ] {
                    assert_eq!(
                        size(&plan, &state, key, supplied_digest),
                        Err(INVALID_ARGUMENT)
                    );
                    assert_eq!(state, before, "invalid probe changed tagged state");
                }
            }
        }
        Ok(())
    }
}

mod record_list_snapshot_head_abi {
    use anyhow::Result;
    use noctium_runtime::{
        artifacts,
        collection_ffi::noctium_ledger_list_head,
        native_ffi::{
            INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
            noctium_native_result_length,
        },
    };
    use serde_json::{Value, json};
    use std::{fs, path::Path};

    const FIXTURES: &str = "tests/fixtures/snapshots/RecordList";

    fn head(plan: &[u8], state: &[u8], state_digest: &str) -> std::result::Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(plan),
            "stateSha256": state_digest,
            "name": "recordList",
            "keys": [],
        }))
        .unwrap();
        let mut token = u64::MAX;
        let status = unsafe {
            noctium_ledger_list_head(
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
            assert_eq!(
                token, 0,
                "rejected head read did not clear its seeded token"
            );
            return Err(status);
        }
        assert_ne!(token, 0, "successful head read returned no result token");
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

    #[test]
    fn checked_record_list_head_rejects_malformed_tail() -> Result<()> {
        let _guard = super::reserve_snapshot_work();
        let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURES);
        let plan = fs::read(directory.join("plan.impact.json"))?;
        let empty = fs::read(directory.join("empty.state"))?;
        let populated = fs::read(directory.join("populated.state"))?;
        let malformed = fs::read(directory.join("malformed.state"))?;
        let original = [empty.clone(), populated.clone(), malformed.clone()];

        assert_eq!(
            head(&plan, &empty, &artifacts::digest(&empty)),
            Ok(json!({"abiVersion":1,"kind":"listHead","found":false,"value":null}))
        );
        assert_eq!(
            head(&plan, &populated, &artifacts::digest(&populated)),
            Ok(json!({
                "abiVersion": 1,
                "kind": "listHead",
                "found": true,
                "value": {
                    "kind": "struct",
                    "id": "Issue69CompositeMap.Ciphertext4",
                    "fields": [
                        {"name":"c1x","value":{"kind":"native","value":"5"}},
                        {"name":"c1y","value":{"kind":"native","value":"6"}},
                        {"name":"c2x","value":{"kind":"native","value":"7"}},
                        {"name":"c2y","value":{"kind":"native","value":"8"}},
                    ],
                },
            }))
        );
        assert_eq!(
            head(&plan, &malformed, &artifacts::digest(&malformed)),
            Err(INVALID_ARGUMENT),
            "a valid first record must not hide a malformed List tail"
        );
        assert_eq!(
            head(&plan, &populated, &"0".repeat(64)),
            Err(INVALID_ARGUMENT),
            "a stale trusted digest must reject"
        );
        assert_eq!(
            [empty, populated, malformed],
            original,
            "head reads changed tagged state bytes"
        );
        Ok(())
    }
}
