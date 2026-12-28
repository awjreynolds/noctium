#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::{Context, Result};
use noctium_runtime::{
    Db, Execution, Expr, Plan, artifacts, check,
    collection_ffi::{
        noctium_ledger_collection_page, noctium_ledger_map_lookup, noctium_ledger_set_member,
    },
    create_state, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, LIMIT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, fs, path::PathBuf};

type State = ChargedState<Db>;
type Inputs = BTreeMap<String, Json>;

fn artifact(stem: &str, suffix: &str) -> PathBuf {
    PathBuf::from(std::env::var_os("NOCTIUM_MAP_SET_DIR").unwrap()).join(format!("{stem}.{suffix}"))
}

fn plan(stem: &str) -> Result<Plan> {
    Ok(serde_json::from_slice(&fs::read(artifact(
        stem,
        "impact.json",
    ))?)?)
}

fn bytes(state: &State) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn execute(plan: &Plan, inputs: &Inputs, state: &State) -> Result<Execution> {
    prepare(
        plan,
        inputs,
        state,
        &ledger::structure::INITIAL_PARAMETERS,
        Default::default(),
    )
}

fn checked(stem: &str, inputs: &Inputs, state: &State) -> Result<Execution> {
    let circuit = load_circuit(fs::File::open(artifact(stem, "zkir"))?)?;
    let call = execute(&plan(stem)?, inputs, state).with_context(|| stem.to_owned())?;
    assert_eq!(check(&call, &circuit)?, call.activity_schedule, "{stem}");
    Ok(call)
}

fn edge(entry: &str) -> String {
    format!("edges/MapSetTransitions.{entry}")
}

fn path(owner: u64, bucket: u64, item: u16, enabled: bool) -> Inputs {
    BTreeMap::from([
        ("owner".into(), json!(owner.to_string())),
        ("bucket".into(), json!(bucket.to_string())),
        ("item".into(), json!(item.to_string())),
        ("enabled".into(), json!(enabled)),
    ])
}

fn initial() -> Result<State> {
    create_state(
        &plan(&edge("clearRoutes"))?,
        &BTreeMap::from([("routes".into(), json!([])), ("members".into(), json!([]))]),
    )
}

fn apply(state: &mut State, entry: &str, inputs: &Inputs) -> Result<Inputs> {
    let call =
        checked(&edge(entry), inputs, state).with_context(|| format!("{entry} {inputs:?}"))?;
    let result = call.returns_json();
    *state = call.after.state;
    Ok(result)
}

fn unchanged(state: &State, entry: &str, inputs: &Inputs, expected: Json) -> Result<()> {
    let before = bytes(state);
    let call =
        checked(&edge(entry), inputs, state).with_context(|| format!("{entry} {inputs:?}"))?;
    assert_eq!(json!(call.returns_json()), expected, "{entry}");
    assert_eq!(bytes(&call.after.state), before, "{entry}");
    Ok(())
}

fn reject(state: &State, entry: &str, inputs: &Inputs, reason: &str) -> Result<()> {
    let before = bytes(state);
    exact::refused(execute(&plan(&edge(entry))?, inputs, state), reason);
    assert_eq!(bytes(state), before, "{entry}");
    Ok(())
}

#[test]
#[ignore = "requires fresh MapSetTransitions artifacts under NOCTIUM_MAP_SET_DIR/edges"]
fn guarded_access_skips_missing_ancestors_and_preserves_exact_state() -> Result<()> {
    let mut state = initial()?;
    let active = path(7, 2, 9, true);
    let disabled = path(7, 2, 9, false);
    let cases = [
        ("put", json!({"stored":"0"})),
        ("follow", json!({"selected":"0"})),
        ("hasRoute", json!({"found":false})),
        ("routesEmpty", json!({"empty":false})),
        ("countRoutes", json!({"selectedCount":"0"})),
        ("addMember", json!({})),
        ("dropMember", json!({})),
        ("clearMembers", json!({})),
        ("countMembers", json!({"selectedCount":"0"})),
        ("membersEmpty", json!({"empty":false})),
        ("hasMember", json!({"found":false})),
    ];
    for (entry, expected) in &cases {
        unchanged(&state, entry, &disabled, expected.clone()).context("unresolved owner")?;
        let reason = match *entry {
            "put" => "native state prefix rejected",
            "hasRoute" | "hasMember" => "native map membership query rejected",
            "addMember" | "dropMember" | "clearMembers" => {
                "native state transcript rejected (spent nullifier or state mismatch)"
            }
            "follow" | "routesEmpty" | "countRoutes" | "countMembers" | "membersEmpty" => {
                "missing map path key"
            }
            _ => unreachable!(),
        };
        reject(&state, entry, &active, reason)?;
    }
    unchanged(&state, "clearRoutes", &disabled, json!({"hasOwner":false}))?;
    assert_eq!(apply(&mut state, "clearRoutes", &active)?["hasOwner"], true);
    apply(&mut state, "openOwner", &active)?;
    apply(&mut state, "clearMembers", &active)?;
    for entry in ["routesEmpty", "membersEmpty"] {
        unchanged(&state, entry, &active, json!({"empty":true}))?;
        unchanged(&state, entry, &disabled, json!({"empty":false}))?;
    }
    for entry in ["countRoutes", "countMembers"] {
        unchanged(&state, entry, &active, json!({"selectedCount":"0"}))?;
    }
    unchanged(&state, "hasRoute", &active, json!({"found":false}))?;
    reject(&state, "follow", &active, "missing map path key")?;
    unchanged(&state, "addMember", &disabled, json!({}))?;
    apply(&mut state, "put", &active)?;
    apply(&mut state, "addMember", &active)?;
    for (entry, expected) in cases {
        unchanged(&state, entry, &disabled, expected).context("populated owner")?;
    }
    unchanged(&state, "clearRoutes", &disabled, json!({"hasOwner":true}))?;
    for entry in ["put", "hasRoute", "addMember", "dropMember", "hasMember"] {
        reject(
            &state,
            entry,
            &path(7, 2, 256, true),
            "invalid input 'item': unsigned value outside declared type",
        )?;
    }
    for entry in ["routesEmpty", "membersEmpty"] {
        unchanged(&state, entry, &active, json!({"empty":false}))?;
    }
    for entry in ["countRoutes", "countMembers"] {
        unchanged(&state, entry, &active, json!({"selectedCount":"1"}))?;
        let stem = edge(entry);
        let mut forged = plan(&stem)?;
        forged.returns[0].expression = Expr::Uint {
            maximum: u64::MAX.to_string(),
            value: "2".into(),
        };
        let wrong = execute(&forged, &active, &state)?;
        assert_eq!(wrong.returns_json()["selectedCount"], "2");
        let circuit = load_circuit(fs::File::open(artifact(&stem, "zkir"))?)?;
        refused_in(
            format_args!("{entry}"),
            wrong.preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh MapSetTransitions artifacts under NOCTIUM_MAP_SET_DIR/edges"]
fn checked_lookup_drives_nested_insert_and_reset_keeps_siblings() -> Result<()> {
    let mut state = initial()?;
    let selected = path(7, 2, 9, true);
    let old = path(7, 8, 9, true);
    let other = path(8, 2, 9, true);
    let adjacent = path(7, 2, 10, true);
    for args in [&selected, &other] {
        apply(&mut state, "openOwner", args)?;
        apply(&mut state, "clearMembers", args)?;
        apply(&mut state, "clearRoutes", args)?;
    }
    apply(&mut state, "clearMembers", &old)?;
    apply(&mut state, "addMember", &other)?;
    apply(&mut state, "put", &other)?;
    for (args, stored, count) in [
        (&old, "8", "1"),
        (&selected, "2", "1"),
        (&adjacent, "2", "2"),
    ] {
        assert_eq!(apply(&mut state, "put", args)?["stored"], stored);
        unchanged(&state, "countRoutes", args, json!({"selectedCount":count}))?;
    }
    // The supplied bucket is deliberately the stale one. The lookup selects 2.
    assert_eq!(apply(&mut state, "follow", &old)?["selected"], "2");
    unchanged(&state, "hasMember", &old, json!({"found":false}))?;
    unchanged(&state, "hasMember", &selected, json!({"found":true}))?;
    unchanged(
        &state,
        "countMembers",
        &selected,
        json!({"selectedCount":"1"}),
    )?;
    unchanged(&state, "addMember", &selected, json!({}))?;
    unchanged(
        &state,
        "countMembers",
        &selected,
        json!({"selectedCount":"1"}),
    )?;
    apply(&mut state, "dropMember", &selected)?;
    unchanged(&state, "dropMember", &selected, json!({}))?;
    unchanged(
        &state,
        "countMembers",
        &selected,
        json!({"selectedCount":"0"}),
    )?;
    apply(&mut state, "addMember", &adjacent)?;
    apply(&mut state, "addMember", &selected)?;
    apply(&mut state, "dropMember", &selected)?;
    unchanged(&state, "hasMember", &selected, json!({"found":false}))?;
    unchanged(&state, "hasMember", &adjacent, json!({"found":true}))?;
    apply(&mut state, "addMember", &old)?;
    apply(&mut state, "clearMembers", &selected)?;
    assert_eq!(
        apply(&mut state, "clearRoutes", &selected)?["hasOwner"],
        true
    );
    for entry in ["countMembers", "countRoutes"] {
        unchanged(&state, entry, &selected, json!({"selectedCount":"0"}))?;
    }
    for entry in ["routesEmpty", "membersEmpty"] {
        unchanged(&state, entry, &selected, json!({"empty":true}))?;
    }
    unchanged(&state, "hasMember", &old, json!({"found":true}))?;
    unchanged(&state, "hasMember", &other, json!({"found":true}))?;
    unchanged(&state, "hasRoute", &other, json!({"found":true}))?;
    Ok(())
}

struct Snapshot {
    plan: Vec<u8>,
    state: Vec<u8>,
}

impl Snapshot {
    fn new(stem: &str, state: &State) -> Result<Self> {
        Ok(Self {
            plan: fs::read(artifact(stem, "impact.json"))?,
            state: bytes(state),
        })
    }

    fn request(&self, name: &str, keys: Json) -> Json {
        json!({
            "abiVersion":1, "planSha256":artifacts::digest(&self.plan),
            "stateSha256":artifacts::digest(&self.state), "name":name, "keys":keys
        })
    }

    fn read(&self, request: Json) -> Result<Json, i32> {
        let query = if request.get("offset").is_some() {
            noctium_ledger_collection_page
        } else if request["name"] == "members" {
            noctium_ledger_set_member
        } else {
            noctium_ledger_map_lookup
        };
        let request = serde_json::to_vec(&request).unwrap();
        let mut token = 0;
        // The request and both authenticated byte slices outlive this call.
        let status = unsafe {
            query(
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
        assert_eq!(noctium_native_result_free(token), OK);
        assert_eq!(written, length);
        Ok(serde_json::from_slice(&output).unwrap())
    }

    fn page(&self, name: &str, keys: Json, offset: usize) -> Json {
        let mut request = self.request(name, keys);
        request["offset"] = json!(offset);
        request["limit"] = json!(1);
        request
    }

    fn lookup(&self, name: &str, keys: Json, key: Json) -> Json {
        let mut request = self.request(name, keys);
        request["key"] = key;
        request
    }
}

fn native(value: u64) -> Json {
    json!({"type":"Native","value":value.to_string()})
}

#[test]
#[ignore = "requires fresh MapSetTransitions artifacts under NOCTIUM_MAP_SET_DIR/edges"]
fn checked_pages_bind_latest_entries_and_reject_invalid_requests_without_tokens() -> Result<()> {
    let stem = edge("put");
    let mut state = initial()?;
    let inputs = path(1, 2, 10, true);
    for entry in ["clearRoutes", "openOwner", "clearMembers"] {
        apply(&mut state, entry, &inputs)?;
    }
    let empty = Snapshot::new(&stem, &state)?;
    let owner = json!([native(1)]);
    let bucket = json!([native(1), native(2)]);
    let key = |index: u16| json!({"active":true, "index":index.to_string()});
    let missing = empty.lookup("routes", owner.clone(), key(2));
    assert_eq!(
        empty.read(missing).unwrap(),
        json!({
            "abiVersion":1,"kind":"mapLookup","found":false,"value":null
        })
    );
    apply(&mut state, "put", &inputs)?;
    apply(&mut state, "put", &path(1, 8, 10, true))?;
    apply(&mut state, "put", &path(1, 0, 2, true))?;
    unchanged(
        &state,
        "hasRoute",
        &path(1, 0, 2, true),
        json!({"found":true}),
    )?;
    for item in [10, 2, 10] {
        apply(&mut state, "addMember", &path(1, 2, item, true))?;
    }
    let populated = Snapshot::new(&stem, &state)?;
    let lookup = populated.lookup("routes", owner.clone(), key(2));
    assert_eq!(
        populated.read(lookup.clone()).unwrap(),
        json!({
            "abiVersion":1,"kind":"mapLookup","found":true,"value":"0"
        })
    );
    let member = populated.lookup("members", bucket.clone(), json!("2"));
    assert_eq!(populated.read(member.clone()).unwrap()["member"], true);
    for (query, malformed) in [(lookup, key(256)), (member, json!("256"))] {
        for (field, value) in [
            ("key", malformed),
            ("stateSha256", json!(artifacts::digest(&empty.state))),
            ("keys", json!([{"type":"Native","value":"-1"}])),
        ] {
            let mut bad = query.clone();
            bad[field] = value;
            assert_eq!(populated.read(bad), Err(INVALID_ARGUMENT));
        }
    }
    for (name, keys, kind, entries) in [
        (
            "routes",
            owner,
            "map",
            json!([{"key":key(2),"value":"0"}, {"key":key(10),"value":"8"}]),
        ),
        ("members", bucket, "set", json!(["2", "10"])),
    ] {
        let expected_empty = json!({"abiVersion":1,"kind":kind,"entries":[],"nextOffset":null});
        assert_eq!(
            empty.read(empty.page(name, keys.clone(), 0)).unwrap(),
            expected_empty
        );
        let request = populated.page(name, keys.clone(), 0);
        let first = populated.read(request.clone()).unwrap();
        assert_eq!(first["nextOffset"], 1);
        let second = populated
            .read(populated.page(name, keys.clone(), 1))
            .unwrap();
        assert_eq!(second["nextOffset"], Json::Null);
        assert_eq!(first["entries"], json!([entries[0]]));
        assert_eq!(second["entries"], json!([entries[1]]));
        assert_eq!(
            populated.read(populated.page(name, keys, 2)).unwrap(),
            expected_empty
        );
        for (field, value, status) in [
            ("offset", json!(-1), INVALID_ARGUMENT),
            ("limit", json!(0), INVALID_ARGUMENT),
            ("offset", json!(1_048_577), LIMIT),
            ("limit", json!(65), LIMIT),
            (
                "keys",
                json!([{"type":"Bool","value":true}]),
                INVALID_ARGUMENT,
            ),
            (
                "stateSha256",
                json!(artifacts::digest(&empty.state)),
                INVALID_ARGUMENT,
            ),
            ("planSha256", json!("0".repeat(64)), INVALID_ARGUMENT),
        ] {
            let mut bad = request.clone();
            bad[field] = value;
            assert_eq!(populated.read(bad), Err(status), "{name} {field}");
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh NativeNestedMapReset artifacts under NOCTIUM_MAP_SET_DIR/reset"]
fn nested_map_reset_replays_retained_owner_inputs() -> Result<()> {
    // Same selected owners, keys and values as the funded localnet operation.
    let seed = "reset/NativeNestedMapReset.seedNested";
    let clear = "reset/NativeNestedMapReset.clearInner";
    let initial = create_state(
        &plan(seed)?,
        &BTreeMap::from([("nestedValues".into(), json!([]))]),
    )?;
    let inputs = serde_json::from_value(json!({
        "owner":"10","targetA":"1","amountA":"19","targetB":"2","amountB":"23",
        "siblingOwner":"20","siblingKey":"3","siblingAmount":"31"
    }))?;
    let mut state = checked(seed, &inputs, &initial)?.after.state;
    let pages = |state: &State, owner| -> Result<Json> {
        let snapshot = Snapshot::new(clear, state)?;
        let mut request = snapshot.page("nestedValues", json!([native(owner)]), 0);
        request["limit"] = json!(2);
        Ok(snapshot.read(request).unwrap()["entries"].clone())
    };
    assert_eq!(
        pages(&state, 10)?,
        json!([{"key":"1","value":"19"},{"key":"2","value":"23"}])
    );
    for (owner, active) in [(30, false), (30, true), (10, true)] {
        let inputs = BTreeMap::from([
            ("owner".into(), json!(owner.to_string())),
            ("active".into(), json!(active)),
        ]);
        let after = checked(clear, &inputs, &state)?.after.state;
        if active {
            assert_eq!(pages(&after, owner)?, json!([]));
        } else {
            assert_eq!(bytes(&after), bytes(&state));
        }
        assert_eq!(pages(&after, 20)?, json!([{"key":"3","value":"31"}]));
        state = after;
    }
    assert_eq!(pages(&state, 30)?, json!([]));
    Ok(())
}

#[test]
#[ignore = "requires fresh NativeMapRemove artifacts under NOCTIUM_MAP_SET_DIR/remove"]
fn emitted_map_removal_and_retained_relation_check_the_same_transitions() -> Result<()> {
    let seed = "remove/NativeMapRemove.seed";
    let remove = "remove/NativeMapRemove.remove";
    let retained = load_circuit(
        include_bytes!("fixtures/native-map-remove/321/NativeMapRemove.remove.zkir").as_slice(),
    )?;
    assert_eq!(
        fs::read(artifact(remove, "impact.json"))?,
        include_bytes!("fixtures/native-map-remove/321/NativeMapRemove.remove.impact.json")
    );
    let empty = create_state(
        &plan(seed)?,
        &BTreeMap::from([("escrow".into(), json!([]))]),
    )?;
    let key = |n: u8| json!({"kind":"bytes","values":vec![n;32]});
    let args = serde_json::from_value(json!({
        "ownerA":key(0),"ownerB":key(3),"target":key(1),"sibling":key(2)
    }))?;
    let mut state = checked(seed, &args, &empty)?.after.state;
    let inputs = |owner, enabled| {
        BTreeMap::from([
            ("owner".into(), key(owner)),
            ("spender".into(), key(1)),
            ("enabled".into(), json!(enabled)),
        ])
    };
    let before = bytes(&state);
    refused(
        execute(&plan(remove)?, &inputs(9, true), &state),
        "native state transcript rejected (spent nullifier or state mismatch)",
    );
    assert_eq!(bytes(&state), before);
    for (owner, enabled, changed) in [
        (9, false, false),
        (0, false, false),
        (0, true, true),
        (0, true, false),
    ] {
        let call = checked(remove, &inputs(owner, enabled), &state)?;
        assert_eq!(check(&call, &retained)?, call.activity_schedule);
        assert_eq!(bytes(&state) != bytes(&call.after.state), changed);
        state = call.after.state;
    }
    let snapshot = Snapshot::new(remove, &state)?;
    let record = |x: u8| {
        json!({
            "kind":"struct", "id":"NativeMapRemove.EscrowRecord",
            "fields":[
                {"name":"x","value":{"kind":"native","value":x.to_string()}},
                {"name":"y","value":{"kind":"native","value":(x+1).to_string()}}
            ]
        })
    };
    for (owner, spender, value) in [(0, 1, Json::Null), (0, 2, record(20)), (3, 1, record(30))] {
        let path = json!([{"type":"Bytes<32>","value":key(owner)}]);
        let reply = snapshot
            .read(snapshot.lookup("escrow", path, key(spender)))
            .unwrap();
        assert_eq!(reply["found"], !value.is_null());
        assert_eq!(reply["value"], value);
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh NativeSet artifacts under NOCTIUM_MAP_SET_DIR/sets"]
fn native_set_replays_five_retained_calls_and_preserves_read_only_bytes() -> Result<()> {
    let receipt: Json = serde_json::from_str(include_str!(
        "../../docs/development/native-set-funded-operations-receipt.json"
    ))?;
    let update = "sets/NativeSet.update";
    let inspect = "sets/NativeSet.inspect";
    let mut state = create_state(
        &plan(update)?,
        &BTreeMap::from([
            ("registered".into(), json!([])),
            ("groups".into(), json!([])),
        ]),
    )?;
    let calls = receipt["calls"].as_array().unwrap();
    assert_eq!(calls.len(), 5);
    // Input order from the funded test that recorded the receipt.
    for (index, (adding, removing, clearing)) in [
        (true, false, false),
        (true, false, false),
        (false, true, false),
        (true, false, true),
    ]
    .into_iter()
    .enumerate()
    {
        let args = serde_json::from_value(json!({
            "bucket":"7", "tag":{"kind":"bytes","values":vec![7u8;32]},
            "adding":adding, "removing":removing, "clearing":clearing
        }))?;
        let call = checked(update, &args, &state)?;
        assert_eq!(
            json!(call.returns_json()),
            calls[index]["checkedSourceReturns"]
        );
        if index == 1 {
            assert_eq!(bytes(&state), bytes(&call.after.state));
        }
        state = call.after.state;
    }
    let args = serde_json::from_value(json!({"bucket":"7","enabled":true}))?;
    let read = checked(inspect, &args, &state)?;
    assert_eq!(json!(read.returns_json()), calls[4]["checkedSourceReturns"]);
    assert_eq!(bytes(&state), bytes(&read.after.state));

    // Neither the root nor the nested Set should insert a disabled tag.
    let disabled = serde_json::from_value(json!({
        "bucket":"7", "tag":{"kind":"bytes","values":vec![7u8;32]},
        "adding":false, "removing":false, "clearing":false
    }))?;
    let no_op = checked(update, &disabled, &state)?;
    assert_eq!(bytes(&state), bytes(&no_op.after.state));
    assert_eq!(no_op.returns_json()["groupContainsTag"], false);
    Ok(())
}
