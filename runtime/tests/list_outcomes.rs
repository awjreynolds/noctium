#[path = "common/exact.rs"]
mod exact;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, artifacts, check,
    collection_ffi::noctium_ledger_collection_page,
    create_state, field_value, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, ContractState, StateValue},
};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use storage::storage::HashMap;
use transient_crypto::curve::Fr;

struct Entry(Plan, CheckedCircuit);

impl Entry {
    fn load(name: &str) -> Result<Self> {
        let dir = PathBuf::from(env::var("NOCTIUM_LIST_OUTCOMES_DIR")?);
        let stem = format!("ListOutcomes.{name}");
        Ok(Self(
            serde_json::from_slice(&fs::read(dir.join(format!("{stem}.impact.json")))?)?,
            load_circuit(fs::File::open(dir.join(format!("{stem}.zkir")))?)?,
        ))
    }

    fn prepare(
        &self,
        state: &ChargedState<Db>,
        owner: u8,
        enabled: bool,
        value: u16,
    ) -> Result<Execution> {
        let inputs = BTreeMap::from([
            ("owner".into(), json!(owner.to_string())),
            ("bucket".into(), json!("7")),
            ("enabled".into(), json!(enabled)),
            ("value".into(), json!(value.to_string())),
        ]);
        prepare(
            &self.0,
            &inputs,
            state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    }

    fn run(
        &self,
        state: &ChargedState<Db>,
        owner: u8,
        enabled: bool,
        value: u16,
    ) -> Result<Execution> {
        let execution = self.prepare(state, owner, enabled, value)?;
        assert_eq!(check(&execution, &self.1)?, execution.activity_schedule);
        let replay = QueryContext::new(state.clone(), ContractAddress::default()).query(
            &execution.program,
            None,
            &INITIAL_PARAMETERS.cost_model.runtime_cost_model,
        )?;
        assert_eq!(replay.context.state, execution.after.state);
        Ok(execution)
    }
}

#[test]
#[ignore = "requires fresh tests/ListOutcomes.lean artifacts in NOCTIUM_LIST_OUTCOMES_DIR"]
fn guarded_list_reads_and_writes_respect_the_selected_path() -> Result<()> {
    let seed = Entry::load("seed")?;
    let push = Entry::load("push")?;
    let pop = Entry::load("pop")?;
    let clear = Entry::load("clear")?;
    let count = Entry::load("count")?;
    let empty = Entry::load("empty")?;
    let initial = create_state(&seed.0, &BTreeMap::from([("queues".into(), json!([]))]))?;
    let sentinel = seed.run(&initial, 1, true, 0)?.after.state;
    assert_eq!(pop.run(&sentinel, 1, false, 0)?.after.state, sentinel);
    assert_eq!(
        empty.run(&sentinel, 1, true, 0)?.returns_json()["result"],
        true
    );
    assert_eq!(
        count.run(&sentinel, 1, true, 0)?.returns_json()["result"],
        "0"
    );

    let populated = push.run(&sentinel, 1, true, 255)?.after.state;
    exact::refused(
        push.prepare(&sentinel, 1, true, 256),
        "invalid input 'value': unsigned value outside declared type",
    );
    assert_eq!(
        empty.run(&populated, 1, true, 0)?.returns_json()["result"],
        false
    );
    assert_eq!(
        count.run(&populated, 1, true, 0)?.returns_json()["result"],
        "1"
    );

    // Owner 2 is absent. Reset is allowed to create a leaf, never a missing parent.
    for (read, default) in [(&count, json!("0")), (&empty, json!(false))] {
        let skipped = read.run(&populated, 2, false, 0)?;
        assert_eq!(skipped.returns_json()["result"], default);
        assert_eq!(skipped.after.state, populated);
        exact::refused(read.prepare(&populated, 2, true, 0), "missing map path key");
    }
    for (write, reason) in [
        (&push, "missing map path key"),
        (&pop, "missing map path key"),
        (
            &clear,
            "native state transcript rejected (spent nullifier or state mismatch)",
        ),
    ] {
        for owner in [1, 2] {
            assert_eq!(
                write.run(&populated, owner, false, 3)?.after.state,
                populated
            );
        }
        exact::refused(write.prepare(&populated, 2, true, 3), reason);
    }
    assert_eq!(clear.run(&populated, 1, true, 0)?.after.state, sentinel);

    // A three-slot node with a missing count cell must fail both reads independently.
    let broken = malformed_count();
    for read in [&count, &empty] {
        let Err(error) = read.prepare(&broken, 1, true, 0) else {
            panic!("accepted a missing List count");
        };
        assert!(
            format!("{error:#}").contains("invalid List length cell"),
            "{error:#}"
        );
    }

    // A pop of an empty List changes nothing. The next push and read work.
    let unchanged = pop.run(&sentinel, 1, true, 0)?.after.state;
    assert_eq!(unchanged, sentinel);
    assert_eq!(push.run(&unchanged, 1, true, 255)?.after.state, populated);

    // A Null in the place of a List comes from no program. Only a reset accepts it.
    let null = selected_node(StateValue::Null);
    for entry in [&empty, &count, &push, &pop] {
        exact::refused(
            entry.prepare(&null, 1, true, 255),
            "expected native List array",
        );
    }
    let reset = clear.run(&null, 1, true, 0)?.after.state;
    assert_eq!(reset, sentinel);
    assert_eq!(push.run(&reset, 1, true, 255)?.after.state, populated);
    Ok(())
}

fn malformed_count() -> ChargedState<Db> {
    selected_node(StateValue::Array(vec![StateValue::Null; 3].into()))
}

fn selected_node(node: StateValue<Db>) -> ChargedState<Db> {
    let buckets = HashMap::new().insert(field_value(Fr::from(7u64)), node);
    let queues = HashMap::new().insert(field_value(Fr::from(1u64)), StateValue::Map(buckets));
    ChargedState::new(StateValue::Array(vec![StateValue::Map(queues)].into()))
}

fn snapshot(state: &ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn page(plan: &[u8], state: &[u8], digest: &str, owner: &str, offset: usize) -> Result<Json, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion":1, "name":"queues", "planSha256":artifacts::digest(plan),
        "stateSha256":digest, "offset":offset, "limit":2,
        "keys":[{"type":"Native","value":owner},{"type":"Native","value":"7"}],
    }))
    .unwrap();
    let mut token = u64::MAX;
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
        assert_eq!(token, 0);
        return Err(status);
    }
    let mut len = 0;
    assert_eq!(unsafe { noctium_native_result_length(token, &mut len) }, OK);
    let mut output = vec![0; len];
    let mut written = 0;
    assert_eq!(
        unsafe { noctium_native_result_copy(token, output.as_mut_ptr(), len, &mut written) },
        OK
    );
    assert_eq!(noctium_native_result_free(token), OK);
    assert_eq!(len, written);
    Ok(serde_json::from_slice(&output).unwrap())
}

#[test]
#[ignore = "requires fresh tests/ListOutcomes.lean artifacts in NOCTIUM_LIST_OUTCOMES_DIR"]
fn list_pages_keep_duplicates_and_reject_a_stale_snapshot_digest() -> Result<()> {
    let seed = Entry::load("seed")?;
    let push = Entry::load("push")?;
    let plan = fs::read(
        PathBuf::from(env::var("NOCTIUM_LIST_OUTCOMES_DIR")?).join("ListOutcomes.push.impact.json"),
    )?;
    let initial = create_state(&seed.0, &BTreeMap::from([("queues".into(), json!([]))]))?;
    let mut state = seed.run(&initial, 1, true, 0)?.after.state;
    let prior = snapshot(&state);
    let stale = artifacts::digest(&prior);
    assert_eq!(
        page(&plan, &prior, &stale, "1", 0),
        Ok(json!({"abiVersion":1,"kind":"list","entries":[],"nextOffset":null}))
    );
    for value in [5, 11, 11, 22] {
        state = push.run(&state, 1, true, value)?.after.state;
    }
    let bytes = snapshot(&state);
    let current = artifacts::digest(&bytes);
    assert_ne!(current, stale);
    assert_eq!(
        page(&plan, &bytes, &current, "1", 0),
        Ok(json!({"abiVersion":1,"kind":"list","entries":["22","11"],"nextOffset":2}))
    );
    assert_eq!(
        page(&plan, &bytes, &current, "1", 2),
        Ok(json!({"abiVersion":1,"kind":"list","entries":["11","5"],"nextOffset":null}))
    );
    assert_eq!(page(&plan, &bytes, &stale, "1", 0), Err(INVALID_ARGUMENT));
    assert_eq!(page(&plan, &bytes, &current, "2", 0), Err(INVALID_ARGUMENT));
    let broken = snapshot(&malformed_count());
    assert_eq!(
        page(&plan, &broken, &artifacts::digest(&broken), "1", 0),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(snapshot(&state), bytes);
    let popped = Entry::load("pop")?.run(&state, 1, true, 0)?.after.state;
    let tail = snapshot(&popped);
    assert_eq!(
        page(&plan, &tail, &artifacts::digest(&tail), "1", 2),
        Ok(json!({"abiVersion":1,"kind":"list","entries":["5"],"nextOffset":null}))
    );
    assert_eq!(page(&plan, &tail, &current, "1", 2), Err(INVALID_ARGUMENT));
    Ok(())
}

#[test]
fn native_paired_pop_rejects_missing_owner_without_publishing_root_change() {
    use base_crypto::fab::AlignedValue;
    use onchain_runtime::{
        error::TranscriptRejected,
        ops::{Key, Op, expect_checked},
        program_fragments::List_pop_front,
        result_mode::ResultModeGather,
        vm_error::OnchainProgramError,
    };
    use storage::arena::Sp;

    fn pop(path: Vec<Key>) -> [Op<ResultModeGather, Db>; 3] {
        List_pop_front!(path, false, u64)
    }

    let cell = |n: u64| StateValue::Cell(Sp::new(AlignedValue::from(n)));
    let empty = StateValue::Array(vec![StateValue::Null, StateValue::Null, cell(0)].into());
    let singleton = |n| StateValue::Array(vec![cell(n), empty.clone(), cell(1)].into());
    let state = |root, child| {
        let owners = HashMap::new().insert(AlignedValue::from([7u8; 32]), child);
        ChargedState::new(StateValue::Array(
            vec![root, StateValue::Map(owners)].into(),
        ))
    };
    let context = QueryContext::new(
        state(singleton(13), singleton(21)),
        ContractAddress::default(),
    );
    let cost = &INITIAL_PARAMETERS.cost_model.runtime_cost_model;
    let before = snapshot(&context.state);
    let root = pop(vec![Key::Value(expect_checked(AlignedValue::from(0u8)))]);
    let prefix = context.query(&root, None, cost).unwrap();
    assert_eq!(prefix.context.state, state(empty.clone(), singleton(21)));
    assert_ne!(snapshot(&prefix.context.state), before);

    // Build both pops into one VM query, bypassing the preparer's path checks.
    let paired = |owner: u8| {
        let nested = pop(vec![
            Key::Value(expect_checked(AlignedValue::from(1u8))),
            Key::Value(expect_checked(AlignedValue::from([owner; 32]))),
        ]);
        [root.as_slice(), nested.as_slice()].concat()
    };
    // An absent Map key yields Null. Indexing its List tail fails before the
    // VM returns a successor context, including the tentative root update.
    assert!(matches!(
        context.query(&paired(8), None, cost),
        Err(TranscriptRejected::Execution(OnchainProgramError::TypeError(reason)))
            if reason.contains("tried to idx")
    ));
    assert_eq!(snapshot(&context.state), before);

    // Changing only the owner exercises both pops from the intact predecessor.
    let retry = context.query(&paired(7), None, cost).unwrap();
    assert_eq!(retry.context.state, state(empty.clone(), empty.clone()));
}
