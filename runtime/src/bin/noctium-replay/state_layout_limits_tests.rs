use super::*;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Plan, check, constructor::construct_state, load_files, prepare,
};
use onchain_runtime::state::ChargedState;
use serde_json::{Value as Json, json};
use std::{env, fs, path::PathBuf};

const KINDS: usize = 5;

fn artifacts(total: usize, entry: &str) -> (Plan, CheckedCircuit) {
    let directory = PathBuf::from(env::var("NOCTIUM_STATE_LAYOUT_LIMITS_DIR").unwrap());
    let read = |name: &str| fs::read(directory.join(name)).unwrap();
    load_files(
        &read("noctium.json"),
        &read(&format!("WideRoot{total}.{entry}.impact.json")),
        &read(&format!("WideRoot{total}.{entry}.zkir")),
    )
    .unwrap()
}

fn fields(state: &StateValue<Db>, levels: usize) -> Vec<StateValue<Db>> {
    if levels == 0 {
        return vec![state.clone()];
    }
    let StateValue::Array(entries) = state else {
        panic!("a level of the root is no array");
    };
    entries
        .iter_deref()
        .flat_map(|entry| fields(entry, levels - 1))
        .collect()
}

fn opened_paths(program: &Program) -> Vec<Vec<AlignedValue>> {
    let path = |op: &Op<ResultModeVerify, Db>| match op {
        Op::Idx { path, .. } => Some(
            path.iter()
                .filter_map(|key| match &*key {
                    Key::Value(value) => Some(value.clone().into()),
                    Key::Stack => None,
                })
                .collect(),
        ),
        _ => None,
    };
    program.iter().filter_map(path).collect()
}

fn call(
    total: usize,
    entry: &str,
    inputs: &Json,
    before: &ChargedState<Db>,
) -> (Json, Program, ChargedState<Db>) {
    let (plan, circuit) = artifacts(total, entry);
    let inputs = serde_json::from_value(inputs.clone()).unwrap();
    let address = ContractAddress::default();
    let execution = prepare(&plan, &inputs, before, &INITIAL_PARAMETERS, address).unwrap();
    let activity = check(&execution, &circuit).unwrap();
    assert_eq!(activity, execution.activity_schedule, "{total} {entry}");
    let words = &execution.preimage.public_transcript_inputs;
    let decoded = program(words, &Texts::default())
        .unwrap_or_else(|_| panic!("{total} {entry}: unread words"));
    let Verdict::Accepted(after) = run(
        words,
        &Texts::default(),
        &QueryContext::new(before.clone(), address),
    ) else {
        panic!("{total} {entry}: the ledger refuses the words");
    };
    assert!(after.state == execution.after.state, "{total} {entry}");
    (json!(execution.returns_json()), decoded, after.state)
}

fn changed(before: &ChargedState<Db>, after: &ChargedState<Db>) -> Vec<usize> {
    let (before, after) = (fields(before.get_ref(), 3), fields(after.get_ref(), 3));
    assert_eq!(before.len(), after.len());
    (0..before.len())
        .filter(|slot| before[*slot] != after[*slot])
        .collect()
}

#[test]
#[ignore = "requires fresh StateLayoutLimits outputs in NOCTIUM_STATE_LAYOUT_LIMITS_DIR"]
fn the_ledger_executes_the_first_and_last_fields_of_257_and_3375() {
    let owner = json!({"kind": "bytes", "values": vec![7; 32]});
    let values = |enabled: bool| {
        json!({"enabled": enabled, "owner": owner, "firstAmount": "41", "firstPrice": "43",
            "firstStep": "3", "lastAmount": "47", "lastPrice": "53", "lastStep": "5"})
    };
    let owner = json!({"owner": owner});
    for (total, last_cell) in [(257, [1u8, 14, 10]), (3375, [14, 14, 10])] {
        let initial = construct_state(&artifacts(total, "put").0, &Default::default()).unwrap();
        assert_eq!(fields(initial.get_ref(), 3).len(), total);
        let ends: Vec<_> = (0..KINDS).chain(total - KINDS..total).collect();

        let (_, _, skipped) = call(total, "putWhen", &values(false), &initial);
        assert!(skipped == initial, "{total}");
        let (_, _, conditional) = call(total, "putWhen", &values(true), &initial);
        let (_, _, filled) = call(total, "put", &values(true), &initial);
        assert_eq!(changed(&initial, &filled), ends, "{total}");
        assert!(conditional == filled, "{total}");

        let (returned, program, kept) = call(total, "get", &owner, &filled);
        assert!(kept == filled, "{total}");
        let expected = json!({
            "firstValueOut": "41", "firstTotalOut": "3", "firstEntryOut": "43",
            "firstLengthOut": "1", "firstFullOut": false,
            "lastValueOut": "47", "lastTotalOut": "5", "lastEntryOut": "53",
            "lastLengthOut": "2", "lastFullOut": true
        });
        assert_eq!(returned, expected, "{total}");
        let opened = opened_paths(&program);
        for path in [[0, 0, 0], last_cell] {
            assert!(
                opened.contains(&path.map(AlignedValue::from).to_vec()),
                "{total} {path:?}"
            );
        }

        let (_, _, cleared) = call(total, "clear", &owner, &filled);
        assert!(cleared == initial, "{total}");
    }
}
