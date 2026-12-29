use super::*;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Plan, check, constructor::construct_state, load_files, prepare,
};
use onchain_runtime::state::ChargedState;
use serde_json::{Value as Json, json};
use std::{env, fs, path::PathBuf};

const SIZES: [usize; 4] = [256, 257, 300, 3375];
const KINDS: usize = 5;

fn artifacts(total: usize, entry: &str) -> (Plan, CheckedCircuit) {
    let directory = env::var("NOCTIUM_LANGUAGE_DIR").unwrap();
    let directory = PathBuf::from(directory).join(format!("WideRoot{total}"));
    let read = |suffix: &str| fs::read(directory.join(suffix)).unwrap();
    load_files(
        &read("noctium.json"),
        &read(&format!("WideRoot.{entry}.impact.json")),
        &read(&format!("WideRoot.{entry}.zkir")),
    )
    .unwrap()
}

fn located(state: &StateValue<Db>, levels: usize, above: &[u8]) -> Vec<(Vec<u8>, StateValue<Db>)> {
    if levels == 0 {
        return vec![(above.to_vec(), state.clone())];
    }
    let StateValue::Array(entries) = state else {
        panic!("a level of the root is no array");
    };
    let mut fields = vec![];
    for (index, entry) in entries.iter_deref().enumerate() {
        let path = [above, &[u8::try_from(index).unwrap()]].concat();
        fields.extend(located(entry, levels - 1, &path));
    }
    fields
}

fn idx_paths(program: &Program) -> Vec<Vec<AlignedValue>> {
    program
        .iter()
        .filter_map(|op| match op {
            Op::Idx { path, .. } => Some(
                path.iter()
                    .filter_map(|key| match &*key {
                        Key::Value(value) => Some(value.clone().into()),
                        Key::Stack => None,
                    })
                    .collect(),
            ),
            _ => None,
        })
        .collect()
}

fn call(
    total: usize,
    entry: &str,
    inputs: &Json,
    state: &ChargedState<Db>,
) -> (Json, QueryContext<Db>) {
    let (plan, circuit) = artifacts(total, entry);
    let inputs = serde_json::from_value(inputs.clone()).unwrap();
    let address = ContractAddress::default();
    let execution = prepare(&plan, &inputs, state, &INITIAL_PARAMETERS, address).unwrap();
    check(&execution, &circuit).unwrap();
    let words = &execution.preimage.public_transcript_inputs;
    let decoded = program(words).unwrap_or_else(|_| panic!("{total} {entry}: unread words"));
    assert_eq!(decoded, execution.program);
    let Verdict::Accepted(after) = run(words, &QueryContext::new(state.clone(), address)) else {
        panic!("{total} {entry}: the ledger refuses the words");
    };
    assert!(after.state == execution.after.state, "{total} {entry}");
    let fields = located(state.get_ref(), 3, &[]);
    assert_eq!(fields.len(), total);
    let paths = idx_paths(&decoded);
    for slot in [1, total - KINDS + 1] {
        let opened = if entry == "clear" { 2 } else { 3 };
        let expected: Vec<_> = fields[slot].0[..opened]
            .iter()
            .map(|key| AlignedValue::from(*key))
            .collect();
        assert!(paths.contains(&expected), "{total} {entry}: {expected:?}");
    }
    (json!(execution.returns_json()), *after)
}

fn changed(before: &ChargedState<Db>, after: &ChargedState<Db>) -> Vec<usize> {
    let before = located(before.get_ref(), 3, &[]);
    let after = located(after.get_ref(), 3, &[]);
    assert_eq!(before.len(), after.len());
    (0..before.len())
        .filter(|slot| before[*slot] != after[*slot])
        .collect()
}

#[test]
#[ignore = "requires freshly emitted WideRoot contracts in NOCTIUM_LANGUAGE_DIR"]
fn the_ledger_executes_the_first_and_last_fields_of_a_wide_root() {
    let owner = json!({"kind": "bytes", "values": vec![7; 32]});
    let filled = json!({"owner": owner, "amount": "41", "count": "3"});
    let owner = json!({"owner": owner});
    for total in SIZES {
        let initial = construct_state(&artifacts(total, "put").0, &Default::default()).unwrap();
        let ends: Vec<_> = (0..KINDS).chain(total - KINDS..total).collect();
        let (_, put) = call(total, "put", &filled, &initial);
        assert_eq!(changed(&initial, &put.state), ends, "{total} put");
        let (returned, get) = call(total, "get", &owner, &put.state);
        assert!(get.state == put.state, "{total} get");
        for end in ["first", "last"] {
            for (name, expected) in [
                ("ValueOut", json!("41")),
                ("TotalOut", json!("3")),
                ("EntryOut", json!("41")),
                ("LengthOut", json!("1")),
                ("FullOut", json!(false)),
            ] {
                assert_eq!(
                    returned[format!("{end}{name}")],
                    expected,
                    "{total} {end} {name}"
                );
            }
        }
        let (_, clear) = call(total, "clear", &owner, &put.state);
        assert!(changed(&initial, &clear.state).is_empty(), "{total} clear");
    }
}
