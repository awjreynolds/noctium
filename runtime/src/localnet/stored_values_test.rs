use super::*;
use crate::{
    Plan, ledger_schema::key_codec::root_entries, ledger_schema::record_values::root_cell_value,
    root_layout::split_root,
};
use anyhow::{Context, anyhow};
use base_crypto::fab::AlignedValue;
use onchain_runtime::state::{ChargedState, StateValue};
use storage::{arena::Sp, storage::HashMap};

type Entries = HashMap<AlignedValue, StateValue<Db>, Db>;

pub(super) fn stored_cell(
    plan: &Plan,
    state: &ChargedState<Db>,
    name: &str,
) -> anyhow::Result<Json> {
    let fields = split_root(state.get_ref(), root_entries(plan))?;
    let index = plan.state.iter().position(|field| field.name == name);
    let index = index.with_context(|| format!("the plan has no field {name}"))?;
    root_cell_value(&plan.state[index], &fields[index])
        .map_err(|_| anyhow!("{name} holds no value of its type"))
}

fn memo_key((active, amount): (bool, u16)) -> AlignedValue {
    AlignedValue::concat([&active.into(), &amount.into()])
}

pub(super) fn stored_memo(owners: &Entries, owner: u8, key: (bool, u16)) -> Option<u16> {
    let memos = owners.get(&[owner; 32].into())?;
    let StateValue::Map(memos) = &*memos else {
        return None;
    };
    let memo = memos.get(&memo_key(key))?;
    let StateValue::Cell(memo) = &*memo else {
        return None;
    };
    u16::try_from(&*memo.value).ok()
}

#[test]
fn a_cell_is_read_from_its_own_field() {
    let state = (0..17)
        .map(|index| json!({"name": format!("c{index}"), "kind": {"cell": "UIntRange<256>"}}));
    let plan: Plan = serde_json::from_value(json!({
        "schemaVersion": 2, "entrypoint": "update", "state": state.collect::<Vec<_>>(),
        "circuit": {"inputs": [], "sharedBindings": [], "outputs": []}, "operations": [], "reads": []
    }))
    .unwrap();
    let values = (0..17).map(|index| (format!("c{index}"), json!(index.to_string())));
    let state = crate::create_state(&plan, &values.collect()).unwrap();
    for index in 0..17 {
        let stored = stored_cell(&plan, &state, &format!("c{index}")).unwrap();
        assert_eq!(stored, json!(index.to_string()));
    }
    refused(
        stored_cell(&plan, &state, "other"),
        "the plan has no field other",
    );
}

#[test]
fn a_memo_is_read_by_owner_and_key() {
    let memos = |entries: &[((bool, u16), u16)]| {
        let entries = entries.iter().map(|(key, value)| {
            let value = AlignedValue::from(*value);
            (memo_key(*key), StateValue::Cell(Sp::new(value)))
        });
        StateValue::Map(entries.collect::<Entries>())
    };
    let owners = [
        ([1; 32].into(), memos(&[((true, 513), 11)])),
        (
            [2; 32].into(),
            memos(&[((true, 513), 99), ((false, 513), 7)]),
        ),
    ];
    let owners = owners.into_iter().collect::<Entries>();
    for (owner, key, value) in [
        (1, (true, 513), Some(11)),
        (1, (false, 513), None),
        (1, (true, 512), None),
        (2, (true, 513), Some(99)),
        (2, (false, 513), Some(7)),
        (3, (true, 513), None),
    ] {
        assert_eq!(
            stored_memo(&owners, owner, key),
            value,
            "owner {owner}, {key:?}"
        );
    }
}
