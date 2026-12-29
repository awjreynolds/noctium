use super::*;
use crate::refusal::refused_in;
use crate::root_layout::{SEGMENT, join_root};
use onchain_runtime::state::StateValue;
use storage::{arena::Sp, storage::HashMap};

type Field = StateValue<Db>;

const TOTALS: [usize; 5] = [15, 16, 17, 225, 226];

fn plan(total: usize, shift: usize) -> Plan {
    let state: Vec<_> = (0..total)
        .map(|index| match (index + shift) % 3 {
            2 => serde_json::json!({"name": format!("f{index}"),
                "kind": {"map": ["UIntRange<256>", "UIntRange<256>"]}}),
            kind => serde_json::json!({"name": format!("f{index}"),
                "kind": {"cell": "UIntRange<256>"}, "sealed": kind == 1}),
        })
        .collect();
    serde_json::from_value(serde_json::json!({
        "schemaVersion": 2, "entrypoint": "update", "state": state,
        "circuit": {"inputs": [], "sharedBindings": [], "outputs": []}, "operations": [], "reads": []
    }))
    .unwrap()
}

fn number(value: u16) -> Field {
    match u8::try_from(value) {
        Ok(byte) => StateValue::Cell(Sp::new(byte.into())),
        Err(_) => StateValue::Cell(Sp::new(value.into())),
    }
}

fn map(entries: u8) -> Field {
    let entries = (0..entries).map(|key| (key.into(), number(7)));
    StateValue::Map(entries.collect::<HashMap<_, _, _>>())
}

fn fields(plan: &Plan) -> Vec<Field> {
    let field = |declaration: &crate::StateDecl| match declaration.kind.get("cell") {
        Some(_) => number(0),
        None => map(0),
    };
    plan.state.iter().map(field).collect()
}

fn segments(fields: &[Field]) -> Vec<Vec<Field>> {
    let first = match fields.len() % SEGMENT {
        0 => SEGMENT,
        remainder => remainder,
    };
    let (first, later) = fields.split_at(first);
    let mut segments = vec![first.to_vec()];
    segments.extend(later.chunks(SEGMENT).map(<[Field]>::to_vec));
    segments
}

fn root(segments: Vec<Vec<Field>>) -> ChargedState<Db> {
    let mut segments: Vec<_> = segments
        .into_iter()
        .map(|fields| StateValue::Array(fields.into()))
        .collect();
    ChargedState::new(match segments.len() {
        1 => segments.remove(0),
        _ => join_root(segments),
    })
}

#[test]
fn a_call_may_change_typed_cells_and_maps_in_every_segment() {
    for (total, shift) in TOTALS.into_iter().flat_map(|n| [(n, 0), (n, 1), (n, 2)]) {
        let plan = plan(total, shift);
        let fields = fields(&plan);
        let deployed = ChargedState::new(join_root(fields.clone()));
        assert_eq!(root(segments(&fields)), deployed);
        let check = |index: usize, value: Field| {
            let mut fields = fields.clone();
            fields[index] = value;
            check_staged_storage(&plan, &deployed, &ChargedState::new(join_root(fields)))
        };
        for index in [0, total / 2, total - 1] {
            let declaration = &plan.state[index];
            let place = format!("field {index} of {total}, shift {shift}");
            let name = &declaration.name;
            if declaration.sealed {
                let reason = "entrypoint changed sealed state cell";
                refused_in(&place, check(index, number(14)), reason);
            } else if declaration.kind.get("cell").is_some() {
                check(index, number(14)).unwrap_or_else(|error| panic!("{place}: {error}"));
                let reason = format!("cell {name} holds no value of its type");
                refused_in(&place, check(index, number(256)), &reason);
                refused_in(&place, check(index, map(0)), &reason);
            } else {
                let reason = format!("field {name} is not a map");
                check(index, map(1)).unwrap();
                refused_in(&place, check(index, number(14)), &reason);
            }
        }
    }
}

#[test]
fn a_segment_with_another_number_of_fields_is_refused() {
    for total in TOTALS {
        let plan = plan(total, 0);
        let deployed = segments(&fields(&plan));
        let last = deployed.len() - 1;
        let check = |segments: Vec<Vec<Field>>| {
            check_staged_storage(&plan, &root(deployed.clone()), &root(segments))
        };
        check(deployed.clone()).unwrap();
        for place in [0, last / 2, last] {
            let entries = deployed[place].len();
            let count =
                |found: usize| format!("contract state root has {found} entries, not {entries}");
            let mut missing = deployed.clone();
            missing[place].pop();
            refused_in(
                format!("segment {place} of {total} fields"),
                check(missing),
                &count(entries - 1),
            );
            let mut extra = deployed.clone();
            extra[place].push(number(0));
            refused_in(
                format!("segment {place} of {total} fields"),
                check(extra),
                &count(entries + 1),
            );
        }
        for from in [0, last / 2, last.saturating_sub(1)] {
            if last == 0 {
                continue;
            }
            let mut moved = deployed.clone();
            let field = moved[from].pop().unwrap();
            moved[from + 1].insert(0, field);
            let entries = deployed[from].len();
            let reason = format!(
                "contract state root has {} entries, not {entries}",
                entries - 1
            );
            refused_in(
                format!("segment {from} of {total} fields"),
                check(moved),
                &reason,
            );
        }
    }
}

#[test]
fn a_flat_root_of_a_wide_contract_is_refused() {
    let plan = plan(16, 0);
    let deployed = ChargedState::new(join_root(fields(&plan)));
    let flat = ChargedState::new(StateValue::Array(fields(&plan).into()));
    refused_in(
        "flat",
        check_staged_storage(&plan, &deployed, &flat),
        "contract state root has 16 entries, not 2",
    );
}

#[test]
fn the_marker_of_opaque_bytes_must_stay() {
    let mut plan = plan(14, 0);
    plan.state[3].kind = serde_json::json!({"cell": "OpaqueBytes"});
    plan.opaque_bytes_codec = Some(crate::ledger_schema::key_codec::OPAQUE_BYTES_CODEC.into());
    let mut values = fields(&plan);
    let bytes = |bytes: &[u8]| {
        let value = crate::Value::OpaqueBytes(bytes.to_vec());
        StateValue::Cell(Sp::new(
            crate::value::encoding::aligned_opaque_bytes(&value).unwrap(),
        ))
    };
    values[3] = bytes(&[0]);
    values.push(crate::ledger_schema::key_codec::opaque_bytes_marker_cell());
    let state = |fields: &[Field]| ChargedState::new(StateValue::Array(fields.to_vec().into()));
    let deployed = state(&values);
    let check = |fields: &[Field]| check_staged_storage(&plan, &deployed, &state(fields));
    let mut called = values.clone();
    called[0] = number(14);
    called[3] = bytes(&[0, 255]);
    check(&called).unwrap();
    let mut changed = called.clone();
    changed[14] = number(0);
    refused_in(
        "changed",
        check(&changed),
        "opaque byte state codec marker mismatch",
    );
    called.pop();
    refused_in(
        "missing",
        check(&called),
        "contract state root has 14 entries, not 15",
    );
}

#[test]
fn review_map_writes_survive_replacement_without_accepting_invalid_cells() {
    let plan = plan(3, 0);
    let mut values = fields(&plan);
    let deployed = ChargedState::new(join_root(values.clone()));
    values[2] = map(2);
    check_staged_storage(
        &plan,
        &deployed,
        &ChargedState::new(join_root(values.clone())),
    )
    .unwrap();
    for (key, value) in [(1u8.into(), number(256)), (256u16.into(), number(1))] {
        values[2] = StateValue::Map(HashMap::new().insert(key, value));
        refused_in(
            "map entry",
            check_staged_storage(
                &plan,
                &deployed,
                &ChargedState::new(join_root(values.clone())),
            ),
            "unsigned value outside declared type",
        );
    }
}

#[test]
fn review_coin_movements_keep_authority_and_operations_bound() {
    use base_crypto::hash::HashOutput;
    use coin_structure::coin::{TokenType, UnshieldedTokenType};
    let original = ContractState::<Db>::default();
    let mut current = original.clone();
    let token = TokenType::Unshielded(UnshieldedTokenType(HashOutput([1; 32])));
    current.balance = current.balance.insert(token, 91);
    assert!(matches_staged_identity(&current, &original));
    current.maintenance_authority.counter += 1;
    assert!(!matches_staged_identity(&current, &original));
}
