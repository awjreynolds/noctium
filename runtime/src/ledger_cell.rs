use anyhow::Result;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use onchain_runtime::state::CELL_BOUND;
use serialize::Serializable;
use std::fmt;

#[derive(Debug)]
pub struct OversizedCell {
    field: Option<String>,
    size: usize,
}

impl fmt::Display for OversizedCell {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let field = self.field.as_deref().unwrap_or("the value");
        write!(
            formatter,
            "{field} takes {} bytes in a ledger cell, the limit is {CELL_BOUND} bytes",
            self.size
        )
    }
}

impl std::error::Error for OversizedCell {}

pub(crate) fn fit_ledger_cell(value: AlignedValue) -> Result<AlignedValue> {
    let size = value.serialized_size();
    if size > CELL_BOUND {
        return Err(OversizedCell { field: None, size }.into());
    }
    Ok(value)
}

pub(crate) fn compressed_cell(atom: ValueAtom) -> Result<AlignedValue> {
    fit_ledger_cell(AlignedValue {
        value: FabValue(vec![atom]),
        alignment: Alignment::singleton(AlignmentAtom::Compress),
    })
}

pub(crate) fn in_field<T>(field: &str, result: Result<T>) -> Result<T> {
    result.map_err(|error| match error.downcast::<OversizedCell>() {
        Ok(OversizedCell { field: None, size }) => OversizedCell {
            field: Some(field.into()),
            size,
        }
        .into(),
        Ok(named) => named.into(),
        Err(error) => error,
    })
}

pub fn refusal_reason(error: &anyhow::Error) -> String {
    error
        .downcast_ref::<OversizedCell>()
        .map_or_else(|| error.to_string(), ToString::to_string)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ledger_schema::record_values::aligned_record_value;
    use crate::ledger_schema::records::{CheckedRecordSchema, RecordField};
    use crate::refusal::refused;
    use crate::value::encoding::{aligned_storage_cell, decode_state_cell};
    use crate::value::input_value;
    use crate::{
        Db, Plan, ScalarType, Value, construct_state, create_state, prepare, replay_state,
    };
    use ledger::structure::INITIAL_PARAMETERS;
    use onchain_runtime::state::{ChargedState, ContractState, StateValue};
    use serde_json::{Value as Json, json};
    use serialize::{tagged_deserialize, tagged_serialize};
    use std::collections::BTreeMap;
    use storage::arena::Sp;

    const TEXT_HEADERS: usize = 4;
    const LONGEST_TEXT: usize = CELL_BOUND - TEXT_HEADERS;

    fn read_back(value: AlignedValue) -> std::io::Result<()> {
        let contract = ContractState::<Db> {
            data: ChargedState::new(StateValue::Cell(Sp::new(value))),
            ..Default::default()
        };
        let mut bytes = Vec::new();
        tagged_serialize(&contract, &mut bytes)?;
        tagged_deserialize::<ContractState<Db>>(bytes.as_slice()).map(|_| ())
    }

    fn unchecked(atoms: &[usize]) -> AlignedValue {
        let parts: Vec<_> = atoms
            .iter()
            .map(|length| AlignedValue {
                value: FabValue(vec![ValueAtom(vec![b'a'; *length])]),
                alignment: Alignment::singleton(AlignmentAtom::Compress),
            })
            .collect();
        AlignedValue::concat(parts.iter())
    }

    fn text(value: &str) -> Json {
        json!({"kind":"opaqueString", "value":value})
    }

    fn letters(length: usize) -> Value {
        Value::OpaqueString("a".repeat(length))
    }

    fn taken(size: usize) -> String {
        format!("takes {size} bytes in a ledger cell, the limit is {CELL_BOUND} bytes")
    }

    fn plan() -> Plan {
        serde_json::from_value(json!({
            "schemaVersion":2, "target":crate::profile::NAME,
            "targetProfile":crate::profile::target_json(), "entrypoint":"store",
            "circuit":{"inputs":[{"name":"next","type":"OpaqueString","visibility":"public"}],
                "outputs":[],"sharedBindings":[]},
            "state":[{"name":"note","kind":{"opaqueString":true}}],
            "operations":[],"reads":[],
            "constructor":{"parameters":[{"name":"title","type":"OpaqueString"}],
                "initializers":[{"state":"note","type":"OpaqueString",
                    "value":{"kind":"opaqueStringParameter","name":"title"}}]}
        }))
        .unwrap()
    }

    #[test]
    fn the_compiler_has_the_bound_of_the_pinned_ledger() {
        let limits = include_str!("../../Noctium/Limits.lean");
        let stated: Vec<usize> = limits
            .lines()
            .filter_map(|line| line.strip_prefix("def maxCellBytes : Nat := "))
            .map(|number| number.replace('_', "").parse().unwrap())
            .collect();
        assert_eq!(stated, [CELL_BOUND]);
    }

    #[test]
    fn the_pinned_ledger_reads_back_exactly_the_accepted_sizes() {
        for atoms in [
            vec![LONGEST_TEXT - 1],
            vec![LONGEST_TEXT],
            vec![LONGEST_TEXT + 1],
            vec![16_380, 16_378],
            vec![16_380, 16_379],
        ] {
            let accepted = fit_ledger_cell(unchecked(&atoms)).is_ok();
            assert_eq!(read_back(unchecked(&atoms)).is_ok(), accepted, "{atoms:?}");
        }
    }

    #[test]
    fn a_text_is_accepted_up_to_the_last_byte_of_a_cell() {
        for length in [LONGEST_TEXT - 1, LONGEST_TEXT] {
            let cell = aligned_storage_cell(&letters(length)).unwrap();
            let read = decode_state_cell(&cell, "OpaqueString", "compress").unwrap();
            assert_eq!(read, letters(length));
        }
        refused(
            aligned_storage_cell(&letters(LONGEST_TEXT + 1)),
            &taken(CELL_BOUND + 1),
        );
    }

    #[test]
    fn a_multibyte_text_counts_its_bytes() {
        let longest = "é".repeat(LONGEST_TEXT / 2);
        assert_eq!(longest.len(), LONGEST_TEXT);
        let value = input_value("OpaqueString", &text(&longest)).unwrap();
        read_back(aligned_storage_cell(&value).unwrap()).unwrap();
        refused(
            input_value("OpaqueString", &text(&format!("{longest}é"))),
            &taken(CELL_BOUND + 2),
        );
    }

    #[test]
    fn opaque_bytes_count_their_end_mark() {
        let bytes = |length| Value::OpaqueBytes(vec![0; length]);
        let longest = aligned_storage_cell(&bytes(LONGEST_TEXT - 1)).unwrap();
        read_back(longest).unwrap();
        refused(
            aligned_storage_cell(&bytes(LONGEST_TEXT)),
            &taken(CELL_BOUND + 1),
        );
        refused(
            input_value(
                "OpaqueBytes",
                &json!({"kind":"opaqueBytes", "values":vec![0; LONGEST_TEXT]}),
            ),
            &taken(CELL_BOUND + 1),
        );
    }

    #[test]
    fn a_record_counts_all_its_fields() {
        let field = |name: &str| RecordField {
            name: Some(name.into()),
            ty: ScalarType::OpaqueString,
        };
        let schema = CheckedRecordSchema {
            fields: vec![field("left"), field("right")],
            aggregate: None,
        };
        let record = |left, right| aligned_record_value(&schema, &[letters(left), letters(right)]);
        read_back(record(16_380, 16_378).unwrap()).unwrap();
        refused(
            record(16_380, 16_379),
            &format!("record {{left, right}} {}", taken(CELL_BOUND + 1)),
        );
    }

    #[test]
    fn every_way_in_names_the_field_before_anything_is_built() {
        let plan = plan();
        let long = "a".repeat(LONGEST_TEXT + 1);
        let longest = "a".repeat(LONGEST_TEXT);
        let one = |name: &str, value: Json| BTreeMap::from([(name.to_owned(), value)]);
        let titled = format!("title {}", taken(CELL_BOUND + 1));
        let noted = format!("note {}", taken(CELL_BOUND + 1));
        let state = construct_state(&plan, &one("title", json!(longest))).unwrap();
        let call = |value: &str| {
            prepare(
                &plan,
                &one("next", text(value)),
                &state,
                &INITIAL_PARAMETERS,
                Default::default(),
            )
            .map(|_| ())
        };
        call(&longest).unwrap();
        for (refusal, expected) in [
            (
                construct_state(&plan, &one("title", json!(long))).map(|_| ()),
                &titled,
            ),
            (
                create_state(&plan, &one("note", json!(long))).map(|_| ()),
                &noted,
            ),
            (call(&long), &format!("next {}", taken(CELL_BOUND + 1))),
        ] {
            assert_eq!(refusal.unwrap_err().to_string(), *expected);
        }
        let mut cell = plan.clone();
        cell.state[0].kind = json!({"cell":"OpaqueString"});
        assert_eq!(
            replay_state(&cell, &one("note", text(&long)))
                .unwrap_err()
                .to_string(),
            noted
        );
    }

    #[test]
    fn a_reason_keeps_the_size_below_later_context() {
        let oversized = in_field("next", fit_ledger_cell(unchecked(&[LONGEST_TEXT + 1])));
        let error = oversized.unwrap_err().context("preparation");
        assert_eq!(
            refusal_reason(&error),
            format!("next {}", taken(CELL_BOUND + 1))
        );
        let other = anyhow::anyhow!("cause").context("inputs");
        assert_eq!(refusal_reason(&other), "inputs");
    }
}
