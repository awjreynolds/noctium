use anyhow::Result;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use onchain_runtime::state::CELL_BOUND;
use serialize::Serializable;
use std::fmt;

const COMPRESSED_HEADERS: usize = 4;
const END_MARK: usize = 1;
const LONGEST_TEXT: usize = CELL_BOUND - COMPRESSED_HEADERS;
const LONGEST_OPAQUE_BYTES: usize = LONGEST_TEXT - END_MARK;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OversizedCell {
    field: Option<String>,
    bytes: usize,
    limit: usize,
}

impl OversizedCell {
    pub(crate) fn within(field: &str, error: &anyhow::Error) -> Option<Self> {
        let mut oversized = error.downcast_ref::<Self>()?.clone();
        oversized.field.get_or_insert_with(|| field.into());
        Some(oversized)
    }
}

impl fmt::Display for OversizedCell {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let field = self.field.as_deref().unwrap_or("the value");
        let Self { bytes, limit, .. } = self;
        write!(
            formatter,
            "{field} has {bytes} bytes, the limit is {limit} bytes"
        )
    }
}

impl std::error::Error for OversizedCell {}

fn fit(bytes: usize, limit: usize) -> Result<()> {
    if bytes > limit {
        return Err(OversizedCell {
            field: None,
            bytes,
            limit,
        }
        .into());
    }
    Ok(())
}

pub(crate) fn fit_text(bytes: usize) -> Result<()> {
    fit(bytes, LONGEST_TEXT)
}

pub(crate) fn fit_opaque_bytes(bytes: usize) -> Result<()> {
    fit(bytes, LONGEST_OPAQUE_BYTES)
}

pub(crate) fn compressed_cell(atom: ValueAtom) -> AlignedValue {
    AlignedValue {
        value: FabValue(vec![atom]),
        alignment: Alignment::singleton(AlignmentAtom::Compress),
    }
}

pub(crate) fn fit_joined(value: &AlignedValue) -> Result<()> {
    let bytes: usize = value.value.0.iter().map(|atom| atom.0.len()).sum();
    let limit = (bytes + CELL_BOUND).saturating_sub(value.serialized_size());
    fit(bytes, limit)
}

pub(crate) fn in_field<T>(field: &str, result: Result<T>) -> Result<T> {
    result.map_err(|error| match error.downcast::<OversizedCell>() {
        Ok(oversized) if oversized.field.is_none() => OversizedCell {
            field: Some(field.into()),
            ..oversized
        }
        .into(),
        Ok(named) => named.into(),
        Err(error) => error,
    })
}

pub fn size_or(error: &anyhow::Error, other: &str) -> String {
    error
        .downcast_ref::<OversizedCell>()
        .map_or_else(|| other.into(), ToString::to_string)
}

pub fn refusal_reason(error: &anyhow::Error) -> String {
    size_or(error, &error.to_string())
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

    fn too_long(bytes: usize, limit: usize) -> String {
        format!("has {bytes} bytes, the limit is {limit} bytes")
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
    fn a_size_is_named_and_another_fault_keeps_its_text() {
        let long = in_field("note", fit_text(LONGEST_TEXT + 1))
            .unwrap_err()
            .context("outer");
        let named = "note has 32765 bytes, the limit is 32764 bytes";
        assert_eq!(size_or(&long, "unknown"), named);
        assert_eq!(refusal_reason(&long), named);
        let other = anyhow::anyhow!("other");
        assert_eq!(size_or(&other, "unknown"), "unknown");
        assert_eq!(refusal_reason(&other), "other");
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
    fn the_accepted_sizes_end_at_the_bound_of_the_pinned_ledger() {
        for atoms in [
            vec![LONGEST_TEXT - 1],
            vec![LONGEST_TEXT],
            vec![16_380, 16_378],
        ] {
            fit_joined(&unchecked(&atoms)).unwrap();
            read_back(unchecked(&atoms)).unwrap();
        }
        for atoms in [vec![LONGEST_TEXT + 1], vec![16_380, 16_379]] {
            refused(fit_joined(&unchecked(&atoms)), "the limit is");
            refused(
                read_back(unchecked(&atoms)),
                "Cell exceeded maximum bound of 32768",
            );
        }
    }

    #[test]
    fn a_text_is_accepted_up_to_the_last_byte_of_a_cell() {
        for length in [LONGEST_TEXT - 1, LONGEST_TEXT] {
            let cell = aligned_storage_cell(&letters(length)).unwrap();
            let read = decode_state_cell(&cell, "OpaqueString", "compress").unwrap();
            assert_eq!(read, letters(length));
        }
        for length in [LONGEST_TEXT + 1, 524_288, 1_048_577] {
            refused(
                aligned_storage_cell(&letters(length)),
                &too_long(length, LONGEST_TEXT),
            );
        }
    }

    #[test]
    fn a_multibyte_text_counts_its_bytes() {
        let longest = "é".repeat(LONGEST_TEXT / 2);
        assert_eq!(longest.len(), LONGEST_TEXT);
        let value = input_value("OpaqueString", &text(&longest)).unwrap();
        read_back(aligned_storage_cell(&value).unwrap()).unwrap();
        refused(
            input_value("OpaqueString", &text(&format!("{longest}é"))),
            &too_long(LONGEST_TEXT + 2, LONGEST_TEXT),
        );
    }

    #[test]
    fn opaque_bytes_count_their_end_mark() {
        let longest = LONGEST_TEXT - 1;
        let bytes = |length| Value::OpaqueBytes(vec![0; length]);
        read_back(aligned_storage_cell(&bytes(longest)).unwrap()).unwrap();
        for refusal in [
            aligned_storage_cell(&bytes(longest + 1)).map(|_| ()),
            input_value("OpaqueBytes", &marked(longest + 1)).map(|_| ()),
        ] {
            refused(refusal, &too_long(longest + 1, longest));
        }
    }

    fn marked(length: usize) -> Json {
        json!({"kind":"opaqueBytes", "values":vec![7; length]})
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
            &format!("record {{left, right}} {}", too_long(32_759, 32_758)),
        );
    }

    fn marks() -> Plan {
        serde_json::from_value(json!({
            "schemaVersion":2, "target":crate::profile::NAME,
            "targetProfile":crate::profile::target_json(), "entrypoint":"find",
            "opaqueBytesCodec":"compact-key-v1",
            "circuit":{"inputs":[],"outputs":[],"sharedBindings":[]},
            "state":[{"name":"marks",
                "kind":{"map":["OpaqueBytes","UIntRange<18446744073709551616>"]}}],
            "operations":[],"reads":[],
            "constructor":{"parameters":[{"name":"tag","type":"OpaqueBytes"}],
                "initializers":[],
                "mapInserts":[{"state":"marks","key":{"tag":"reference","name":"tag"},
                    "value":{"tag":"uint","maximum":"18446744073709551615","value":"7"}}]}
        }))
        .unwrap()
    }

    #[test]
    fn replay_refuses_a_state_with_opaque_byte_keys() {
        for key in [vec![7], vec![7, 0]] {
            let entries = json!([[{"kind":"opaqueBytes", "values":key}, "7"]]);
            let fields = BTreeMap::from([("marks".to_owned(), entries)]);
            refused(
                replay_state(&marks(), &fields),
                "unsupported replay: opaque bytes",
            );
        }
    }

    #[test]
    fn a_constructor_map_key_above_a_cell_is_never_deployed() {
        let marks = marks();
        let deploy = |length| {
            let arguments = BTreeMap::from([("tag".to_owned(), marked(length))]);
            crate::constructor::deployment_state(&marks, &arguments)
        };
        let longest = LONGEST_TEXT - 1;
        deploy(longest).unwrap();
        for length in [longest + 1, 524_287, 524_288] {
            assert_eq!(
                deploy(length).unwrap_err().to_string(),
                format!("tag {}", too_long(length, longest))
            );
        }
    }

    #[test]
    fn every_way_in_names_the_field_before_anything_is_built() {
        let plan = plan();
        let long = "a".repeat(LONGEST_TEXT + 1);
        let longest = "a".repeat(LONGEST_TEXT);
        let one = |name: &str, value: Json| BTreeMap::from([(name.to_owned(), value)]);
        let titled = format!("title {}", too_long(LONGEST_TEXT + 1, LONGEST_TEXT));
        let noted = format!("note {}", too_long(LONGEST_TEXT + 1, LONGEST_TEXT));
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
            (
                call(&long),
                &format!("next {}", too_long(LONGEST_TEXT + 1, LONGEST_TEXT)),
            ),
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
        let oversized = in_field("next", fit_text(LONGEST_TEXT + 1));
        let error = oversized.unwrap_err().context("preparation");
        assert_eq!(
            refusal_reason(&error),
            format!("next {}", too_long(LONGEST_TEXT + 1, LONGEST_TEXT))
        );
        let other = anyhow::anyhow!("cause").context("inputs");
        assert_eq!(refusal_reason(&other), "inputs");
    }
}
