use super::*;

type Shape = (&'static str, &'static str, &'static [(&'static str, usize)]);

const SHAPES: [Shape; 13] = [
    (
        "memo",
        "Bytes<32>",
        &[("memo_call_chunk_0", 1), ("memo_call_chunk_1", 31)],
    ),
    (
        "memo_call_chunk_0",
        "Bytes<3>",
        &[("memo_call_chunk_0_call_chunk_0", 3)],
    ),
    (
        "memo_call_chunk_3",
        "UIntRange<256>",
        &[("memo_call_chunk_3", 0)],
    ),
    ("low", "Bytes<31>", &[("low_call_chunk_0", 31)]),
    (
        "long",
        "Bytes<64>",
        &[
            ("long_call_chunk_0", 2),
            ("long_call_chunk_1", 31),
            ("long_call_chunk_2", 31),
        ],
    ),
    ("empty", "Bytes<0>", &[]),
    ("flag", "Bool", &[("flag", 0)]),
    ("field", "Native", &[("field", 0)]),
    ("point", "JubjubPoint", &[("point_x", 0), ("point_y", 0)]),
    ("scalar", "JubjubScalar", &[("scalar", 0)]),
    ("base", "Secp256k1Base", &[("base", 0)]),
    ("text", "OpaqueString", &[("text", 0)]),
    ("blob", "OpaqueBytes", &[("blob", 0)]),
];

fn inputs(rows: &[(&str, &str)]) -> Vec<Input> {
    rows.iter()
        .map(|(name, ty)| Input {
            name: (*name).into(),
            ty: (*ty).into(),
            visibility: "private".into(),
        })
        .collect()
}

#[test]
fn each_argument_wire_has_the_owner_and_width_of_its_type() {
    let rows: Vec<_> = SHAPES.iter().map(|(name, ty, _)| (*name, *ty)).collect();
    let inputs = inputs(&rows);
    for (name, ty, wires) in SHAPES {
        let ty = ScalarType::parse(ty).unwrap();
        let expected: Vec<_> = wires.iter().map(|(wire, _)| (*wire).to_owned()).collect();
        assert_eq!(names(name, &ty, Tape::Argument), expected);
        for (wire, _) in wires {
            let found = owner(&inputs, wire, Tape::Argument).unwrap().unwrap();
            assert_eq!(found.name, name, "{wire}");
        }
        if let Some(length) = ty.bytes_length() {
            let widths: Vec<_> = wires.iter().map(|(_, width)| *width).collect();
            assert_eq!(byte_widths(name, length, wires.len()).unwrap(), widths);
        }
    }
    assert!(
        owner(&inputs, "memo_call_chunk_2", Tape::Argument)
            .unwrap()
            .is_none()
    );
}

#[test]
fn a_private_byte_wire_belongs_to_the_byte_value_and_not_to_a_similar_name() {
    let inputs = inputs(&[("code", "Bytes<3>"), ("code_byte_0", "Bytes<3>")]);
    for (wire, name) in [
        ("code_byte_0", "code"),
        ("code_byte_0_byte_2", "code_byte_0"),
    ] {
        assert_eq!(
            owner(&inputs, wire, Tape::Private).unwrap().unwrap().name,
            name
        );
    }
}

#[test]
fn a_shared_wire_name_and_a_wrong_wire_count_are_refused() {
    let inputs = inputs(&[("code", "Bytes<3>"), ("code_byte_0", "Bool")]);
    let refusal = |result: Result<()>| result.unwrap_err().to_string();
    assert_eq!(
        refusal(owner(&inputs, "code_byte_0", Tape::Private).map(drop)),
        "two inputs own wire 'code_byte_0'"
    );
    for (length, count) in [(3, 2), (64, 2)] {
        assert_eq!(
            refusal(byte_widths("code", length, count).map(drop)),
            format!("'code' has {count} wires for {length} bytes")
        );
    }
}

#[test]
fn only_a_type_with_one_value_has_nothing_to_change() {
    for (ty, one) in [
        ("Bytes<0>", true),
        ("UIntRange<1>", true),
        ("Bytes<1>", false),
        ("UIntRange<2>", false),
        ("Bool", false),
        ("Native", false),
        ("JubjubPoint", false),
    ] {
        assert_eq!(has_one_value(&ScalarType::parse(ty).unwrap()), one, "{ty}");
    }
}

#[test]
fn only_a_read_without_any_use_beside_its_activity_mask_is_unused() {
    let guarded = serde_json::json!([
        {"op": "public_input", "guard": "%on", "output": "%input_caller"},
        {"op": "cond_select", "bit": "%on", "a": "%input_caller", "b": "0x00", "output": "%v0"},
        {"op": "test_eq", "a": "%input_caller", "b": "%v0", "output": "%v1"},
        {"op": "assert", "cond": "%v1"}
    ]);
    let found = |steps: &serde_json::Value| unused_reads(steps).contains("caller");
    assert!(found(&guarded));
    assert!(found(&serde_json::json!([guarded[0]])));
    for (step, field, value) in [
        (1, "bit", "%off"),
        (1, "op", "add"),
        (1, "b", "0x01"),
        (2, "op", "less_than"),
        (2, "b", "%v9"),
        (3, "op", "constrain_eq"),
        (3, "cond", "%v0"),
    ] {
        let mut changed = guarded.clone();
        changed[step][field] = value.into();
        assert!(!found(&changed), "{step} {field}");
    }
    for name in ["%input_caller", "%v0", "%v1"] {
        let mut used = guarded.clone();
        used.as_array_mut()
            .unwrap()
            .push(serde_json::json!({"op": "assert", "cond": name}));
        assert!(!found(&used), "{name}");
    }
}
