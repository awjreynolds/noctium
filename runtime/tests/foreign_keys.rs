#[path = "common/exact.rs"]
mod exact;
use noctium_runtime::{
    Db, Expr, Instruction, Plan, Value, check,
    foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue},
    load_circuit,
    merkle::merkle_tree_at,
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, path::PathBuf};

const BASE: ForeignType = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Base);
const SCALAR: ForeignType = ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Scalar);
const POINT: ForeignType = ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Point);
const SECP_POINT: ForeignType = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Point);

fn artifacts() -> PathBuf {
    std::env::var_os("NOCTIUM_FOREIGN_KEY_ARTIFACTS")
        .map(PathBuf::from)
        .expect("set NOCTIUM_FOREIGN_KEY_ARTIFACTS to fresh compiler outputs")
}

fn number(ty: ForeignType, digits: &[(usize, u8)]) -> ForeignValue {
    let mut bytes = vec![0; ty.byte_len()];
    for (position, digit) in digits {
        bytes[*position] = *digit;
    }
    ForeignValue::from_bytes(ty, &bytes).unwrap()
}

fn generator(ty: ForeignType, compressed: &str) -> ForeignValue {
    ForeignValue::from_bytes(ty, &hex::decode(compressed).unwrap()).unwrap()
}

fn assert_compact_state(state: &ChargedState<Db>, name: &str) {
    let recorded: Json =
        serde_json::from_str(include_str!("fixtures/foreign-keys/compact.json")).unwrap();
    let snapshot = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&snapshot, &mut bytes).unwrap();
    assert_eq!(
        json!(hex::encode(bytes)),
        recorded["states"][name],
        "{name}"
    );
}

fn inputs(
    owner: u64,
    keys: &[ForeignValue; 4],
    amount: u64,
    leaf: u8,
    removing: bool,
) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("owner".into(), json!(owner.to_string())),
        (
            "baseKey".into(),
            Value::Foreign(keys[0].clone()).public_json(),
        ),
        (
            "scalarKey".into(),
            Value::Foreign(keys[1].clone()).public_json(),
        ),
        (
            "pointKey".into(),
            Value::Foreign(keys[2].clone()).public_json(),
        ),
        (
            "secpKey".into(),
            Value::Foreign(keys[3].clone()).public_json(),
        ),
        ("amount".into(), json!(amount.to_string())),
        (
            "leafHash".into(),
            json!({"kind":"bytes", "values":vec![leaf; 32]}),
        ),
        ("removing".into(), json!(removing)),
    ])
}

#[test]
#[ignore = "requires fresh compiler outputs in NOCTIUM_FOREIGN_KEY_ARTIFACTS"]
fn foreign_keys_work_in_maps_sets_nested_paths_and_merkle_reads() {
    let directory = artifacts();
    let plan: Plan = serde_json::from_slice(
        &std::fs::read(directory.join("ForeignKeys.update.impact.json")).unwrap(),
    )
    .unwrap();
    let circuit = load_circuit(
        std::fs::read(directory.join("ForeignKeys.update.zkir"))
            .unwrap()
            .as_slice(),
    )
    .unwrap();
    let first = [
        number(BASE, &[(0, 5)]),
        number(SCALAR, &[(0, 3)]),
        ForeignValue::zero(POINT).unwrap(),
        ForeignValue::zero(SECP_POINT).unwrap(),
    ];
    let second = [
        number(BASE, &[(1, 9), (25, 3)]),
        number(SCALAR, &[(1, 6), (27, 2)]),
        generator(POINT, &format!("58{}", "66".repeat(31))),
        generator(
            SECP_POINT,
            "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798",
        ),
    ];
    let mut state = noctium_runtime::constructor::construct_state(&plan, &BTreeMap::new()).unwrap();
    assert_compact_state(&state, "initial");
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();

    for (name, keys, amount, leaf, removing, before, after) in [
        ("first", &first, 10, 0xa1, false, false, true),
        ("second", &second, 5120, 0xb2, false, false, true),
        ("removed", &first, 30, 0xc3, true, true, false),
    ] {
        let execution = prepare(
            &plan,
            &inputs(7, keys, amount, leaf, removing),
            &state,
            parameters,
            address,
        )
        .unwrap();
        assert_eq!(
            check(&execution, &circuit).unwrap(),
            execution.activity_schedule
        );
        let returns = execution.returns_json();
        assert_eq!(returns["baseExisted"], json!(before));
        assert_eq!(returns["baseExists"], json!(after));
        assert_eq!(returns["scalarMapExisted"], json!(before));
        assert_eq!(returns["scalarMapExists"], json!(after));
        assert_eq!(returns["pointMapExisted"], json!(before));
        assert_eq!(returns["pointMapExists"], json!(after));
        assert_eq!(returns["secpMapExisted"], json!(before));
        assert_eq!(returns["secpMapExists"], json!(after));
        assert_eq!(returns["pointExisted"], json!(before));
        assert_eq!(returns["pointExists"], json!(after));
        assert_eq!(returns["scalarExisted"], json!(before));
        assert_eq!(returns["scalarExists"], json!(after));
        assert_eq!(returns["groupedPointExisted"], json!(before));
        assert_eq!(returns["groupedPointExists"], json!(after));
        assert_eq!(
            returns["baseBeforeValue"],
            json!(if before { "10" } else { "0" })
        );
        assert_eq!(
            returns["baseValue"],
            json!(if after {
                amount.to_string()
            } else {
                "0".into()
            })
        );
        state = execution.after.state;
        assert_compact_state(&state, name);
    }

    let first_tree = merkle_tree_at(
        &plan.state,
        &state,
        "claimTrees",
        &[Value::Foreign(first[3].clone())],
    )
    .unwrap();
    let second_tree = merkle_tree_at(
        &plan.state,
        &state,
        "claimTrees",
        &[Value::Foreign(second[3].clone())],
    )
    .unwrap();
    let first_view = first_tree.view().unwrap();
    let second_view = second_tree.view().unwrap();
    assert_eq!(first_view.first_free, 2);
    assert_eq!(second_view.first_free, 1);
    assert_eq!(
        first_tree.prehashed_path(0, [0xa1; 32]).unwrap().root(),
        first_view.root
    );
    assert_eq!(
        second_tree.prehashed_path(0, [0xb2; 32]).unwrap().root(),
        second_view.root
    );
    exact::refused(
        merkle_tree_at(
            &plan.state,
            &state,
            "claimTrees",
            &[Value::Foreign(first[1].clone())],
        ),
        "ledger path key type mismatch",
    );

    let mut wrong_key_type = plan.clone();
    let projections = wrong_key_type
        .operations
        .iter_mut()
        .find_map(|instruction| {
            let instruction = match instruction {
                Instruction::Guarded { operation, .. } => operation.as_mut(),
                instruction => instruction,
            };
            match instruction {
                Instruction::PushFields {
                    storage: false,
                    expressions,
                    schema,
                } if schema.as_str() == Some("Secp256k1Base") => Some(expressions),
                _ => None,
            }
        })
        .expect("fixture has a typed Base key push");
    for projection in projections {
        let Expr::ForeignEncodedField { value, .. } = projection else {
            panic!("expected a foreign key projection");
        };
        **value = Expr::Reference {
            name: "scalarKey".into(),
        };
    }
    let error = prepare(
        &wrong_key_type,
        &inputs(7, &first, 10, 0xa1, false),
        &state,
        parameters,
        address,
    )
    .err()
    .expect("equal-width foreign key types must stay distinct");
    assert!(format!("{error:#}").contains("map key type mismatch"));
}
