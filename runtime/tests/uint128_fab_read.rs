#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;

use anyhow::Result;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, ValueAtom};
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Expr, Instruction, Plan, Program, check, constructor::construct_state, create_state,
    field_value, load_circuit, prepare,
};
use onchain_runtime::{
    context::QueryContext,
    error::TranscriptRejected,
    ops::Op,
    state::{ChargedState, StateValue},
    vm_error::OnchainProgramError,
};
use refusal::refused;
use serde_json::json;
use serialize::Serializable;
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use storage::arena::Sp;
use transient_crypto::{curve::Fr, fab::AlignmentExt};

#[test]
#[expect(
    clippy::result_large_err,
    reason = "Match the exact upstream transcript rejection in the test"
)]
fn ledger_popeq_binds_the_full_uint128_atom() {
    let max_uint = Fr::from(u128::MAX);
    let oversized_uint = max_uint + Fr::from(1u64);
    let expected = AlignedValue::from(u128::MAX);
    assert_eq!(
        expected.alignment.parse_field_repr(&[max_uint]),
        Some(expected.clone())
    );
    assert!(
        expected
            .alignment
            .parse_field_repr(&[oversized_uint])
            .is_none()
    );

    let program: Program = vec![
        Op::Dup { n: 0 },
        Op::Popeq {
            cached: false,
            result: expected.clone(),
        },
    ];
    let check = |value| {
        let state = ChargedState::<Db>::new(StateValue::Cell(Sp::new(value)));
        QueryContext::new(state, ContractAddress::default()).query(
            &program,
            None,
            &INITIAL_PARAMETERS.cost_model.runtime_cost_model,
        )
    };
    assert!(check(expected).is_ok());
    for invalid in [field_value(max_uint), field_value(oversized_uint)] {
        assert!(matches!(
            check(invalid),
            Err(TranscriptRejected::Execution(
                OnchainProgramError::ReadMismatch { .. }
            ))
        ));
    }
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_BYTE_ALIGNED_UINT128_CELL_DIR"]
fn source_uint128_cell_uses_one_sixteen_byte_atom() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_BYTE_ALIGNED_UINT128_CELL_DIR")?);
    let stem = "ByteAlignedUInt128Cell.update";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
    assert_eq!(plan.state[0].name, "totalSupply");
    assert_eq!(plan.state[1].name, "ordinary");
    assert_eq!(plan.state[0].kind, plan.state[1].kind);

    let assert_cells = |state: &ChargedState<Db>, supply: u128, ordinary: u128| {
        let StateValue::Array(cells) = state.get_ref() else {
            panic!("expected the contract state array");
        };
        for (slot, expected) in [AlignedValue::from(supply), AlignedValue::from(ordinary)]
            .iter()
            .enumerate()
        {
            let StateValue::Cell(actual) = cells.get(slot).unwrap() else {
                panic!("expected direct Cell");
            };
            assert_eq!(&**actual, expected);
        }
    };
    let assert_raw_atom = |state: &ChargedState<Db>, bytes: [u8; 16]| {
        let StateValue::Array(cells) = state.get_ref() else {
            panic!("expected the contract state array");
        };
        let StateValue::Cell(cell) = cells.get(0).unwrap() else {
            panic!("expected direct Cell");
        };
        assert_eq!(
            cell.alignment,
            Alignment::singleton(AlignmentAtom::Bytes { length: 16 })
        );
        assert_eq!(cell.value.0, vec![ValueAtom(bytes.to_vec())]);
    };
    let serialized_state = |state: &ChargedState<Db>| -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        state.get_ref().serialize(&mut bytes)?;
        Ok(bytes)
    };
    let initial = construct_state(&plan, &BTreeMap::new())?;
    assert_cells(&initial, 0, 0);
    let explicit = create_state(
        &plan,
        &BTreeMap::from([
            ("totalSupply".into(), json!(u128::MAX.to_string())),
            ("ordinary".into(), json!("9")),
        ]),
    )?;
    assert_cells(&explicit, u128::MAX, 9);

    let address = ContractAddress::default();
    let mut state = initial;
    let high_bit = 1u128 << 127;
    for (previous, amount, raw) in [
        (0u128, high_bit, high_bit.to_le_bytes()),
        (high_bit, high_bit - 1, (high_bit - 1).to_le_bytes()),
    ] {
        let execution = prepare(
            &plan,
            &BTreeMap::from([
                ("amount".into(), json!(amount.to_string())),
                ("enabled".into(), json!(true)),
            ]),
            &state,
            &INITIAL_PARAMETERS,
            address,
        )?;
        check(&execution, &circuit)?;
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([
                ("previousAmount".into(), json!(previous.to_string())),
                ("currentAmount".into(), json!(amount.to_string())),
            ])
        );
        assert_cells(&execution.after.state, amount, 0);
        assert_raw_atom(&execution.after.state, raw);
        state = execution.after.state;
    }
    let before_rejection = serialized_state(&state)?;
    let rejected_high_bit = prepare(
        &plan,
        &BTreeMap::from([
            (
                "amount".into(),
                json!("340282366920938463463374607431768211456"),
            ),
            ("enabled".into(), json!(false)),
        ]),
        &state,
        &INITIAL_PARAMETERS,
        address,
    );
    assert!(matches!(rejected_high_bit, Err(error)
        if format!("{error:#}").contains("unsigned value outside declared type")));
    assert_eq!(serialized_state(&state)?, before_rejection);
    let retry = prepare(
        &plan,
        &BTreeMap::from([
            ("amount".into(), json!("0")),
            ("enabled".into(), json!(false)),
        ]),
        &state,
        &INITIAL_PARAMETERS,
        address,
    )?;
    check(&retry, &circuit)?;
    assert_eq!(
        retry.returns_json(),
        BTreeMap::from([
            ("previousAmount".into(), json!((high_bit - 1).to_string())),
            ("currentAmount".into(), json!("0")),
        ])
    );
    assert_eq!(serialized_state(&retry.after.state)?, before_rejection);
    assert_cells(&retry.after.state, high_bit - 1, 0);
    assert_raw_atom(&retry.after.state, (high_bit - 1).to_le_bytes());
    state = retry.after.state;
    for (previous, amount) in [(high_bit - 1, u128::MAX), (u128::MAX, 0u128)] {
        let execution = prepare(
            &plan,
            &BTreeMap::from([
                ("amount".into(), json!(amount.to_string())),
                ("enabled".into(), json!(true)),
            ]),
            &state,
            &INITIAL_PARAMETERS,
            address,
        )?;
        check(&execution, &circuit)?;
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([
                ("previousAmount".into(), json!(previous.to_string())),
                ("currentAmount".into(), json!(amount.to_string())),
            ])
        );
        assert_cells(&execution.after.state, amount, 0);
        state = execution.after.state;
    }

    let inactive = prepare(
        &plan,
        &BTreeMap::from([
            ("amount".into(), json!("0")),
            ("enabled".into(), json!(false)),
        ]),
        &explicit,
        &INITIAL_PARAMETERS,
        address,
    )?;
    check(&inactive, &circuit)?;
    assert_eq!(
        inactive.returns_json(),
        BTreeMap::from([
            ("previousAmount".into(), json!(u128::MAX.to_string())),
            ("currentAmount".into(), json!("0")),
        ])
    );
    assert_cells(&inactive.after.state, u128::MAX, 9);

    let overflow = prepare(
        &plan,
        &BTreeMap::from([
            (
                "amount".into(),
                json!("340282366920938463463374607431768211456"),
            ),
            ("enabled".into(), json!(true)),
        ]),
        &explicit,
        &INITIAL_PARAMETERS,
        address,
    );
    exact::refused(
        overflow,
        "invalid input 'amount': unsigned value outside declared type",
    );
    assert_cells(&explicit, u128::MAX, 9);

    let enabled_zero = prepare(
        &plan,
        &BTreeMap::from([
            ("amount".into(), json!("0")),
            ("enabled".into(), json!(true)),
        ]),
        &inactive.after.state,
        &INITIAL_PARAMETERS,
        address,
    )?;
    check(&enabled_zero, &circuit)?;
    assert_eq!(
        enabled_zero.returns_json(),
        BTreeMap::from([
            ("previousAmount".into(), json!(u128::MAX.to_string())),
            ("currentAmount".into(), json!("0")),
        ])
    );
    assert_cells(&enabled_zero.after.state, 0, 9);

    let mut forged = plan.clone();
    let push = forged
        .operations
        .iter_mut()
        .find_map(|operation| match operation {
            Instruction::Guarded { operation, .. } => match operation.as_mut() {
                Instruction::Push {
                    storage: true,
                    alignment,
                    ..
                } if alignment == "bytes:16" => Some(operation.as_mut()),
                _ => None,
            },
            _ => None,
        })
        .expect("guarded sixteen-byte storage push");
    *push = Instruction::PushFields {
        storage: true,
        expressions: vec![Expr::Constant { value: "7".into() }],
        schema: json!("JubjubScalar"),
    };
    let rejected = prepare(
        &forged,
        &BTreeMap::from([
            ("amount".into(), json!("7")),
            ("enabled".into(), json!(true)),
        ]),
        &explicit,
        &INITIAL_PARAMETERS,
        address,
    );
    refused(rejected, "Cell write type differs from the declared type");
    Ok(())
}
