use crate::native_state::{empty_native_list, merkle_tree_default_state};
use crate::preparation::ops::{
    append_token_accumulation, list_index, path_index, push_last_key, push_native_state,
};
use crate::value::encoding::{aligned_bytes, aligned_fields};
use crate::{ShieldedClaimKind, Value, field_decimal, field_value, shielded};
use anyhow::Result;
use base_crypto::fab::AlignedValue;
use base_crypto::hash::HashOutput;
use coin_structure::coin::{PublicAddress, UserAddress};
use coin_structure::contract::ContractAddress;
use onchain_runtime::ops::{Key, Op};
use onchain_runtime::state::StateValue;
use storage::arena::Sp;
use transient_crypto::curve::Fr;
use transient_crypto::repr::FieldRepr;

#[test]
fn lean_groups_match_the_pinned_vm_words_and_sizes() -> Result<()> {
    let expected: Vec<Vec<String>> =
        serde_json::from_str(include_str!("../tests/fixtures/impact-vm-groups.json"))?;
    let slot = |n: u8| AlignedValue::from(n);
    let mut deep = vec![slot(7)];
    deep.extend(vec![slot(9); 15]);
    let cell = |value| StateValue::Cell(Sp::new(value));
    let mut program = vec![
        Op::Dup { n: 0 },
        Op::New,
        Op::Member,
        Op::Ckpt,
        Op::Ins {
            cached: false,
            n: 15,
        },
        Op::Addi {
            immediate: u32::MAX,
        },
        Op::Subi { immediate: 1 },
        path_index(&[slot(7)], false)?,
        path_index(&[slot(7)], true)?,
        path_index(&deep, true)?,
        path_index(
            &[slot(3), aligned_fields(&[Fr::from(0u64), Fr::from(1u64)])],
            false,
        )?,
        push_native_state(cell(field_value(Fr::from(7u64))), true)?,
        push_native_state(cell(true.into()), false)?,
        push_native_state(
            cell(aligned_bytes(&Value::Bytes((0..33).collect()))?),
            false,
        )?,
        Op::Popeq {
            cached: false,
            result: 9u64.into(),
        },
    ];
    for (path, value) in [
        (vec![slot(1)], empty_native_list()),
        (vec![slot(2)], merkle_tree_default_state(20, false, false)),
        (vec![slot(3)], merkle_tree_default_state(20, true, false)),
        (
            vec![slot(4), slot(9)],
            merkle_tree_default_state(20, true, true),
        ),
    ] {
        push_last_key(&mut program, &path)?;
        program.push(push_native_state(value, true)?);
        program.push(Op::Ins {
            cached: false,
            n: path.len().try_into()?,
        });
    }
    program.extend(shielded::claim_ops(
        ShieldedClaimKind::Receive,
        HashOutput(std::array::from_fn(|i| i as u8)),
    ));
    program.extend([
        Op::Dup { n: 0 },
        path_index(&[slot(5)], false)?,
        Op::Size,
        push_native_state(cell(0u64.into()), false)?,
        Op::Eq,
        Op::Popeq {
            cached: true,
            result: true.into(),
        },
        Op::Dup { n: 0 },
        path_index(&[slot(6)], false)?,
        list_index(1),
        push_native_state(cell((1u64 << 20).into()), false)?,
        Op::Lt,
        Op::Neg,
        Op::Popeq {
            cached: true,
            result: false.into(),
        },
    ]);
    push_last_key(&mut program, &[slot(7), slot(8)])?;
    program.extend([
        Op::Rem { cached: false },
        Op::Ins {
            cached: false,
            n: 1,
        },
        path_index(&[slot(8)], true)?,
        Op::Dup { n: 0 },
        list_index(0),
        Op::Type,
        Op::Branch { skip: 1 },
        list_index(1),
        Op::Ins {
            cached: false,
            n: 1,
        },
    ]);
    for (namespace, amount) in [(4, u64::MAX), (5, 1)] {
        let domain = HashOutput(std::array::from_fn(|i| i as u8));
        let last =
            append_token_accumulation(&mut program, namespace, domain.into(), amount.into())?;
        program.push(last);
    }
    program.extend([
        push_native_state(
            StateValue::Array(
                vec![
                    cell(1u32.into()),
                    cell(8u8.into()),
                    cell(aligned_bytes(&Value::Bytes(Vec::new()))?),
                ]
                .into(),
            ),
            false,
        )?,
        Op::Log,
        Op::Dup { n: 0 },
        path_index(&[slot(9)], false)?,
        list_index(0),
        Op::Root,
        push_native_state(cell(field_value(Fr::from(11u64))), false)?,
        Op::Eq,
        Op::Popeq {
            cached: true,
            result: true.into(),
        },
    ]);
    let digest = |start: u8| HashOutput(std::array::from_fn(|i| start + i as u8));
    let caller = PublicAddress::Contract(ContractAddress(digest(0)));
    let absent = AlignedValue::concat([
        &false.into(),
        &PublicAddress::User(UserAddress(HashOutput([0; 32]))).into(),
    ]);
    program.extend([
        Op::Dup { n: 2 },
        list_index(6),
        Op::Dup { n: 0 },
        Op::Type,
        push_native_state(cell(1u8.into()), false)?,
        Op::Eq,
        Op::Branch { skip: 4 },
        push_native_state(cell(1u8.into()), false)?,
        Op::Swap { n: 0 },
        Op::Concat {
            cached: false,
            n: 66,
        },
        Op::Jmp { skip: 2 },
        Op::Pop,
        push_native_state(cell(absent), false)?,
        Op::Popeq {
            cached: false,
            result: AlignedValue::concat([&true.into(), &caller.into()]),
        },
    ]);
    program.extend(
        onchain_runtime::program_fragments::kernel_claim_contract_call!(
            (),
            (),
            AlignedValue::from(ContractAddress(digest(0))),
            AlignedValue::from(digest(32)),
            field_value(Fr::from(13u64))
        ),
    );
    assert_eq!(expected.len(), program.len());
    for (index, (op, group)) in program.iter().zip(expected).enumerate() {
        let mut words = Vec::new();
        op.field_repr(&mut words);
        assert_eq!(op.field_size(), group.len(), "group {index}: {op:?}");
        assert_eq!(
            words.into_iter().map(field_decimal).collect::<Vec<_>>(),
            group,
            "group {index}: {op:?}"
        );
    }
    deep.push(slot(9));
    crate::refusal::refused(
        path_index(&deep, true),
        "state path exceeds the native index limit",
    );
    Ok(())
}
