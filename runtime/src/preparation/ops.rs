use crate::ScalarType;
use crate::expression::evaluate::evaluate;
use crate::expression::{Environment, Expr};
use crate::ledger_schema::paths::{map_path_key_types, validate_ledger_key_value};
use crate::plan::{PathPart, Plan};
use crate::preparation_refusal::StateRejected;
use crate::primitives::{Db, Program};
use crate::root_layout::root_keys;
use crate::value::Value;
use crate::value::encoding::{aligned, stored_alignment};
use anyhow::{Result, anyhow, bail, ensure};
use base_crypto::fab::AlignedValue;
use base_crypto::hash::HashOutput;
use coin_structure::coin::{PublicAddress, TokenType, UserAddress};
use coin_structure::contract::ContractAddress;
use onchain_runtime::context::QueryContext;
use onchain_runtime::ops::{Key, Op};
use onchain_runtime::result_mode::{GatherEvent, ResultModeGather, ResultModeVerify};
use onchain_runtime::state::StateValue;
use storage::arena::Sp;

pub(crate) fn list_index(index: u8) -> Op<ResultModeVerify, Db> {
    Op::Idx {
        cached: false,
        push_path: false,
        path: vec![Key::Value(
            AlignedValue::from(index).try_into().expect("u8 index"),
        )]
        .try_into()
        .expect("one index"),
    }
}

pub(super) fn merkle_tree_index(index: u8, push_path: bool) -> Op<ResultModeVerify, Db> {
    Op::Idx {
        cached: false,
        push_path,
        path: vec![Key::Value(
            AlignedValue::from(index)
                .try_into()
                .expect("u8 MerkleTree index"),
        )]
        .try_into()
        .expect("one MerkleTree index"),
    }
}

pub(super) fn append_historic_merkle_root(program: &mut Program) -> Result<()> {
    program.extend([
        merkle_tree_index(2, true),
        Op::Dup { n: 2 },
        merkle_tree_index(0, false),
        Op::Root,
        push_native_state(StateValue::Null, true)?,
        Op::Ins {
            cached: false,
            n: 1,
        },
    ]);
    Ok(())
}

pub(crate) fn push_native_state(
    value: StateValue<Db>,
    storage: bool,
) -> Result<Op<ResultModeVerify, Db>> {
    Ok(Op::Push {
        storage,
        value: value
            .try_into_checked()
            .map_err(|_| anyhow!("invalid native state value for Push"))?,
    })
}
pub(super) fn append_unshielded_spend_claim(
    program: &mut Program,
    token: TokenType,
    amount: u128,
    is_contract: bool,
    recipient: HashOutput,
) -> Result<Op<ResultModeVerify, Db>> {
    let address = if is_contract {
        PublicAddress::Contract(ContractAddress(recipient))
    } else {
        PublicAddress::User(UserAddress(recipient))
    };
    let key = onchain_runtime::context::ClaimedUnshieldedSpendsKey(token, address);
    append_token_accumulation(program, 8, key.into(), amount.into())
}

pub(crate) fn append_token_accumulation(
    program: &mut Program,
    slot: u8,
    key: AlignedValue,
    amount: AlignedValue,
) -> Result<Op<ResultModeVerify, Db>> {
    program.extend([
        Op::Swap { n: 0 },
        Op::Idx {
            cached: true,
            push_path: true,
            path: vec![Key::Value(
                AlignedValue::from(slot).try_into().expect("u8 index"),
            )]
            .try_into()?,
        },
        push_native_state(StateValue::Cell(Sp::new(key)), false)?,
        Op::Dup { n: 1 },
        Op::Dup { n: 1 },
        Op::Member,
        push_native_state(StateValue::Cell(Sp::new(amount)), false)?,
        Op::Swap { n: 0 },
        Op::Neg,
        Op::Branch { skip: 4 },
        Op::Dup { n: 2 },
        Op::Dup { n: 2 },
        Op::Idx {
            cached: true,
            push_path: false,
            path: vec![Key::Stack].try_into()?,
        },
        Op::Add,
        Op::Ins { cached: true, n: 2 },
    ]);
    Ok(Op::Swap { n: 0 })
}
pub(super) fn aligned_ledger_key(
    expression: &Expr,
    ty: &ScalarType,
    env: &Environment,
) -> Result<AlignedValue> {
    let key = match (ty, expression) {
        (ScalarType::JubjubScalar, Expr::JubjubScalarToNative { value }) => evaluate(value, env)?,
        (ScalarType::JubjubScalar, _) => bail!("expected JubjubScalar key projection"),
        _ => evaluate(expression, env)?,
    };
    validate_ledger_key_value(ty, &key)?;
    aligned(&key, stored_alignment(ty).as_ref())
}

pub(super) fn native_index(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
    push_path: bool,
    env: &Environment,
) -> Result<(Op<ResultModeVerify, Db>, Vec<AlignedValue>)> {
    let types = map_path_key_types(plan, slot, keys.len())?;
    let mut values = Vec::with_capacity(keys.len());
    for (part, ty) in keys.iter().zip(types) {
        ensure!(
            part.alignment == stored_alignment(&ty).as_ref(),
            "map path key alignment mismatch"
        );
        values.push(aligned_ledger_key(&part.expression, &ty, env)?);
    }
    Ok((
        path_index(&state_path(plan, slot, &values)?, push_path)?,
        values,
    ))
}

/// The keys from the root Array to a declared field, then its map keys.
pub(super) fn state_path(
    plan: &Plan,
    slot: u32,
    keys: &[AlignedValue],
) -> Result<Vec<AlignedValue>> {
    let mut path = root_keys(plan.state.len(), slot as usize)?;
    path.extend_from_slice(keys);
    Ok(path)
}

fn index_keys(path: &[AlignedValue]) -> Result<Vec<Key>> {
    path.iter()
        .map(|key| {
            key.clone()
                .try_into()
                .map(Key::Value)
                .map_err(|_| anyhow!("invalid native index key"))
        })
        .collect()
}

pub(crate) fn path_index(
    path: &[AlignedValue],
    push_path: bool,
) -> Result<Op<ResultModeVerify, Db>> {
    ensure!(
        path.len() <= 16,
        "state path exceeds the native index limit"
    );
    Ok(Op::Idx {
        cached: false,
        push_path,
        path: index_keys(path)?.into_iter().collect(),
    })
}

/// Open the parents of a path and push its last key.
pub(crate) fn push_last_key(
    program: &mut Vec<Op<ResultModeVerify, Db>>,
    path: &[AlignedValue],
) -> Result<()> {
    let (last, parents) = path
        .split_last()
        .ok_or_else(|| anyhow!("empty state path"))?;
    if !parents.is_empty() {
        program.push(path_index(parents, true)?);
    }
    program.push(push_native_state(
        StateValue::Cell(Sp::new(last.clone())),
        false,
    )?);
    Ok(())
}

pub(super) fn advance_native_state_prefix(
    context: &mut QueryContext<Db>,
    program: &[Op<ResultModeVerify, Db>],
    materialized: &mut usize,
    boundary: usize,
    cost: &onchain_runtime::cost_model::CostModel,
) -> Result<()> {
    ensure!(
        *materialized <= boundary && boundary <= program.len(),
        "invalid native state prefix boundary"
    );
    if *materialized == boundary {
        return Ok(());
    }
    *context = context
        .query(&program[*materialized..boundary], None, cost)
        .map_err(|_| StateRejected("native state prefix rejected"))?
        .context;
    *materialized = boundary;
    Ok(())
}

/// Gather the native VM's actual Bool result for a Member opcode. The gather
/// query replays only the current ordered prefix against the state after prior
/// writes, then appends a read to expose Member's result.
pub(super) fn native_member_result(
    context: &QueryContext<Db>,
    program: &[Op<ResultModeVerify, Db>],
    cost: &onchain_runtime::cost_model::CostModel,
) -> Result<bool> {
    ensure!(
        matches!(program.last(), Some(Op::Member)),
        "membership read lacks a native Member opcode"
    );
    let mut gather_program: Vec<Op<ResultModeGather, Db>> = program
        .iter()
        .cloned()
        .map(|operation| operation.translate::<ResultModeGather, _>(|_| ()))
        .collect();
    gather_program.push(Op::Popeq {
        cached: false,
        result: (),
    });
    let result = context
        .query(&gather_program, None, cost)
        .map_err(|_| StateRejected("native map membership query rejected"))?
        .events
        .into_iter()
        .rev()
        .find_map(|event| match event {
            GatherEvent::Read(value) => Some(value),
            GatherEvent::Log(_) => None,
        })
        .ok_or_else(|| anyhow!("native map membership query returned no Bool"))?;
    let absent = aligned(&Value::Bool(false), "bit")?;
    let present = aligned(&Value::Bool(true), "bit")?;
    if result == absent {
        Ok(false)
    } else if result == present {
        Ok(true)
    } else {
        bail!("native Member returned a noncanonical Bool")
    }
}
pub(super) fn append_caller_read(
    program: &mut Program,
    caller: Option<PublicAddress>,
) -> Result<Op<ResultModeVerify, Db>> {
    let absent = AlignedValue::concat([
        &false.into(),
        &PublicAddress::User(UserAddress(HashOutput([0; 32]))).into(),
    ]);
    let result = match caller {
        Some(address) => AlignedValue::concat([&true.into(), &address.into()]),
        None => absent.clone(),
    };
    let push_one = push_native_state(StateValue::Cell(Sp::new(1u8.into())), false)?;
    program.extend([
        Op::Dup { n: 2 },
        list_index(6),
        Op::Dup { n: 0 },
        Op::Type,
        push_one.clone(),
        Op::Eq,
        Op::Branch { skip: 4 },
        push_one,
        Op::Swap { n: 0 },
        Op::Concat {
            cached: false,
            n: 66,
        },
        Op::Jmp { skip: 2 },
        Op::Pop,
        push_native_state(StateValue::Cell(Sp::new(absent)), false)?,
    ]);
    Ok(Op::Popeq {
        cached: false,
        result,
    })
}
fn push_amount(value: u128) -> Result<Op<ResultModeVerify, Db>> {
    push_native_state(StateValue::Cell(Sp::new(value.into())), false)
}

pub(super) fn append_balance_read(
    program: &mut Program,
    token: TokenType,
    comparison: Option<(bool, u128)>,
) -> Result<()> {
    let token: AlignedValue = token.into();
    let key = Key::Value(
        token
            .clone()
            .try_into()
            .map_err(|_| anyhow!("invalid balance token key"))?,
    );
    let reverse = comparison.is_some_and(|(less, _)| !less);
    if let Some((false, limit)) = comparison {
        program.push(push_amount(limit)?);
    }
    program.extend([
        Op::Dup {
            n: if reverse { 3 } else { 2 },
        },
        list_index(5),
        Op::Dup { n: 0 },
        push_native_state(StateValue::Cell(Sp::new(token)), false)?,
        Op::Member,
        Op::Branch { skip: 3 },
        Op::Pop,
        push_amount(0)?,
        Op::Jmp { skip: 1 },
        Op::Idx {
            cached: false,
            push_path: false,
            path: vec![key].try_into()?,
        },
    ]);
    if let Some((less, limit)) = comparison {
        if less {
            program.push(push_amount(limit)?);
        }
        program.push(Op::Lt);
    }
    Ok(())
}
