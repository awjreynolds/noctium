use crate::expression::evaluate::{claim_hash_output, evaluate};
use crate::expression::{Environment, Expr};
use crate::plan::ImmediateAmount;
use crate::value::Value;
use anyhow::{Result, anyhow, bail, ensure};
use base_crypto::hash::HashOutput;
use coin_structure::coin::{PublicKey, ShieldedTokenType, TokenType, UnshieldedTokenType};
use coin_structure::contract::ContractAddress;
use coin_structure::transfer::Recipient;
use num_bigint::BigUint;

pub(crate) fn explicit_shielded_recipient(
    is_contract: &Expr,
    recipient: &Expr,
    env: &Environment,
) -> Result<Recipient> {
    let is_contract = evaluate(is_contract, env)?.boolean()?;
    let recipient = claim_hash_output(evaluate(recipient, env)?, "shielded recipient")?;
    Ok(if is_contract {
        Recipient::Contract(ContractAddress(recipient))
    } else {
        Recipient::User(PublicKey(recipient))
    })
}
pub(crate) fn evaluate_immediate_amount(
    amount: &ImmediateAmount,
    env: &Environment,
) -> Result<u32> {
    match amount {
        ImmediateAmount::Literal(amount) => Ok(*amount),
        ImmediateAmount::Expression(expression) => {
            let Value::UInt { number, maximum } = evaluate(expression, env)? else {
                bail!("counter adjustment amount must be unsigned")
            };
            ensure!(
                maximum <= BigUint::from(u32::MAX),
                "counter adjustment amount must be bounded by UInt32"
            );
            u32::try_from(number).map_err(|_| anyhow!("counter adjustment amount exceeds u32"))
        }
    }
}
pub(crate) fn mint_amount(amount: &Expr, env: &Environment) -> Result<u64> {
    let Value::UInt { number, maximum } = evaluate(amount, env)? else {
        bail!("mint amount must be UInt64");
    };
    ensure!(maximum == u64::MAX.into(), "mint amount must be UInt64");
    Ok(number.try_into()?)
}

pub(crate) fn unshielded_amount(amount: &Expr, env: &Environment) -> Result<u128> {
    let Value::UInt { number, maximum } = evaluate(amount, env)? else {
        bail!("unshielded amount must be UInt128");
    };
    ensure!(
        maximum == u128::MAX.into(),
        "unshielded amount must be UInt128"
    );
    Ok(number.try_into()?)
}
pub(crate) fn balance_amount(value: u128) -> Value {
    Value::UInt {
        number: value.into(),
        maximum: u128::MAX.into(),
    }
}

pub(crate) fn token_type(color: HashOutput, is_unshielded: bool) -> TokenType {
    if is_unshielded {
        TokenType::Unshielded(UnshieldedTokenType(color))
    } else {
        TokenType::Shielded(ShieldedTokenType(color))
    }
}

pub(crate) fn balance_limit(expression: &Expr, env: &Environment) -> Result<u128> {
    let Value::UInt { number, maximum } = evaluate(expression, env)? else {
        bail!("token balance comparison limit must be UInt128");
    };
    ensure!(
        maximum == u128::MAX.into(),
        "token balance comparison limit must be UInt128"
    );
    Ok(number.try_into()?)
}
