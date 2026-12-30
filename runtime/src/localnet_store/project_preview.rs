use coin_structure::coin::{PublicAddress, TokenType};
use onchain_runtime::{context::ClaimedUnshieldedSpendsKey, state::ContractState};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;

type Fields = BTreeMap<String, Json>;

fn token_name(token: TokenType) -> String {
    match token {
        TokenType::Dust => "DUST".into(),
        TokenType::Unshielded(id) => format!("unshielded token {}", hex::encode(id.0.0)),
        TokenType::Shielded(id) => format!("shielded token {}", hex::encode(id.0.0)),
    }
}

pub(super) fn balance_changes(
    before: &ContractState<crate::Db>,
    after: &ContractState<crate::Db>,
    lines: &mut Vec<String>,
) {
    let mut balances = BTreeMap::new();
    for (token, amount) in before.balance.clone() {
        balances.entry(token_name(token)).or_insert((0, 0)).0 = amount;
    }
    for (token, amount) in after.balance.clone() {
        balances.entry(token_name(token)).or_insert((0, 0)).1 = amount;
    }
    for (name, (old, new)) in balances {
        if old != new {
            lines.push(format!("Contract balance for {name}: {old} -> {new}"));
        }
    }
}

pub(super) fn project_coins(coins: crate::CallCoins<'_>) -> Result<Vec<String>, String> {
    let mut lines = Vec::new();
    let mut needs_offer = !coins.actions.is_empty();
    for (part, effects) in [
        ("Guaranteed", coins.guaranteed),
        ("Fallible", coins.fallible),
    ] {
        let Some(effects) = effects else { continue };
        let mut available = BTreeMap::<TokenType, u128>::new();
        for (domain, amount) in effects.unshielded_mints.clone() {
            let token = TokenType::Unshielded(coins.address.custom_unshielded_token_type(domain));
            lines.push(format!("{part} mint: {amount} of {}", token_name(token)));
            available.insert(token, amount.into());
        }
        for (domain, amount) in effects.shielded_mints.clone() {
            let token = TokenType::Shielded(coins.address.custom_shielded_token_type(domain));
            lines.push(format!("{part} mint: {amount} of {}", token_name(token)));
            available.insert(token, amount.into());
        }
        for (token, amount) in effects.unshielded_outputs.clone() {
            lines.push(format!(
                "{part} payment from contract: {amount} of {}",
                token_name(token)
            ));
            let total = available.entry(token).or_default();
            *total = total.saturating_add(amount);
        }
        for (token, amount) in effects.unshielded_inputs.clone() {
            lines.push(format!(
                "{part} payment to contract: {amount} of {}",
                token_name(token)
            ));
            needs_offer |= amount > available.get(&token).copied().unwrap_or_default();
        }
        for (ClaimedUnshieldedSpendsKey(token, recipient), amount) in
            effects.claimed_unshielded_spends.clone()
        {
            let destination = match recipient {
                PublicAddress::Contract(address) if address == coins.address => {
                    "this contract".into()
                }
                PublicAddress::Contract(address) => {
                    format!("contract {}", hex::encode(address.0.0))
                }
                PublicAddress::User(address) => format!("user {}", hex::encode(address.0.0)),
            };
            lines.push(format!(
                "{part} spend claim: {amount} of {} to {destination}",
                token_name(token)
            ));
            needs_offer |= recipient != PublicAddress::Contract(coins.address)
                || effects.unshielded_inputs.get(&token).map(|value| *value) != Some(amount);
        }
        for (kind, count) in [
            (
                "shielded coin spends",
                effects.claimed_shielded_spends.size(),
            ),
            (
                "shielded coin receipts",
                effects.claimed_shielded_receives.size(),
            ),
            ("shielded nullifiers", effects.claimed_nullifiers.size()),
        ] {
            if count != 0 {
                lines.push(format!("{part} claims for {kind}: {count}"));
                needs_offer = true;
            }
        }
        let calls = effects.claimed_contract_calls.size();
        if calls != 0 {
            lines.push(format!("{part} claims for contract calls: {calls}"));
        }
    }
    lines.sort();
    if needs_offer {
        return Err(format!(
            "Project calls pay DUST fees only and cannot supply the required coin inputs or outputs.\n{}",
            lines.join("\n")
        ));
    }
    Ok(lines)
}

pub(super) fn public_changes(height: u64, before: Fields, after: Fields) -> Json {
    let changes: Fields = after
        .into_iter()
        .filter_map(|(field, value)| {
            let previous = before.get(&field);
            (previous != Some(&value)).then(|| (field, json!({"before": previous, "after": value})))
        })
        .collect();
    json!({"height": height.to_string(), "changes": changes})
}

pub(super) fn report(
    plan: &crate::Plan,
    height: u64,
    before: &ContractState<crate::Db>,
    after: &ContractState<crate::Db>,
    mut tokens: Vec<String>,
) -> Result<Json, String> {
    balance_changes(before, after, &mut tokens);
    let fields = |state: &ContractState<crate::Db>| {
        crate::ledger_fields(plan, &state.data).map_err(|_| "Cannot read the public state.")
    };
    let mut report = public_changes(height, fields(before)?, fields(after)?);
    report["tokens"] = json!(tokens);
    Ok(report)
}
