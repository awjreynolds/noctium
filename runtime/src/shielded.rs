//! Ordered native staging for the independent shielded operations. Kernel claims
//! are sets, so they cannot recover multiplicity or the caller's chosen order.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShieldedAction {
    Input {
        coin: QualifiedInfo,
        immediate: bool,
    },
    Output {
        coin: ShieldedCoinInfo,
        recipient: Recipient,
    },
}

pub(super) fn coin(
    nonce: &Expr,
    color: &Expr,
    amount: &Expr,
    env: &Environment,
) -> Result<ShieldedCoinInfo> {
    Ok(ShieldedCoinInfo {
        nonce: Nonce(claim_hash_output(
            evaluate(nonce, env)?,
            "shielded coin nonce",
        )?),
        type_: ShieldedTokenType(claim_hash_output(
            evaluate(color, env)?,
            "shielded coin color",
        )?),
        value: unshielded_amount(amount, env)?,
    })
}

fn require_booking(context: &QueryContext<Db>, commitment: Commitment) -> Result<()> {
    let bookings = &context.call_context.com_indices;
    let index = bookings
        .get(&commitment)
        .ok_or_else(|| anyhow!("shielded commitment is absent from context"))?;
    // Repeating a claim for one output is legal. Two distinct outputs cannot
    // occupy the same position, including a transient in a single offer.
    ensure!(
        bookings
            .iter()
            .all(|(other, position)| other == commitment || *position != *index),
        "shielded bookings overlap"
    );
    Ok(())
}

pub(super) fn stage_output(
    actions: &mut Vec<ShieldedAction>,
    context: &QueryContext<Db>,
    coin: ShieldedCoinInfo,
    recipient: Recipient,
    supplied: HashOutput,
) -> Result<()> {
    let commitment = coin.commitment(&recipient);
    ensure!(
        commitment.0 == supplied,
        "shielded output commitment mismatch"
    );
    require_booking(context, commitment)?;
    actions.push(ShieldedAction::Output { coin, recipient });
    Ok(())
}

pub(super) fn stage_input(
    actions: &mut Vec<ShieldedAction>,
    context: &QueryContext<Db>,
    coin: ShieldedCoinInfo,
    mt_index: u64,
    immediate: bool,
    supplied: HashOutput,
) -> Result<()> {
    if immediate {
        // The transient witness upcasts with index zero. Its prospective
        // output index in the offer can differ from that witness index.
        ensure!(
            mt_index == 0,
            "immediate shielded input requires index zero"
        );
        require_booking(
            context,
            coin.commitment(&Recipient::Contract(context.address)),
        )?;
    }
    let owner = SenderEvidence::Contract(context.address);
    let nullifier = coin.nullifier(&owner);
    ensure!(supplied == nullifier.0, "shielded input nullifier mismatch");
    ensure!(
        !context.effects.claimed_nullifiers.member(&nullifier)
            && !actions
                .iter()
                .any(|action| matches!(action, ShieldedAction::Input { coin, .. }
                if ShieldedCoinInfo::from(coin).nullifier(&owner) == nullifier)),
        "shielded input already spent"
    );
    actions.push(ShieldedAction::Input {
        coin: coin.qualify(mt_index),
        immediate,
    });
    Ok(())
}

pub(super) fn append_claim(
    program: &mut Program,
    kind: ShieldedClaimKind,
    digest: HashOutput,
) -> Op<ResultModeVerify, Db> {
    let ops = match kind {
        ShieldedClaimKind::Nullifier => {
            onchain_runtime::program_fragments::kernel_claim_zswap_nullifier!(
                (),
                (),
                coin_structure::coin::Nullifier(digest)
            )
        }
        ShieldedClaimKind::Receive => {
            onchain_runtime::program_fragments::kernel_claim_zswap_coin_receive!(
                (),
                (),
                Commitment(digest)
            )
        }
        ShieldedClaimKind::Spend => {
            onchain_runtime::program_fragments::kernel_claim_zswap_coin_spend!(
                (),
                (),
                Commitment(digest)
            )
        }
    };
    program.extend(ops[..5].iter().cloned());
    ops[5].clone()
}
