use super::{NativeOp, Operation};
use crate::amounts::{explicit_shielded_recipient, mint_amount, token_type, unshielded_amount};
use crate::expression::Expr;
use crate::expression::evaluate::{claim_hash_output, evaluate};
use crate::plan::ShieldedClaimKind;
use crate::preparation::ops::{append_token_accumulation, append_unshielded_spend_claim};
use crate::shielded;
use anyhow::Result;
use coin_structure::transfer::Recipient;

impl Operation<'_> {
    pub(super) fn claim_shielded(
        &mut self,
        kind: &ShieldedClaimKind,
        digest: &Expr,
    ) -> Result<NativeOp> {
        let digest = claim_hash_output(evaluate(digest, self.env)?, "shielded claim digest")?;
        Ok(shielded::append_claim(self.program, *kind, digest))
    }

    pub(super) fn receive_shielded(
        &mut self,
        nonce: &Expr,
        color: &Expr,
        amount: &Expr,
        commitment: &Expr,
    ) -> Result<NativeOp> {
        let coin = shielded::coin(nonce, color, amount, self.env)?;
        let recipient = Recipient::Contract(self.context.address);
        let digest = claim_hash_output(
            evaluate(commitment, self.env)?,
            "shielded output commitment",
        )?;
        shielded::stage_output(self.shielded_actions, coin, recipient, digest)?;
        Ok(shielded::append_claim(
            self.program,
            ShieldedClaimKind::Receive,
            digest,
        ))
    }

    pub(super) fn output_shielded(
        &mut self,
        nonce: &Expr,
        color: &Expr,
        amount: &Expr,
        is_contract: &Expr,
        recipient: &Expr,
        commitment: &Expr,
    ) -> Result<NativeOp> {
        let coin = shielded::coin(nonce, color, amount, self.env)?;
        let recipient = explicit_shielded_recipient(is_contract, recipient, self.env)?;
        let digest = claim_hash_output(
            evaluate(commitment, self.env)?,
            "shielded output commitment",
        )?;
        shielded::stage_output(self.shielded_actions, coin, recipient, digest)?;
        Ok(shielded::append_claim(
            self.program,
            ShieldedClaimKind::Spend,
            digest,
        ))
    }

    pub(super) fn spend_shielded_input(
        &mut self,
        nonce: &Expr,
        color: &Expr,
        amount: &Expr,
        nullifier: &Expr,
    ) -> Result<NativeOp> {
        let coin = shielded::coin(nonce, color, amount, self.env)?;
        let digest = claim_hash_output(evaluate(nullifier, self.env)?, "shielded input nullifier")?;
        shielded::stage_input(self.shielded_actions, self.context.address, coin, digest)?;
        Ok(shielded::append_claim(
            self.program,
            ShieldedClaimKind::Nullifier,
            digest,
        ))
    }

    pub(super) fn mint_shielded(&mut self, domain: &Expr, amount: &Expr) -> Result<NativeOp> {
        let domain = claim_hash_output(evaluate(domain, self.env)?, "shielded mint domain")?;
        let amount = mint_amount(amount, self.env)?;
        append_token_accumulation(self.program, 4, domain.into(), amount.into())
    }

    pub(super) fn mint_unshielded(&mut self, domain: &Expr, amount: &Expr) -> Result<NativeOp> {
        let domain = claim_hash_output(evaluate(domain, self.env)?, "unshielded mint domain")?;
        let amount = mint_amount(amount, self.env)?;
        append_token_accumulation(self.program, 5, domain.into(), amount.into())
    }

    pub(super) fn inc_unshielded_outputs(
        &mut self,
        color: &Expr,
        amount: &Expr,
        is_unshielded: &Expr,
    ) -> Result<NativeOp> {
        let color = claim_hash_output(evaluate(color, self.env)?, "unshielded output color")?;
        let amount = unshielded_amount(amount, self.env)?;
        let is_unshielded = evaluate(is_unshielded, self.env)?.boolean()?;
        append_token_accumulation(
            self.program,
            7,
            token_type(color, is_unshielded).into(),
            amount.into(),
        )
    }

    pub(super) fn inc_unshielded_inputs(
        &mut self,
        color: &Expr,
        amount: &Expr,
        is_unshielded: &Expr,
    ) -> Result<NativeOp> {
        let color = claim_hash_output(evaluate(color, self.env)?, "unshielded input color")?;
        let amount = unshielded_amount(amount, self.env)?;
        let is_unshielded = evaluate(is_unshielded, self.env)?.boolean()?;
        append_token_accumulation(
            self.program,
            6,
            token_type(color, is_unshielded).into(),
            amount.into(),
        )
    }

    pub(super) fn claim_unshielded_coin_spend(
        &mut self,
        color: &Expr,
        amount: &Expr,
        is_unshielded: &Expr,
        is_contract: &Expr,
        recipient: &Expr,
    ) -> Result<NativeOp> {
        let color = claim_hash_output(evaluate(color, self.env)?, "unshielded spend color")?;
        let amount = unshielded_amount(amount, self.env)?;
        let is_unshielded = evaluate(is_unshielded, self.env)?.boolean()?;
        let is_contract = evaluate(is_contract, self.env)?.boolean()?;
        let recipient = claim_hash_output(evaluate(recipient, self.env)?, "unshielded recipient")?;
        append_unshielded_spend_claim(
            self.program,
            token_type(color, is_unshielded),
            amount,
            is_contract,
            recipient,
        )
    }
}
