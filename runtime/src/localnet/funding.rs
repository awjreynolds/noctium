use super::{node::Node, replay::cache_matches};
use crate::{
    client::{NetworkPolicy, Snapshot},
    shielded::CoinOffers,
};
use std::cell::RefCell;
use transient_crypto::{commitment::PedersenRandomness, proofs::Proof};

pub(super) struct ProvedOffers {
    pub(super) offers: CoinOffers<Proof>,
    pub(super) randomness: PedersenRandomness,
}

pub struct DevelopmentFunding<'a> {
    pub(super) node: &'a Node,
    material: &'a crate::funding::DustMaterial,
    parameters: &'a crate::proof::TrustedParameters,
    policy: crate::funding::FeePolicy,
    pub(super) rng: RefCell<Option<rand::rngs::StdRng>>,
    pub(super) shielded: Option<ProvedOffers>,
}
impl<'a> DevelopmentFunding<'a> {
    pub fn new(
        node: &'a Node,
        material: &'a crate::funding::DustMaterial,
        parameters: &'a crate::proof::TrustedParameters,
        policy: crate::funding::FeePolicy,
        rng: rand::rngs::StdRng,
    ) -> Self {
        Self {
            node,
            material,
            parameters,
            policy,
            rng: RefCell::new(Some(rng)),
            shielded: None,
        }
    }
}
impl crate::client::FundingAdapter for DevelopmentFunding<'_> {
    async fn fund(
        &self,
        contract: &crate::proof::ProvedNativeIntent,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<crate::funding::UnsealedTransaction, crate::client::HostFailure> {
        use crate::client::HostFailure;
        policy.check(&snapshot.chain).map_err(|_| HostFailure)?;
        if *policy != self.node.policy {
            return Err(HostFailure);
        }
        let settle_mint = contract.guaranteed_unshielded_offer.is_some();
        if settle_mint {
            if self.shielded.is_some() {
                return Err(HostFailure);
            }
            crate::unshielded_mint::validate_user_output_offer(contract)
                .map_err(|_| HostFailure)?;
        }
        let state = {
            let cache = self.node.cache.borrow();
            let cache = cache.as_ref().ok_or(HostFailure)?;
            if !cache_matches(cache, snapshot) {
                return Err(HostFailure);
            }
            cache.dust.clone()
        };
        let secret = self
            .node
            .dust_secret
            .borrow()
            .as_ref()
            .ok_or(HostFailure)?
            .clone();
        let rng = self.rng.borrow_mut().take().ok_or(HostFailure)?;
        let wallet = crate::funding::DustFunding::new(secret, state);
        let funded = if let Some(shielded) = &self.shielded {
            wallet
                .fund_shielded_offers(
                    contract,
                    shielded.offers.clone(),
                    shielded.randomness,
                    &policy.network_id,
                    &snapshot.state.parameters,
                    self.material,
                    self.parameters,
                    snapshot.block.tblock,
                    self.policy,
                    rng,
                )
                .await
        } else if settle_mint {
            wallet
                .fund_unshielded_mint(
                    contract,
                    &policy.network_id,
                    &snapshot.state.parameters,
                    self.material,
                    self.parameters,
                    snapshot.block.tblock,
                    self.policy,
                    rng,
                )
                .await
        } else {
            wallet
                .fund(
                    contract,
                    &policy.network_id,
                    &snapshot.state.parameters,
                    self.material,
                    self.parameters,
                    snapshot.block.tblock,
                    self.policy,
                    rng,
                )
                .await
        }
        .map_err(|_| HostFailure)?;
        Ok(funded.native().clone())
    }

    async fn fund_unshielded_caller(
        &self,
        contract: &crate::proof::ProvedNativeIntent,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<crate::funding::UnsealedTransaction, crate::client::HostFailure> {
        use crate::client::HostFailure;

        if self.shielded.is_some() {
            return Err(HostFailure);
        }
        policy.check(&snapshot.chain).map_err(|_| HostFailure)?;
        if *policy != self.node.policy {
            return Err(HostFailure);
        }
        crate::unshielded_caller::validate_guaranteed_caller_offer(snapshot, contract)
            .map_err(|_| HostFailure)?;
        let state = {
            let cache = self.node.cache.borrow();
            let cache = cache.as_ref().ok_or(HostFailure)?;
            if !cache_matches(cache, snapshot) {
                return Err(HostFailure);
            }
            cache.dust.clone()
        };
        let secret = self
            .node
            .dust_secret
            .borrow()
            .as_ref()
            .ok_or(HostFailure)?
            .clone();
        let rng = self.rng.borrow_mut().take().ok_or(HostFailure)?;
        let wallet = crate::funding::DustFunding::new(secret, state);
        let funded = wallet
            .fund_unshielded_caller(
                contract,
                snapshot,
                &policy.network_id,
                &snapshot.state.parameters,
                self.material,
                self.parameters,
                snapshot.block.tblock,
                self.policy,
                rng,
            )
            .await
            .map_err(|_| HostFailure)?;
        Ok(funded.native().clone())
    }
}
