//! Opt-in host adapter. Every endpoint, network policy, deadline and wallet seed is explicit.
mod codec;
mod contract_state;
mod error;
mod headers;
mod image;
mod inclusion;
#[path = "localnet_store.rs"]
pub mod journal;
mod metadata;
mod node;
#[cfg(test)]
mod observation_tests;
mod observed;
mod proof_cache;
mod replay;
mod rpc;
mod shielded_call;
#[cfg(test)]
pub(crate) mod stub_node;
#[cfg(test)]
mod tests;

use crate::client::{NetworkPolicy, Observation, Snapshot};
use codec::hash_text;
pub use contract_state::FinalizedContractState;
use error::Result;
pub use error::{Error, WitnessPreparationError};
pub use image::DEVELOPMENT_GENESIS;
pub use metadata::Metadata;
pub use node::Node;
pub use observed::{ObservedInclusion, ObservedSnapshot};
pub use proof_cache::ProofCache;
use replay::cache_matches;
pub use rpc::Rpc;
use serde_json::json;
use std::cell::RefCell;

impl Node {
    /// Submit the exact bytes already sealed by the development host's approval service.
    pub async fn submit_development_reference(
        &self,
        reference: &crate::client::PublicTransactionReference,
        approved: &crate::funding::SealedTransaction,
    ) -> std::result::Result<crate::client::Submission, crate::client::HostFailure> {
        use crate::client::HostFailure;

        if self.policy.genesis != DEVELOPMENT_GENESIS {
            return Err(HostFailure);
        }
        let bound = reference.development_submission_view()?;
        let mut sealed = Vec::new();
        serialize::tagged_serialize(approved, &mut sealed).map_err(|_| HostFailure)?;
        if bound.policy() != &self.policy || bound.bytes() != sealed.as_slice() {
            return Err(HostFailure);
        }
        crate::client::ChainAdapter::submit(self, &bound).await
    }
    pub fn observed_snapshot(&self) -> Result<ObservedSnapshot> {
        Ok(ObservedSnapshot {
            observer: self.observer.clone(),
            snapshot: self.sync()?,
        })
    }

    pub async fn observe_attempt_once(
        &self,
        attempt: &mut crate::client::SubmissionAttempt,
        runtime: &mut crate::host::Runtime,
        store: &impl crate::client::JournalStore,
    ) -> std::result::Result<
        Option<crate::client::ObservedReceipt<ObservedInclusion>>,
        crate::client::Error,
    > {
        use crate::client::ObservedReceipt;
        Ok(match attempt.observe_once(runtime, self, store).await? {
            Some(ObservedReceipt::Full(receipt)) => {
                let inclusion = ObservedInclusion {
                    observer: self.observer.clone(),
                    receipt: std::sync::Arc::new(receipt),
                };
                attempt.saved_inclusion = Some(inclusion.clone());
                Some(ObservedReceipt::Full(inclusion))
            }
            Some(ObservedReceipt::Partial(receipt)) => Some(ObservedReceipt::Partial(receipt)),
            None => None,
        })
    }

    /// Prepare a completed typed witness against this node's verified finalized snapshot.
    /// The caller cannot supply a clock value or a replacement block context.
    pub fn prepare_contract_witness_proof(
        &self,
        execution: &mut crate::witness_execution::WitnessExecution,
        rng: &mut (impl rand::Rng + rand::CryptoRng),
    ) -> std::result::Result<crate::witness_execution::WitnessProof, WitnessPreparationError> {
        let snapshot = self.sync().map_err(WitnessPreparationError::Node)?;
        execution
            .prepare_contract_proof_with_snapshot(&snapshot, &self.policy, rng)
            .map_err(WitnessPreparationError::Witness)
    }
}

// Pool refusal after an unknown broadcast does not establish absence of ledger effects.
fn pool_submission(
    code: Option<i64>,
    observe: impl FnOnce() -> Result<Observation>,
) -> crate::client::Submission {
    let landed = || {
        matches!(
            observe(),
            Ok(Observation::Finalized(_) | Observation::Partial(_))
        )
    };
    if code == Some(1013) || (matches!(code, Some(1010..=1016)) && landed()) {
        crate::client::Submission::Broadcast
    } else {
        crate::client::Submission::Uncertain
    }
}

impl crate::client::ChainAdapter for Node {
    async fn snapshot(&self) -> std::result::Result<Snapshot, crate::client::HostFailure> {
        self.sync().map_err(|_| crate::client::HostFailure)
    }
    async fn submit(
        &self,
        transaction: &crate::client::BoundTransaction,
    ) -> std::result::Result<crate::client::Submission, crate::client::HostFailure> {
        use crate::client::{HostFailure, Submission};
        let at = hash_text(
            &self
                .rpc
                .call("chain_getFinalizedHead", json!([]))
                .map_err(|_| HostFailure)?,
        )
        .map_err(|_| HostFailure)?;
        self.policy
            .check(
                &self
                    .rpc
                    .chain_identity(&at, &self.policy.profile)
                    .map_err(|_| HostFailure)?,
            )
            .map_err(|_| HostFailure)?;
        self.check_runtime(&at).map_err(|_| HostFailure)?;
        let metadata = self.rpc.metadata(&at).map_err(|_| HostFailure)?;
        let extrinsic = metadata
            .extrinsic(transaction.bytes())
            .map_err(|_| HostFailure)?;
        let response = match self.rpc.send(&json!({"jsonrpc":"2.0","id":1,"method":"author_submitExtrinsic","params":[format!("0x{}",hex::encode(&extrinsic))]})) { Ok(response) => response, Err(_) => return Ok(Submission::Uncertain) };
        if response["id"] != 1 || response["jsonrpc"] != "2.0" {
            return Ok(Submission::Uncertain);
        }
        if let Some(error) = response.get("error") {
            let code = error["code"].as_i64();
            return Ok(pool_submission(code, || {
                self.finalized_observation(transaction)
            }));
        }
        use blake2::Digest;
        let expected = hex::encode(blake2::Blake2b::<blake2::digest::consts::U32>::digest(
            &extrinsic,
        ));
        if hash_text(&response["result"]).ok().as_deref() == Some(expected.as_str()) {
            Ok(Submission::Broadcast)
        } else {
            Ok(Submission::Uncertain)
        }
    }
    async fn observe(
        &self,
        transaction: &crate::client::BoundTransaction,
    ) -> std::result::Result<crate::client::Observation, crate::client::HostFailure> {
        self.finalized_observation(transaction)
            .map_err(|_| crate::client::HostFailure)
    }
}

pub struct DevelopmentFunding<'a> {
    node: &'a Node,
    material: &'a crate::funding::DustMaterial,
    parameters: &'a crate::proof::TrustedParameters,
    policy: crate::funding::FeePolicy,
    rng: RefCell<Option<rand::rngs::StdRng>>,
    shielded: Option<shielded_call::ProvedOffers>,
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
/// The caller supplies an explicit approval function and a fresh entropy owner.
pub struct ExplicitSeal<F> {
    approve: F,
    rng: RefCell<Option<rand::rngs::StdRng>>,
    unshielded_caller_key: Option<ledger::structure::SigningKey>,
}
impl<F> ExplicitSeal<F> {
    pub fn new(approve: F, rng: rand::rngs::StdRng) -> Self {
        Self {
            approve,
            rng: RefCell::new(Some(rng)),
            unshielded_caller_key: None,
        }
    }

    /// Opt in to signing the snapshot-checked contract caller offer after approval.
    pub fn with_unshielded_caller_key(mut self, key: ledger::structure::SigningKey) -> Self {
        self.unshielded_caller_key = Some(key);
        self
    }
}

fn sign_guaranteed_caller_offer(
    transaction: &mut crate::funding::UnsealedTransaction,
    snapshot: &Snapshot,
    key: &ledger::structure::SigningKey,
    rng: &mut rand::rngs::StdRng,
) -> std::result::Result<(), crate::client::HostFailure> {
    use crate::funding::CONTRACT_SEGMENT;
    use ledger::structure::Transaction;

    let Transaction::Standard(standard) = transaction else {
        return Err(crate::client::HostFailure);
    };
    let mut contract = (*standard
        .intents
        .get(&CONTRACT_SEGMENT)
        .ok_or(crate::client::HostFailure)?)
    .clone();
    crate::unshielded_caller::validate_guaranteed_caller_offer(snapshot, &contract)
        .map_err(|_| crate::client::HostFailure)?;
    let signature_count = contract
        .guaranteed_unshielded_offer
        .as_deref()
        .ok_or(crate::client::HostFailure)?
        .inputs
        .len();
    let signing_keys = vec![key.clone(); signature_count];
    contract = contract
        .sign(rng, CONTRACT_SEGMENT, &signing_keys, &[], &[])
        .map_err(|_| crate::client::HostFailure)?;
    standard.intents = standard.intents.insert(CONTRACT_SEGMENT, contract);
    Ok(())
}

impl<F: Fn(&crate::funding::UnsealedTransaction, &NetworkPolicy) -> bool>
    crate::client::SigningAdapter for ExplicitSeal<F>
{
    async fn approve_and_sign(
        &self,
        transaction: &crate::funding::UnsealedTransaction,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<crate::funding::SealedTransaction, crate::client::HostFailure> {
        policy
            .check(&snapshot.chain)
            .map_err(|_| crate::client::HostFailure)?;
        if !(self.approve)(transaction, policy) {
            return Err(crate::client::HostFailure);
        }
        let mut rng = self
            .rng
            .borrow_mut()
            .take()
            .ok_or(crate::client::HostFailure)?;
        let mut transaction = transaction.clone();
        if let Some(key) = &self.unshielded_caller_key {
            sign_guaranteed_caller_offer(&mut transaction, snapshot, key, &mut rng)?;
        }
        Ok(transaction.seal(rng))
    }
}
