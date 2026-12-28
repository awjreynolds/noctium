use crate::client::{NetworkPolicy, Snapshot};
use std::cell::RefCell;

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
