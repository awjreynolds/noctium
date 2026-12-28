use super::*;

pub(super) const MAX_REFERENCE_STATE: usize = 1_048_576;
/// Read-only public correlation. This type never authorizes submission or private CAS.
pub struct PublicTransactionReference {
    pub(super) data: BoundData,
}
fn decode_public_transaction(
    policy: &NetworkPolicy,
    transaction: &[u8],
    after_height: u64,
    state_lengths: &[usize],
) -> Result<SealedTransaction> {
    policy.validate()?;
    let state_bytes = state_lengths
        .iter()
        .try_fold(0usize, |total, length| total.checked_add(*length))
        .ok_or(Error::InvalidTransaction)?;
    require(
        !transaction.is_empty()
            && transaction.len() <= MAX_TRANSACTION
            && state_lengths
                .iter()
                .all(|length| *length <= MAX_REFERENCE_STATE)
            && state_bytes <= MAX_TRANSACTION
            && after_height < u64::MAX,
        Error::InvalidTransaction,
    )?;
    let native: SealedTransaction =
        tagged_deserialize(transaction).map_err(|_| Error::InvalidTransaction)?;
    require(encode(&native)? == transaction, Error::InvalidTransaction)?;
    let Transaction::Standard(stx) = &native else {
        return Err(Error::InvalidTransaction);
    };
    require(stx.network_id == policy.network_id, Error::Network)?;
    require(
        stx.guaranteed_coins.is_none()
            && stx.fallible_coins.is_empty()
            && stx.intents.iter().take(3).count() <= 2,
        Error::InvalidTransaction,
    )?;
    for item in stx.intents.iter() {
        let segment = &item.0;
        let intent = &item.1;
        require(
            intent.guaranteed_unshielded_offer.is_none()
                && intent.fallible_unshielded_offer.is_none(),
            Error::InvalidTransaction,
        )?;
        if **segment == CONTRACT_SEGMENT {
            require(intent.dust_actions.is_none(), Error::InvalidTransaction)?;
        } else {
            require(
                **segment == crate::funding::FUNDING_SEGMENT
                    && intent.actions.is_empty()
                    && intent
                        .dust_actions
                        .as_ref()
                        .is_some_and(|dust| dust.registrations.is_empty()),
                Error::InvalidTransaction,
            )?;
        }
    }
    Ok(native)
}
impl PublicTransactionReference {
    pub fn from_bytes(
        policy: NetworkPolicy,
        transaction: &[u8],
        after_height: u64,
        expected_state: &[u8],
    ) -> Result<Self> {
        let native =
            decode_public_transaction(&policy, transaction, after_height, &[expected_state.len()])?;
        let Transaction::Standard(stx) = &native else {
            return Err(Error::InvalidTransaction);
        };
        let intent = stx
            .intents
            .get(&CONTRACT_SEGMENT)
            .ok_or(Error::InvalidTransaction)?;
        require(intent.actions.len() == 1, Error::InvalidTransaction)?;
        let (address, event) = match intent
            .actions
            .iter_deref()
            .next()
            .ok_or(Error::InvalidTransaction)?
        {
            ContractAction::Deploy(deploy) => {
                require(
                    encode(&deploy.initial_state)? == expected_state,
                    Error::Receipt,
                )?;
                (deploy.address(), ContractEvent::Deploy)
            }
            ContractAction::Call(call) => (call.address, ContractEvent::Call),
            ContractAction::Maintain(update) => (update.address, ContractEvent::Maintain),
        };
        let intent_id = hex::encode(
            intent
                .erase_proofs()
                .erase_signatures()
                .intent_hash(CONTRACT_SEGMENT)
                .0
                .0,
        );
        Ok(Self {
            data: BoundData {
                policy,
                transaction: transaction.to_vec(),
                transaction_id: hex::encode(native.transaction_hash().0.0),
                intent_id,
                contract_address: hex::encode(address.0.0),
                event,
                expected_state: expected_state.to_vec(),
                checkpoint: None,
                call_counts: BTreeMap::new(),
                secondary_states: BTreeMap::new(),
                after_height,
            },
        })
    }
    /// Binds exactly two ordered calls to caller-authenticated `(address, entrypoint, state)` slots.
    /// This read-only reference checks the finalized receipt; it does not verify proofs or submit.
    pub fn from_composed_calls(
        policy: NetworkPolicy,
        transaction: &[u8],
        after_height: u64,
        expected_calls: [(&[u8], &[u8], &[u8]); 2],
    ) -> Result<Self> {
        let state_lengths = [expected_calls[0].2.len(), expected_calls[1].2.len()];
        let native = decode_public_transaction(&policy, transaction, after_height, &state_lengths)?;
        let Transaction::Standard(stx) = &native else {
            return Err(Error::InvalidTransaction);
        };
        let intent = stx
            .intents
            .get(&CONTRACT_SEGMENT)
            .ok_or(Error::InvalidTransaction)?;
        require(intent.actions.len() == 2, Error::InvalidTransaction)?;
        let mut actions = intent.actions.iter_deref();
        let Some(ContractAction::Call(first)) = actions.next() else {
            return Err(Error::InvalidTransaction);
        };
        let Some(ContractAction::Call(second)) = actions.next() else {
            return Err(Error::InvalidTransaction);
        };
        require(actions.next().is_none(), Error::InvalidTransaction)?;
        let [
            (first_address, first_entrypoint, first_state),
            (second_address, second_entrypoint, second_state),
        ] = expected_calls;
        require(
            first_address.len() == 32
                && second_address.len() == 32
                && first_address != second_address,
            Error::Identity,
        )?;
        require(
            first.address.0.0.as_slice() == first_address
                && first.entry_point.0.as_slice() == first_entrypoint
                && second.address.0.0.as_slice() == second_address
                && second.entry_point.0.as_slice() == second_entrypoint,
            Error::Identity,
        )?;

        let first_encoded = hex::encode(first.address.0.0);
        let second_encoded = hex::encode(second.address.0.0);
        let intent_id = hex::encode(
            intent
                .erase_proofs()
                .erase_signatures()
                .intent_hash(CONTRACT_SEGMENT)
                .0
                .0,
        );
        Ok(Self {
            data: BoundData {
                policy,
                transaction: transaction.to_vec(),
                transaction_id: hex::encode(native.transaction_hash().0.0),
                intent_id,
                contract_address: first_encoded.clone(),
                event: ContractEvent::Call,
                expected_state: first_state.to_vec(),
                checkpoint: None,
                call_counts: [(first_encoded, 1), (second_encoded.clone(), 1)].into(),
                secondary_states: [(second_encoded, second_state.to_vec())].into(),
                after_height,
            },
        })
    }
    pub fn transaction_id(&self) -> &str {
        &self.data.transaction_id
    }
    pub fn contract_address(&self) -> &str {
        &self.data.contract_address
    }
    pub fn event(&self) -> ContractEvent {
        self.data.event
    }
    pub fn check_receipt(&self, receipt: &FinalizedReceipt) -> Result<()> {
        self.bound_view().check_receipt(receipt)
    }
    pub(crate) fn bound_view(&self) -> BoundTransaction {
        BoundTransaction {
            finalized_hash: None,
            data: self.data.clone(),
        }
    }
    #[cfg(feature = "localnet")]
    pub(crate) fn development_submission_view(
        &self,
    ) -> std::result::Result<BoundTransaction, HostFailure> {
        if !self.data.secondary_states.is_empty() {
            return Err(HostFailure);
        }
        Ok(self.bound_view())
    }
}
