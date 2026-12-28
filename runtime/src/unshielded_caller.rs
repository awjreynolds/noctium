//! Snapshot-bound validation for the coin that proves an unshielded caller.
use crate::{Db, chain_view::Snapshot, transaction_types::ProvedNativeIntent};
use coin_structure::coin::UserAddress;
use ledger::structure::{ContractAction, Signature, UnshieldedOffer, Utxo, UtxoOutput, UtxoSpend};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Error {
    ZeroValue,
    SpendNotInSnapshot,
    InvalidOffer,
}

/// The exact spend accepted against one retained client snapshot.
pub(crate) struct SnapshotUnshieldedSpendScope<'snapshot> {
    snapshot: &'snapshot Snapshot,
    spend: UtxoSpend,
}

impl<'snapshot> SnapshotUnshieldedSpendScope<'snapshot> {
    pub(crate) fn snapshot(&self) -> &'snapshot Snapshot {
        self.snapshot
    }

    pub(crate) fn address(&self) -> UserAddress {
        UserAddress::from(self.spend.owner.clone())
    }

    /// Build the guaranteed offer that returns the spent coin to its owner.
    ///
    /// The signature stays empty here. The later approved `Intent::sign` stage
    /// fills it from the caller's signing key.
    pub(crate) fn guaranteed_offer(&self) -> UnshieldedOffer<Signature, Db> {
        let returned = UtxoOutput {
            value: self.spend.value,
            owner: self.address(),
            type_: self.spend.type_,
        };
        UnshieldedOffer {
            inputs: vec![self.spend.clone()].into(),
            outputs: vec![returned].into(),
            signatures: Default::default(),
        }
    }
}

/// Validate a spend against the snapshot's exact UTXO keys.
pub(crate) fn check_snapshot_spend<'snapshot>(
    snapshot: &'snapshot Snapshot,
    spend: &UtxoSpend,
) -> Result<SnapshotUnshieldedSpendScope<'snapshot>, Error> {
    if spend.value == 0 {
        return Err(Error::ZeroValue);
    }
    let live = &snapshot.state.utxo.utxos;
    if !live.contains_key(&Utxo::from(spend.clone())) {
        return Err(Error::SpendNotInSnapshot);
    }
    Ok(SnapshotUnshieldedSpendScope {
        snapshot,
        spend: spend.clone(),
    })
}

/// Re-admit the exact unsealed offer against the funding snapshot before requesting approval.
pub(crate) fn validate_guaranteed_caller_offer(
    snapshot: &Snapshot,
    contract: &ProvedNativeIntent,
) -> Result<(), Error> {
    if contract.actions.len() != 1
        || !matches!(contract.actions.get(0), Some(ContractAction::Call(_)))
        || contract.fallible_unshielded_offer.is_some()
        || contract.dust_actions.is_some()
    {
        return Err(Error::InvalidOffer);
    }
    let offer = contract
        .guaranteed_unshielded_offer
        .as_deref()
        .ok_or(Error::InvalidOffer)?;
    let spend = offer.inputs.get(0).ok_or(Error::InvalidOffer)?;
    if *offer != check_snapshot_spend(snapshot, spend)?.guaranteed_offer() {
        return Err(Error::InvalidOffer);
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::client::ChainIdentity;
    use base_crypto::{hash::HashOutput, time::Timestamp};
    use coin_structure::coin::{NIGHT, UnshieldedTokenType};
    use ledger::structure::{
        ContractCall, LedgerState, ProofVersioned, SignatureVerifyingKey, UtxoMeta, UtxoState,
    };
    use onchain_runtime::{context::BlockContext, state::EntryPointBuf};
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use storage::arena::Sp;
    use transient_crypto::{curve::Fr, proofs::Proof};

    type Offer = UnshieldedOffer<Signature, Db>;

    fn test_spend(value: u128, token: UnshieldedTokenType, hash: u8) -> UtxoSpend {
        UtxoSpend {
            value,
            owner: SignatureVerifyingKey::default(),
            type_: token,
            intent_hash: ledger::structure::IntentHash(HashOutput([hash; 32])),
            output_no: u32::from(hash),
        }
    }

    pub(crate) fn snapshot_with(spends: &[UtxoSpend]) -> Snapshot {
        let utxos = spends
            .iter()
            .fold(UtxoState::<Db>::default(), |state, spend| {
                state.insert(
                    Utxo::from(spend.clone()),
                    UtxoMeta {
                        ctime: Timestamp::from_secs(1),
                    },
                )
            });
        let mut state = LedgerState::<Db>::new("test");
        state.utxo = Sp::new(utxos);

        Snapshot {
            chain: ChainIdentity {
                network_id: "test".into(),
                genesis: "test".into(),
                spec_version: 1,
                transaction_version: 1,
                profile: "test".into(),
            },
            finalized_hash: String::new(),
            height: 1,
            state,
            block: BlockContext::default(),
        }
    }

    #[test]
    fn a_live_coin_returns_to_its_owner_in_full() {
        let token = UnshieldedTokenType(HashOutput([0x44; 32]));
        for spend in [test_spend(9, NIGHT, 2), test_spend(4, token, 1)] {
            let snapshot = snapshot_with(std::slice::from_ref(&spend));
            let scope = check_snapshot_spend(&snapshot, &spend).unwrap();
            let owner = UserAddress::from(spend.owner.clone());
            assert_eq!(scope.address(), owner);
            assert_eq!(scope.snapshot().height, snapshot.height);

            let offer = scope.guaranteed_offer();
            let inputs: Vec<UtxoSpend> = (&offer.inputs).into();
            let outputs: Vec<UtxoOutput> = (&offer.outputs).into();
            assert_eq!(inputs.as_slice(), std::slice::from_ref(&spend));
            assert_eq!(
                outputs,
                [UtxoOutput {
                    value: spend.value,
                    owner,
                    type_: spend.type_,
                }]
            );
            assert_eq!(offer.signatures.len(), 0);
        }
    }

    fn refusal(snapshot: &Snapshot, spend: &UtxoSpend) -> Option<Error> {
        check_snapshot_spend(snapshot, spend).err()
    }

    #[test]
    fn a_coin_that_is_not_live_or_is_worth_nothing_is_refused() {
        let live = test_spend(9, NIGHT, 2);
        let snapshot = snapshot_with(std::slice::from_ref(&live));
        assert_eq!(refusal(&snapshot, &live), None);

        let wrong_value = UtxoSpend {
            value: 10,
            ..live.clone()
        };
        let wrong_owner = UtxoSpend {
            owner: SignatureVerifyingKey::ECDSA(Default::default()),
            ..live
        };
        for spend in [wrong_value, wrong_owner] {
            assert_eq!(refusal(&snapshot, &spend), Some(Error::SpendNotInSnapshot));
        }

        let zero = test_spend(0, NIGHT, 3);
        let snapshot = snapshot_with(std::slice::from_ref(&zero));
        assert_eq!(refusal(&snapshot, &zero), Some(Error::ZeroValue));
    }

    fn call_with(offer: Option<Offer>) -> ProvedNativeIntent {
        let call = ContractAction::Call(Sp::new(ContractCall {
            address: Default::default(),
            entry_point: EntryPointBuf(b"observe".to_vec()),
            guaranteed_transcript: None,
            fallible_transcript: None,
            communication_commitment: Fr::from(1u64),
            proof: ProofVersioned::V4(Proof::from_bytes(Vec::new())),
        }));
        ProvedNativeIntent {
            guaranteed_unshielded_offer: offer.map(Sp::new),
            fallible_unshielded_offer: None,
            actions: vec![call].into(),
            dust_actions: None,
            ttl: Timestamp::from_secs(1),
            binding_commitment: StdRng::seed_from_u64(1).r#gen(),
        }
    }

    #[test]
    fn only_the_full_return_of_one_live_coin_to_its_owner_is_admitted() {
        let spend = test_spend(9, NIGHT, 2);
        let snapshot = snapshot_with(std::slice::from_ref(&spend));
        let offer = check_snapshot_spend(&snapshot, &spend)
            .unwrap()
            .guaranteed_offer();
        let returned = offer.outputs.get(0).unwrap().clone();
        let returning = |outputs: Vec<UtxoOutput>| {
            let changed = Offer {
                outputs: outputs.into(),
                ..offer.clone()
            };
            validate_guaranteed_caller_offer(&snapshot, &call_with(Some(changed)))
        };
        assert_eq!(returning(vec![returned.clone()]), Ok(()));

        let other_key = SignatureVerifyingKey::ECDSA(Default::default());
        let changed_returns = [
            UtxoOutput {
                value: spend.value + 1,
                ..returned.clone()
            },
            UtxoOutput {
                value: spend.value - 1,
                ..returned.clone()
            },
            UtxoOutput {
                owner: UserAddress::from(other_key),
                ..returned.clone()
            },
            UtxoOutput {
                type_: UnshieldedTokenType(HashOutput([0x44; 32])),
                ..returned.clone()
            },
        ];
        for output in changed_returns {
            assert_eq!(returning(vec![output]), Err(Error::InvalidOffer));
        }
        assert_eq!(returning(vec![]), Err(Error::InvalidOffer));
        assert_eq!(
            returning(vec![returned.clone(), returned]),
            Err(Error::InvalidOffer)
        );
        assert_eq!(
            validate_guaranteed_caller_offer(&snapshot, &call_with(None)),
            Err(Error::InvalidOffer)
        );
        assert_eq!(
            validate_guaranteed_caller_offer(&snapshot_with(&[]), &call_with(Some(offer))),
            Err(Error::SpendNotInSnapshot)
        );
    }
}
