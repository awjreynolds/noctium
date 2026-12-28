//! Contract calls that receive, send, merge or mint shielded coins.
//!
//! The calls run first. What they staged, and nothing else, decides the shielded offer.
use super::{DEVELOPMENT_GENESIS, DevelopmentFunding, Error, ProofCache, Result, check};
use crate::{
    client::{BoundTransaction, ShieldedFunding, SigningAdapter, Snapshot},
    funding::CONTRACT_SEGMENT,
    proof::{
        ContractOperationTarget, ContractStateBinding, CurrentStateCompositionCall,
        CurrentStateContext, LocalProver, PreparedProof, TrustedParameters,
        prepare_relay_destination_composition,
    },
    shielded::{CallCoins, CoinOffers, WalletCoins, shielded_offers},
};
use base_crypto::{hash::HashOutput, rng::SplittableRng};
use coin_structure::contract::ContractAddress;
use ledger::structure::{GUARANTEED_SEGMENT, LedgerParameters};
use rand::rngs::StdRng;
use serde_json::Value;
use std::{collections::BTreeMap, future::pending};
use transient_crypto::{commitment::PedersenRandomness, curve::Fr, proofs::Proof};
use zswap::prove::{ZswapResolver, zkir_v4::ZkirV4ProvingProvider};

pub(super) struct ProvedOffers {
    pub(super) offers: CoinOffers<Proof>,
    pub(super) randomness: PedersenRandomness,
}

pub(super) async fn prove_offers(
    calls: &[CallCoins<'_>],
    snapshot: &Snapshot,
    wallet: WalletCoins,
    cache: &ProofCache,
    rng: &mut StdRng,
) -> Result<Option<ProvedOffers>> {
    let offers =
        shielded_offers(calls, &snapshot.state.zswap, wallet, rng).map_err(|_| Error::State)?;
    if offers.guaranteed.is_none() && offers.fallible.is_none() {
        return Ok(None);
    }
    let mut provider = cache.provider.clone();
    provider.expected_data = zswap::ZSWAP_EXPECTED_FILES.to_vec();
    let resolver = ZswapResolver(provider);
    let mut randomness = PedersenRandomness::from(0);
    let mut proved = CoinOffers {
        guaranteed: None,
        fallible: None,
    };
    for (offer, segment, result) in [
        (
            offers.guaranteed,
            GUARANTEED_SEGMENT,
            &mut proved.guaranteed,
        ),
        (offers.fallible, CONTRACT_SEGMENT, &mut proved.fallible),
    ] {
        let Some(offer) = offer else { continue };
        randomness = randomness + offer.binding_randomness();
        let prover = ZkirV4ProvingProvider {
            rng: rng.split(),
            resolver: &resolver,
            params: &resolver,
        };
        let (_, offer) = offer
            .prove(prover, segment)
            .await
            .map_err(|_| Error::Proof)?;
        *result = Some(offer);
    }
    Ok(Some(ProvedOffers {
        offers: proved,
        randomness,
    }))
}

impl DevelopmentFunding<'_> {
    /// Prove one call together with the shielded coins that it receives, sends, merges or mints.
    #[expect(
        clippy::too_many_arguments,
        reason = "Keep the shielded call and composition inputs aligned with the public binding API"
    )]
    pub async fn bind_shielded_call(
        self,
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Value>,
        wallet: WalletCoins,
        parameters: &TrustedParameters,
        cache: &ProofCache,
        signer: &impl SigningAdapter,
        rng: StdRng,
    ) -> Result<BoundTransaction> {
        self.bind_shielded_call_with_binding(
            target, current, inputs, wallet, parameters, cache, signer, rng,
        )
        .await
        .map(|(bound, _)| bound)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Keep the shielded call and composition inputs aligned with the public binding API"
    )]
    pub(crate) async fn bind_shielded_call_with_binding(
        mut self,
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Value>,
        wallet: WalletCoins,
        parameters: &TrustedParameters,
        cache: &ProofCache,
        signer: &impl SigningAdapter,
        mut rng: StdRng,
    ) -> Result<(BoundTransaction, ContractStateBinding)> {
        let snapshot = self.shielded_snapshot()?;
        let address = contract_address(target)?;
        let prepared = PreparedProof::from_contract_witness_inputs(
            target,
            current,
            inputs,
            &snapshot.state.parameters,
            &mut rng,
        )
        .map_err(|_| Error::State)?;
        let calls = [prepared.coins().map_err(|_| Error::State)?];
        let shielded = prove_offers(&calls, &snapshot, wallet, cache, &mut rng).await?;
        let proved = prepared
            .prove(
                &LocalProver::new(rng.split()),
                parameters,
                1_048_576,
                pending(),
            )
            .await
            .map_err(|_| Error::Proof)?;
        let binding = proved.contract_binding().ok_or(Error::State)?.clone();
        self.shielded = shielded;
        let bound = self
            .prepare_shielded(
                &proved,
                &snapshot.state.parameters,
                &[(address, &binding)],
                signer,
            )
            .await?;
        Ok((bound, binding))
    }

    /// Prove a call and the call that it makes, together with the shielded coins of both.
    /// `opening` opens the commitment of the first call to the second.
    #[expect(
        clippy::too_many_arguments,
        reason = "Keep the shielded call and composition inputs aligned with the public binding API"
    )]
    pub async fn bind_shielded_composition(
        mut self,
        caller: CurrentStateCompositionCall<'_, '_>,
        callee: CurrentStateCompositionCall<'_, '_>,
        opening: Fr,
        wallet: WalletCoins,
        cache: &ProofCache,
        signer: &impl SigningAdapter,
        mut rng: StdRng,
    ) -> Result<BoundTransaction> {
        let snapshot = self.shielded_snapshot()?;
        let addresses = [
            contract_address(caller.target)?,
            contract_address(callee.target)?,
        ];
        let (prepared, bindings, actions) = prepare_relay_destination_composition(
            caller,
            callee,
            &snapshot.state,
            opening,
            &mut rng,
        )
        .map_err(|_| Error::Proof)?;
        let [caller_coins, callee_coins] = actions;
        let staged = [(addresses[0], caller_coins), (addresses[1], callee_coins)];
        let calls = prepared.coins(&staged).map_err(|_| Error::Proof)?;
        let shielded = prove_offers(&calls, &snapshot, wallet, cache, &mut rng).await?;
        let proved = prepared
            .prove_locally(rng.split(), pending())
            .await
            .map_err(|_| Error::Proof)?;
        self.shielded = shielded;
        let bound = self
            .prepare_shielded(
                &proved,
                &snapshot.state.parameters,
                &[(addresses[0], &bindings[0]), (addresses[1], &bindings[1])],
                signer,
            )
            .await?;
        check(
            bound
                .secondary_states()
                .get(&hex::encode(addresses[1].0.0))
                .map(Vec::as_slice)
                == Some(bindings[1].expected_state()),
            Error::State,
        )?;
        Ok(bound)
    }

    fn shielded_snapshot(&self) -> Result<Snapshot> {
        let policy = self.node.policy.clone();
        check(policy.genesis == DEVELOPMENT_GENESIS, Error::Policy)?;
        let snapshot = self.node.sync()?;
        snapshot.validate(&policy).map_err(|_| Error::Network)?;
        check(policy == self.node.policy, Error::Policy)?;
        Ok(snapshot)
    }

    async fn prepare_shielded(
        &self,
        contract: &crate::proof::ProvedIntent,
        chain_parameters: &LedgerParameters,
        bindings: &[(ContractAddress, &ContractStateBinding)],
        signer: &impl SigningAdapter,
    ) -> Result<BoundTransaction> {
        let Some(shielded) = &self.shielded else {
            return crate::client::TransactionSource::Call(contract)
                .bind(self.node.policy.clone(), self.node, self, signer)
                .await
                .map_err(|_| Error::State);
        };
        let mut proved_from = Vec::new();
        for (address, binding) in bindings {
            let state = binding.current_state_bytes().ok_or(Error::State)?;
            proved_from.push((*address, state.to_vec()));
        }
        let offers = shielded.offers.clone();
        let bound = BoundTransaction::prepare_shielded(
            contract.native(),
            ShieldedFunding {
                offers,
                chain_parameters: chain_parameters.clone(),
                proved_from,
            },
            self.node.policy.clone(),
            self.node,
            self,
            signer,
        )
        .await
        .map_err(|_| Error::State)?;
        check(
            bindings
                .first()
                .is_some_and(|(_, binding)| bound.expected_state() == binding.expected_state()),
            Error::State,
        )?;
        Ok(bound)
    }
}

fn contract_address(target: &ContractOperationTarget) -> Result<ContractAddress> {
    let encoded = target.contract_address();
    let bytes =
        hex::decode(encoded.strip_prefix("0x").unwrap_or(encoded)).map_err(|_| Error::State)?;
    Ok(ContractAddress(HashOutput(
        bytes.try_into().map_err(|_| Error::State)?,
    )))
}
