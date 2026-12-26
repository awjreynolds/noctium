mod shielded_offers {
    use super::*;
    use coin_structure::coin::{Info, Nonce, ShieldedTokenType};
    use coin_structure::contract::ContractAddress;
    use ledger::structure::LedgerParameters;
    use transient_crypto::{curve::Fr, proofs::Proof};

    type ProvedOffer = zswap::Offer<Proof, Db>;

    struct WithOffers(crate::CoinOffers<Proof>);

    impl FundingAdapter for WithOffers {
        async fn fund(
            &self,
            contract: &ProvedNativeIntent,
            _: &Snapshot,
            policy: &NetworkPolicy,
        ) -> std::result::Result<UnsealedTransaction, HostFailure> {
            let mut funded =
                crate::funding::one_intent(&policy.network_id, CONTRACT_SEGMENT, contract.clone());
            let Transaction::Standard(standard) = &mut funded else {
                return Err(HostFailure);
            };
            standard.guaranteed_coins = self.0.guaranteed.clone().map(Sp::new);
            if let Some(offer) = self.0.fallible.clone() {
                standard.fallible_coins = standard.fallible_coins.insert(CONTRACT_SEGMENT, offer);
            }
            Ok(funded)
        }
    }

    fn coin_of(nonce: u8) -> Info {
        Info {
            nonce: Nonce(HashOutput([nonce; 32])),
            type_: ShieldedTokenType(HashOutput([1; 32])),
            value: 5,
        }
    }

    fn offer_of(nonce: u8) -> Option<ProvedOffer> {
        let coin = coin_of(nonce);
        let output = zswap::Output::new_contract_owned(
            &mut StdRng::from_seed([nonce; 32]),
            &coin,
            Some(0),
            ContractAddress(HashOutput([10; 32])),
        )
        .unwrap();
        let output = zswap::Output {
            coin_com: output.coin_com,
            value_commitment: output.value_commitment,
            contract_address: output.contract_address,
            ciphertext: output.ciphertext,
            proof: std::sync::Arc::new(Proof::from_bytes(Vec::new())),
        };
        Some(zswap::Offer {
            inputs: vec![].into(),
            outputs: vec![output].into(),
            transient: vec![].into(),
            deltas: vec![zswap::Delta {
                token_type: coin.type_,
                value: -5,
            }]
            .into(),
        })
    }

    fn offers_of(nonces: [u8; 2]) -> crate::CoinOffers<Proof> {
        let [guaranteed, fallible] =
            nonces.map(|nonce| if nonce == 0 { None } else { offer_of(nonce) });
        crate::CoinOffers {
            guaranteed,
            fallible,
        }
    }

    fn parameters_of_the_chain() -> LedgerParameters {
        LedgerParameters::clone(&LedgerState::<Db>::new("undeployed").parameters)
    }

    #[test]
    fn a_coin_call_needs_the_chain_that_it_was_proved_for() {
        let mut chain = FakeChain::new();
        chain.block.tblock = signing_time();
        let intent = unbound(bound().bytes());
        let prepare = |chain_parameters, proved_from| {
            let signer = CountingSigner::default();
            let shielded = ShieldedFunding {
                offers: offers_of([0, 0]),
                chain_parameters,
                proved_from,
            };
            let funding = WithOffers(offers_of([0, 0]));
            let result = block_on(BoundTransaction::prepare_shielded(
                &intent,
                shielded,
                policy(),
                &chain,
                &funding,
                &signer,
            ));
            (result.err(), signer.0.get())
        };
        let current = parameters_of_the_chain();
        let mut prices = current.clone();
        prices.fee_prices.overall_price = base_crypto::cost_model::FixedPoint::from_u64_div(11, 1);
        for alike in [current.clone(), prices] {
            assert_eq!(prepare(alike, vec![]), (Some(Error::Approval), 1));
        }
        let mut limits = current.clone();
        limits.limits.transaction_byte_limit += 1;
        assert_eq!(
            prepare(limits, vec![]),
            (Some(Error::ChainParametersChanged), 0)
        );
        let absent = ContractAddress(HashOutput([10; 32]));
        assert_eq!(
            prepare(current, vec![(absent, vec![1])]),
            (Some(Error::StaleState), 0)
        );
    }

    #[test]
    fn funding_keeps_the_offer_of_each_part() {
        let mut chain = FakeChain::new();
        chain.block.tblock = signing_time();
        let intent = unbound(bound().bytes());
        let prepare = |expected: [u8; 2], funded: [u8; 2]| {
            let [expected, funded] = [expected, funded].map(offers_of);
            let signer = CountingSigner::default();
            let shielded = ShieldedFunding {
                offers: expected,
                chain_parameters: parameters_of_the_chain(),
                proved_from: vec![],
            };
            let funding = WithOffers(funded);
            let result = block_on(BoundTransaction::prepare_shielded(
                &intent,
                shielded,
                policy(),
                &chain,
                &funding,
                &signer,
            ));
            (result.err(), signer.0.get())
        };
        assert_eq!(prepare([0, 0], [0, 0]), (Some(Error::Approval), 1));
        for offers in [[2, 0], [0, 3], [2, 3]] {
            assert_eq!(
                prepare(offers, offers),
                (Some(Error::InvalidTransaction), 0)
            );
        }
        for (expected, funded) in [
            ([2, 3], [0, 3]),
            ([2, 3], [2, 0]),
            ([2, 3], [4, 3]),
            ([2, 3], [2, 4]),
            ([2, 3], [3, 2]),
            ([2, 0], [2, 3]),
            ([0, 3], [2, 3]),
            ([2, 0], [0, 2]),
        ] {
            assert_eq!(
                prepare(expected, funded),
                (Some(Error::Funding), 0),
                "{expected:?} {funded:?}"
            );
        }
    }

    #[test]
    fn funding_adds_no_shielded_offer() {
        let mut chain = FakeChain::new();
        chain.block.tblock = signing_time();
        let intent = unbound(bound().bytes());
        let prepare = |funded: [u8; 2]| {
            let signer = CountingSigner::default();
            let funding = WithOffers(offers_of(funded));
            let result = block_on(BoundTransaction::prepare(
                &intent,
                policy(),
                &chain,
                &funding,
                &signer,
            ));
            (result.err(), signer.0.get())
        };
        assert_eq!(prepare([0, 0]), (Some(Error::Approval), 1));
        for funded in [[2, 0], [0, 3], [2, 3]] {
            assert_eq!(prepare(funded), (Some(Error::Funding), 0), "{funded:?}");
        }
    }

    #[test]
    fn the_coins_of_a_call_come_from_its_two_parts() {
        use ledger::construct::ContractCallPrototype;
        use onchain_runtime::{context::Effects, state::ContractOperation, transcript::Transcript};
        use transient_crypto::proofs::KeyLocation;

        let domains = [6, 7].map(|domain| HashOutput([domain; 32]));
        let part = |domain| {
            let mut effects = Effects::default();
            effects.shielded_mints = effects.shielded_mints.insert(domain, 5);
            Transcript {
                gas: Default::default(),
                effects,
                program: vec![].into(),
                version: None,
            }
        };
        let address = ContractAddress(HashOutput([10; 32]));
        let [before, after] = domains.map(part);
        let mut rng = StdRng::from_seed([5; 32]);
        let intent = crate::assembly::NativeIntent::empty(&mut rng, signing_time())
            .add_call::<transient_crypto::proofs::ProofPreimage>(ContractCallPrototype {
            address,
            entry_point: b"use"[..].into(),
            op: ContractOperation::new(None, None),
            guaranteed_public_transcript: Some(before),
            fallible_public_transcript: Some(after),
            private_transcript_outputs: vec![],
            input: ().into(),
            output: ().into(),
            communication_commitment_rand: Fr::from(1u64),
            key_location: KeyLocation("use".into()),
            inner_proofs: vec![],
        });
        let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
            unreachable!()
        };
        let coin = coin_of(2);
        let actions = [crate::ShieldedAction::Input { coin }];
        let coins = crate::proof::call_coins(call, &actions);
        assert_eq!(coins.address, address);
        assert_eq!(coins.actions.len(), 1);
        let minted = [coins.guaranteed, coins.fallible].map(|effects| {
            domains.map(|domain| effects.unwrap().shielded_mints.contains_key(&domain))
        });
        assert_eq!(minted, [[true, false], [false, true]]);
    }
}
