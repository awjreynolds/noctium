#[cfg(feature = "localnet")]
mod funded_mint_dust {
    use anyhow::{Context, ensure};
    use noctium_runtime::funding::{CONTRACT_SEGMENT, FUNDING_SEGMENT, SealedTransaction};

    pub(super) const MAX_SPENDS: usize = 8;

    #[derive(Debug, PartialEq, Eq)]
    pub(super) struct DustSpend {
        pub count: usize,
        pub specks: u128,
    }

    // The funded mint's finalized-transaction check authenticates the bytes.
    // This projection uses only the fee segment of those bytes.
    pub(super) fn project(
        transaction: &SealedTransaction,
        max_dust: u128,
    ) -> anyhow::Result<DustSpend> {
        let SealedTransaction::Standard(standard) = transaction else {
            anyhow::bail!("funded mint is not a standard transaction");
        };
        ensure!(
            standard.intents.iter().take(3).count() == 2
                && standard.guaranteed_coins.is_none()
                && standard.fallible_coins.is_empty(),
            "unexpected funded mint transaction shape"
        );
        let contract = standard
            .intents
            .get(&CONTRACT_SEGMENT)
            .context("missing funded mint contract segment")?;
        let funding = standard
            .intents
            .get(&FUNDING_SEGMENT)
            .context("missing funded mint DUST segment")?;
        ensure!(
            contract.dust_actions.is_none()
                && contract.guaranteed_unshielded_offer.is_none()
                && contract.fallible_unshielded_offer.is_none()
                && funding.actions.is_empty()
                && funding.guaranteed_unshielded_offer.is_none()
                && funding.fallible_unshielded_offer.is_none(),
            "unexpected funded mint segment effects"
        );
        let dust = funding
            .dust_actions
            .as_ref()
            .context("funded mint fee segment has no DUST actions")?;
        ensure!(
            dust.registrations.is_empty(),
            "funded mint has DUST registrations"
        );
        let mut count = 0;
        let mut specks = 0u128;
        for spend in dust.spends.iter_deref() {
            // DevelopmentFunding selects positive contributions only.
            // This is a fixture invariant, not a general Ledger 9 rule.
            ensure!(count < MAX_SPENDS, "funded mint exceeds the DUST spend count");
            ensure!(spend.v_fee > 0, "funded mint has a zero-valued DUST spend");
            specks = specks
                .checked_add(spend.v_fee)
                .context("DUST spend total overflow")?;
            count += 1;
        }
        ensure!(count > 0, "funded mint has no DUST spends");
        ensure!(specks <= max_dust, "funded mint exceeds the DUST spend cap");
        Ok(DustSpend { count, specks })
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use base_crypto::time::Timestamp;
        use ledger::dust::{DustActions, DustCommitment, DustNullifier};
        use noctium_runtime::{funding::one_intent, proof::ProvedNativeIntent};
        use rand::{Rng, SeedableRng, rngs::StdRng};
        use storage::arena::Sp;
        use transient_crypto::{curve::Fr, proofs::Proof};

        // The spend proofs here are placeholders. These cases exercise only
        // projection of typed public fields, with no wallet or node.
        fn fixture(segment: u16, amounts: &[u128]) -> SealedTransaction {
            let mut rng = StdRng::seed_from_u64(42);
            let mut intent = || ProvedNativeIntent {
                guaranteed_unshielded_offer: None,
                fallible_unshielded_offer: None,
                actions: Vec::new().into(),
                dust_actions: None,
                ttl: Timestamp::from_secs(500),
                binding_commitment: rng.r#gen(),
            };
            let contract = intent();
            let mut fee = intent();
            fee.dust_actions = Some(Sp::new(DustActions {
                spends: amounts
                    .iter()
                    .map(|&v_fee| ledger::dust::DustSpend {
                        v_fee,
                        old_nullifier: DustNullifier(Fr::from(0u64)),
                        new_commitment: DustCommitment(Fr::from(1u64)),
                        proof: Proof::from_bytes(Vec::new()),
                    })
                    .collect::<Vec<_>>()
                    .into(),
                registrations: Vec::new().into(),
                ctime: Timestamp::from_secs(400),
            }));
            one_intent("undeployed", CONTRACT_SEGMENT, contract)
                .merge(&one_intent("undeployed", segment, fee))
                .unwrap()
                .seal(rng)
        }

        #[test]
        fn projects_public_dust_spends() {
            assert_eq!(
                project(&fixture(FUNDING_SEGMENT, &[3, 7]), 10).unwrap(),
                DustSpend {
                    count: 2,
                    specks: 10
                }
            );
        }

        #[test]
        fn rejects_wrong_segment_and_invalid_dust_spends() {
            for (segment, amounts, cap, message) in [
                (
                    FUNDING_SEGMENT + 1,
                    &[5][..],
                    10,
                    "missing funded mint DUST segment",
                ),
                (
                    FUNDING_SEGMENT,
                    &[1; MAX_SPENDS + 1],
                    10,
                    "funded mint exceeds the DUST spend count",
                ),
                (FUNDING_SEGMENT, &[], 10, "funded mint has no DUST spends"),
                (
                    FUNDING_SEGMENT,
                    &[0],
                    10,
                    "funded mint has a zero-valued DUST spend",
                ),
                (
                    FUNDING_SEGMENT,
                    &[u128::MAX, 1],
                    u128::MAX,
                    "DUST spend total overflow",
                ),
                (
                    FUNDING_SEGMENT,
                    &[11],
                    10,
                    "funded mint exceeds the DUST spend cap",
                ),
            ] {
                assert_eq!(
                    project(&fixture(segment, amounts), cap)
                        .unwrap_err()
                        .to_string(),
                    message
                );
            }
        }
    }
}
